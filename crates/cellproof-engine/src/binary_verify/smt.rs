// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Dual `QF_BV` backend lowering for Layer B2: linear 68-bit SMT-LIB2 emission for Z3 and
//! direct Pure-Rust `BvSolver` (`cellproof-qfbv-cdcl+rup`) bit-blasting.

use std::collections::BTreeMap;
use std::sync::Arc;

use cellproof_core::binary::{extract_readonly_sections_for_arch, BinaryArch, CallingAbi};
use cellproof_core::vacuity_ast::{
    expand_composite_params, expand_named_type, parse_composite_type, parse_predicate, type_bounds,
    BinaryOp, CompositeType, ContractSpec, Expr, UnaryOp,
};

use crate::qfbv_solver::{Bv, BvSolver, SatOutcome, DEFAULT_MAX_CONFLICTS, LIT_FALSE, LIT_TRUE};
use crate::runner::RunnerLimits;

use super::sym_dag::{
    sym_exec, BoolNode, BvNode, SymBool, SymBv, SymDag, SymExecEnv, SymFlags, SymMemory, SymState,
};
use super::{
    arg_regs_for_abi, num_regs_for_abi, ret_reg_for_abi, secondary_ret_reg_for_abi, sp_reg_for_abi,
    AluKind, Cond, MicroOp, ARG_MEM_BASE, MAX_SYM_BUDGET, STACK_BASE,
};

// ---------------------------------------------------------------------------
// Section 5: Dual Backend Lowering (Linear SMT-LIB2 for Z3 + Direct Pure-Rust BvSolver)
// ---------------------------------------------------------------------------

const CONTRACT_BV_WIDTH: usize = 68;

fn bv_lit(v: u64) -> String {
    format!("#x{v:016x}")
}

fn i128_to_bv68_bits(v: i128) -> u128 {
    let mask = (1u128 << CONTRACT_BV_WIDTH) - 1;
    (v as u128) & mask
}

fn bv68_lit(v: i128) -> String {
    format!("#x{:017x}", i128_to_bv68_bits(v))
}

fn is_bool_ty(ty: &str) -> bool {
    matches!(ty.trim().to_ascii_lowercase().as_str(), "bool" | "boolean")
}

fn widen_smt64_to_bv68(expr64: &str, ty: &str) -> String {
    match ty.trim().to_ascii_lowercase().as_str() {
        "i8" => format!("((_ sign_extend 60) ((_ extract 7 0) {expr64}))"),
        "u8" => format!("((_ zero_extend 60) ((_ extract 7 0) {expr64}))"),
        "i16" => format!("((_ sign_extend 52) ((_ extract 15 0) {expr64}))"),
        "u16" => format!("((_ zero_extend 52) ((_ extract 15 0) {expr64}))"),
        "i32" => format!("((_ sign_extend 36) ((_ extract 31 0) {expr64}))"),
        "u32" => format!("((_ zero_extend 36) ((_ extract 31 0) {expr64}))"),
        t if is_signed_ty(t) => format!("((_ sign_extend 4) {expr64})"),
        _ => format!("((_ zero_extend 4) {expr64})"),
    }
}

fn widen_bv64_to_contract(solver: &BvSolver, bv: &Bv, ty: &str) -> Bv {
    match ty.trim().to_ascii_lowercase().as_str() {
        "i8" => {
            let lo = solver.bv_extract(bv, 7, 0);
            solver.bv_sign_extend(&lo, CONTRACT_BV_WIDTH - 8)
        }
        "u8" => {
            let lo = solver.bv_extract(bv, 7, 0);
            solver.bv_zero_extend(&lo, CONTRACT_BV_WIDTH - 8)
        }
        "i16" => {
            let lo = solver.bv_extract(bv, 15, 0);
            solver.bv_sign_extend(&lo, CONTRACT_BV_WIDTH - 16)
        }
        "u16" => {
            let lo = solver.bv_extract(bv, 15, 0);
            solver.bv_zero_extend(&lo, CONTRACT_BV_WIDTH - 16)
        }
        "i32" => {
            let lo = solver.bv_extract(bv, 31, 0);
            solver.bv_sign_extend(&lo, CONTRACT_BV_WIDTH - 32)
        }
        "u32" => {
            let lo = solver.bv_extract(bv, 31, 0);
            solver.bv_zero_extend(&lo, CONTRACT_BV_WIDTH - 32)
        }
        t if is_signed_ty(t) => solver.bv_sign_extend(bv, CONTRACT_BV_WIDTH - 64),
        _ => solver.bv_zero_extend(bv, CONTRACT_BV_WIDTH - 64),
    }
}

pub(super) fn is_signed_ty(ty: &str) -> bool {
    matches!(
        ty.trim().to_ascii_lowercase().as_str(),
        "i8" | "i16" | "i32" | "i64" | "isize" | "int"
    )
}

fn mask_smt(e: &str, w64: bool) -> String {
    if w64 {
        String::from(e)
    } else {
        format!("((_ extract 31 0) {e})")
    }
}

fn emit_dag_smt_defs(dag: &SymDag) -> String {
    let mut out = String::new();
    let mut bv_done = 0usize;
    let mut bool_done = 0usize;
    let mut emitted_bv = vec![false; dag.bvs.len()];
    let mut emitted_bool = vec![false; dag.bools.len()];

    fn emit_bv(
        dag: &SymDag,
        id: SymBv,
        emitted_bv: &mut [bool],
        emitted_bool: &mut [bool],
        out: &mut String,
    ) {
        let idx = id.0 as usize;
        if emitted_bv[idx] {
            return;
        }
        let expr = match &dag.bvs[idx] {
            BvNode::Const(v) => bv_lit(*v),
            BvNode::Var(name) => name.clone(),
            BvNode::Not(a) => {
                emit_bv(dag, *a, emitted_bv, emitted_bool, out);
                format!("(bvnot __bv{})", a.0)
            }
            BvNode::Neg(a) => {
                emit_bv(dag, *a, emitted_bv, emitted_bool, out);
                format!("(bvneg __bv{})", a.0)
            }
            BvNode::Sext8(a) => {
                emit_bv(dag, *a, emitted_bv, emitted_bool, out);
                format!("((_ sign_extend 56) ((_ extract 7 0) __bv{}))", a.0)
            }
            BvNode::Sext16(a) => {
                emit_bv(dag, *a, emitted_bv, emitted_bool, out);
                format!("((_ sign_extend 48) ((_ extract 15 0) __bv{}))", a.0)
            }
            BvNode::Sext32(a) => {
                emit_bv(dag, *a, emitted_bv, emitted_bool, out);
                format!("((_ sign_extend 32) ((_ extract 31 0) __bv{}))", a.0)
            }
            BvNode::Bin {
                kind,
                lhs,
                rhs,
                w64,
            } => {
                emit_bv(dag, *lhs, emitted_bv, emitted_bool, out);
                emit_bv(dag, *rhs, emitted_bv, emitted_bool, out);
                let l = format!("__bv{}", lhs.0);
                let r = format!("__bv{}", rhs.0);
                let core = match kind {
                    AluKind::Add => format!("(bvadd {l} {r})"),
                    AluKind::Sub => format!("(bvsub {l} {r})"),
                    AluKind::Mul => format!("(bvmul {l} {r})"),
                    AluKind::Udiv => {
                        if *w64 {
                            format!("(bvudiv {l} {r})")
                        } else {
                            format!(
                                "((_ zero_extend 32) (bvudiv ((_ extract 31 0) {l}) ((_ extract 31 0) {r})))"
                            )
                        }
                    }
                    AluKind::Sdiv => {
                        if *w64 {
                            format!("(bvsdiv {l} {r})")
                        } else {
                            format!(
                                "((_ zero_extend 32) (bvsdiv ((_ extract 31 0) {l}) ((_ extract 31 0) {r})))"
                            )
                        }
                    }
                    AluKind::Urem => {
                        if *w64 {
                            format!("(bvurem {l} {r})")
                        } else {
                            format!(
                                "((_ zero_extend 32) (bvurem ((_ extract 31 0) {l}) ((_ extract 31 0) {r})))"
                            )
                        }
                    }
                    AluKind::Srem => {
                        if *w64 {
                            format!("(bvsrem {l} {r})")
                        } else {
                            format!(
                                "((_ zero_extend 32) (bvsrem ((_ extract 31 0) {l}) ((_ extract 31 0) {r})))"
                            )
                        }
                    }
                    AluKind::And => format!("(bvand {l} {r})"),
                    AluKind::Or => format!("(bvor {l} {r})"),
                    AluKind::Xor => format!("(bvxor {l} {r})"),
                    AluKind::Shl => {
                        let mask = if *w64 { 63 } else { 31 };
                        format!("(bvshl {l} (bvand {r} {}))", bv_lit(mask))
                    }
                    AluKind::Lshr => {
                        let mask = if *w64 { 63 } else { 31 };
                        if *w64 {
                            format!("(bvlshr {l} (bvand {r} {}))", bv_lit(mask))
                        } else {
                            format!(
                                "(bvlshr (bvand {l} #x00000000ffffffff) (bvand {r} {}))",
                                bv_lit(mask)
                            )
                        }
                    }
                    AluKind::Ashr => {
                        let mask = if *w64 { 63 } else { 31 };
                        if *w64 {
                            format!("(bvashr {l} (bvand {r} {}))", bv_lit(mask))
                        } else {
                            format!(
                                "((_ zero_extend 32) (bvashr ((_ extract 31 0) {l}) ((_ extract 31 0) (bvand {r} {}))))",
                                bv_lit(mask)
                            )
                        }
                    }
                };
                if *w64 {
                    core
                } else {
                    format!("(bvand {core} #x00000000ffffffff)")
                }
            }
            BvNode::Ite { cond, t, f } => {
                emit_bool(dag, *cond, emitted_bv, emitted_bool, out);
                emit_bv(dag, *t, emitted_bv, emitted_bool, out);
                emit_bv(dag, *f, emitted_bv, emitted_bool, out);
                format!("(ite __b{} __bv{} __bv{})", cond.0, t.0, f.0)
            }
        };
        out.push_str(&format!(
            "(define-fun __bv{} () (_ BitVec 64) {expr})\n",
            id.0
        ));
        emitted_bv[idx] = true;
    }

    fn emit_bool(
        dag: &SymDag,
        id: SymBool,
        emitted_bv: &mut [bool],
        emitted_bool: &mut [bool],
        out: &mut String,
    ) {
        let idx = id.0 as usize;
        if emitted_bool[idx] {
            return;
        }
        let expr = match &dag.bools[idx] {
            BoolNode::Const(b) => String::from(if *b { "true" } else { "false" }),
            BoolNode::Not(a) => {
                emit_bool(dag, *a, emitted_bv, emitted_bool, out);
                format!("(not __b{})", a.0)
            }
            BoolNode::And(a, b) => {
                emit_bool(dag, *a, emitted_bv, emitted_bool, out);
                emit_bool(dag, *b, emitted_bv, emitted_bool, out);
                format!("(and __b{} __b{})", a.0, b.0)
            }
            BoolNode::Or(a, b) => {
                emit_bool(dag, *a, emitted_bv, emitted_bool, out);
                emit_bool(dag, *b, emitted_bv, emitted_bool, out);
                format!("(or __b{} __b{})", a.0, b.0)
            }
            BoolNode::Cmp {
                cond,
                lhs,
                rhs,
                w64,
            } => {
                emit_bv(dag, *lhs, emitted_bv, emitted_bool, out);
                emit_bv(dag, *rhs, emitted_bv, emitted_bool, out);
                let l = mask_smt(&format!("__bv{}", lhs.0), *w64);
                let r = mask_smt(&format!("__bv{}", rhs.0), *w64);
                match cond {
                    Cond::Eq => format!("(= {l} {r})"),
                    Cond::Ne => format!("(not (= {l} {r}))"),
                    Cond::Ult => format!("(bvult {l} {r})"),
                    Cond::Uge => format!("(bvuge {l} {r})"),
                    Cond::Ule => format!("(bvule {l} {r})"),
                    Cond::Ugt => format!("(bvugt {l} {r})"),
                    Cond::Slt => format!("(bvslt {l} {r})"),
                    Cond::Sge => format!("(bvsge {l} {r})"),
                    Cond::Sle => format!("(bvsle {l} {r})"),
                    Cond::Sgt => format!("(bvsgt {l} {r})"),
                }
            }
            BoolNode::Test {
                cond,
                lhs,
                rhs,
                w64,
            } => {
                emit_bv(dag, *lhs, emitted_bv, emitted_bool, out);
                emit_bv(dag, *rhs, emitted_bv, emitted_bool, out);
                let masked = mask_smt(&format!("(bvand __bv{} __bv{})", lhs.0, rhs.0), *w64);
                let zero = if *w64 {
                    "#x0000000000000000"
                } else {
                    "#x00000000"
                };
                match cond {
                    Cond::Eq => format!("(= {masked} {zero})"),
                    Cond::Ne => format!("(not (= {masked} {zero}))"),
                    Cond::Slt => format!("(bvslt {masked} {zero})"),
                    Cond::Sge => format!("(bvsge {masked} {zero})"),
                    Cond::Sle => format!("(bvsle {masked} {zero})"),
                    Cond::Sgt => format!("(bvsgt {masked} {zero})"),
                    _ => String::from("false"),
                }
            }
        };
        out.push_str(&format!("(define-fun __b{} () Bool {expr})\n", id.0));
        emitted_bool[idx] = true;
    }

    while bv_done < dag.bvs.len() || bool_done < dag.bools.len() {
        if bv_done < dag.bvs.len() {
            emit_bv(
                dag,
                SymBv(bv_done as u32),
                &mut emitted_bv,
                &mut emitted_bool,
                &mut out,
            );
            bv_done += 1;
        }
        if bool_done < dag.bools.len() {
            emit_bool(
                dag,
                SymBool(bool_done as u32),
                &mut emitted_bv,
                &mut emitted_bool,
                &mut out,
            );
            bool_done += 1;
        }
    }
    out
}

fn contract_expr_to_qfbv(
    expr: &Expr,
    types: &BTreeMap<String, String>,
    _signed_default: bool,
) -> Result<String, String> {
    match expr {
        Expr::Int(v) => {
            let max_mag = (1i128 << (CONTRACT_BV_WIDTH - 2)) - 1;
            if *v < -max_mag || *v > max_mag {
                return Err(format!(
                    "integer literal {v} exceeds 68-bit mathematical contract range"
                ));
            }
            Ok(bv68_lit(*v))
        }
        Expr::Bool(b) => Ok(String::from(if *b { "true" } else { "false" })),
        Expr::Str(_) => Err(String::from("string predicates unsupported in QF_BV")),
        Expr::Var(name) => {
            let ty = types
                .get(name)
                .ok_or_else(|| format!("unknown variable '{name}' in binary contract"))?;
            if is_bool_ty(ty) {
                Ok(name.clone())
            } else {
                Ok(format!("__m_{name}"))
            }
        }
        Expr::Unary(UnaryOp::Not, inner) => Ok(format!(
            "(not {})",
            contract_expr_to_qfbv(inner, types, true)?
        )),
        Expr::Unary(UnaryOp::Neg, inner) => Ok(format!(
            "(bvneg {})",
            contract_expr_to_qfbv(inner, types, true)?
        )),
        Expr::Unary(UnaryOp::BitNot, inner) => Ok(format!(
            "(bvnot {})",
            contract_expr_to_qfbv(inner, types, true)?
        )),
        Expr::Binary(op, l, r) => {
            let ls = contract_expr_to_qfbv(l, types, true)?;
            let rs = contract_expr_to_qfbv(r, types, true)?;
            let s = match op {
                BinaryOp::Implies => format!("(=> {ls} {rs})"),
                BinaryOp::Or => format!("(or {ls} {rs})"),
                BinaryOp::And => format!("(and {ls} {rs})"),
                BinaryOp::Eq => format!("(= {ls} {rs})"),
                BinaryOp::Ne => format!("(not (= {ls} {rs}))"),
                BinaryOp::Lt => format!("(bvslt {ls} {rs})"),
                BinaryOp::Le => format!("(bvsle {ls} {rs})"),
                BinaryOp::Gt => format!("(bvsgt {ls} {rs})"),
                BinaryOp::Ge => format!("(bvsge {ls} {rs})"),
                BinaryOp::Add => format!("(bvadd {ls} {rs})"),
                BinaryOp::Sub => format!("(bvsub {ls} {rs})"),
                BinaryOp::Mul => format!("(bvmul {ls} {rs})"),
                BinaryOp::Div => format!("(bvsdiv {ls} {rs})"),
                BinaryOp::Mod => format!("(bvsrem {ls} {rs})"),
                BinaryOp::BitAnd => format!("(bvand {ls} {rs})"),
                BinaryOp::BitOr => format!("(bvor {ls} {rs})"),
                BinaryOp::BitXor => format!("(bvxor {ls} {rs})"),
                BinaryOp::Shl => format!("(bvshl {ls} {rs})"),
                BinaryOp::Shr => format!("(bvashr {ls} {rs})"),
            };
            Ok(s)
        }
        Expr::Call(name, args) => match name.as_str() {
            "min" if args.len() == 2 => {
                let a = contract_expr_to_qfbv(&args[0], types, true)?;
                let b = contract_expr_to_qfbv(&args[1], types, true)?;
                Ok(format!("(ite (bvsle {a} {b}) {a} {b})"))
            }
            "max" if args.len() == 2 => {
                let a = contract_expr_to_qfbv(&args[0], types, true)?;
                let b = contract_expr_to_qfbv(&args[1], types, true)?;
                Ok(format!("(ite (bvsge {a} {b}) {a} {b})"))
            }
            "abs" if args.len() == 1 => {
                let a = contract_expr_to_qfbv(&args[0], types, true)?;
                Ok(format!(
                    "(ite (bvslt {a} #x00000000000000000) (bvneg {a}) {a})"
                ))
            }
            "wrap64" if args.len() == 1 => {
                let a = contract_expr_to_qfbv(&args[0], types, true)?;
                Ok(format!("((_ zero_extend 4) ((_ extract 63 0) {a}))"))
            }
            "wrapping_add" if args.len() == 2 => {
                let a = contract_expr_to_qfbv(&args[0], types, true)?;
                let b = contract_expr_to_qfbv(&args[1], types, true)?;
                Ok(format!(
                    "((_ zero_extend 4) (bvadd ((_ extract 63 0) {a}) ((_ extract 63 0) {b})))"
                ))
            }
            "wrapping_sub" if args.len() == 2 => {
                let a = contract_expr_to_qfbv(&args[0], types, true)?;
                let b = contract_expr_to_qfbv(&args[1], types, true)?;
                Ok(format!(
                    "((_ zero_extend 4) (bvsub ((_ extract 63 0) {a}) ((_ extract 63 0) {b})))"
                ))
            }
            "wrapping_mul" if args.len() == 2 => {
                let a = contract_expr_to_qfbv(&args[0], types, true)?;
                let b = contract_expr_to_qfbv(&args[1], types, true)?;
                Ok(format!(
                    "((_ zero_extend 4) (bvmul ((_ extract 63 0) {a}) ((_ extract 63 0) {b})))"
                ))
            }
            _ => Err(format!("builtin '{name}' unsupported in QF_BV")),
        },
    }
}

pub(super) struct LiftedBinaryProblem {
    pub(super) dag: SymDag,
    pub(super) ret_bv: SymBv,
    pub(super) unwind_fail: SymBool,
    pub(super) ordered_params: Vec<String>,
    pub(super) expanded_params: Vec<(String, String)>,
    pub(super) post_bvs: BTreeMap<String, SymBv>,
    pub(super) smt_script: String,
}

fn scalar_byte_size(ty: &str) -> u8 {
    match ty.trim().to_ascii_lowercase().as_str() {
        "u8" | "i8" | "bool" | "boolean" => 1,
        "u16" | "i16" => 2,
        "u32" | "i32" => 4,
        _ => 8,
    }
}

#[allow(clippy::too_many_arguments)]
pub(super) fn lift_binary_to_dag(
    ops: &[MicroOp],
    binary_bytes: Option<&[u8]>,
    arch: BinaryArch,
    abi: CallingAbi,
    contract: &ContractSpec,
    param_order: &[String],
    return_type: &str,
    smt_seed: u32,
) -> Result<LiftedBinaryProblem, String> {
    let ordered_params: Vec<String> = if !param_order.is_empty() {
        param_order.to_vec()
    } else {
        contract.params.keys().cloned().collect()
    };
    let arg_regs = arg_regs_for_abi(abi);

    let ro_vec: Vec<(u64, Vec<u8>)> = binary_bytes
        .and_then(|b| extract_readonly_sections_for_arch(b, Some(arch)).ok())
        .map(|secs| {
            secs.into_iter()
                .filter(|s| s.name != ".text" && s.name != "__TEXT,__text")
                .map(|s| (s.vaddr, s.bytes.to_vec()))
                .collect()
        })
        .unwrap_or_default();

    let mut dag = SymDag::new();
    let mut regs = vec![dag.zero; num_regs_for_abi(abi)];
    let sp_idx = sp_reg_for_abi(abi) as usize;
    regs[sp_idx] = dag.bv_const(STACK_BASE);
    let mut init_mem = SymMemory::with_ro_sections(&dag, Arc::new(ro_vec));

    let mut expanded_params: Vec<(String, String)> = Vec::new();
    let mut post_mem_reads: Vec<(String, u64, u8, bool)> = Vec::new();
    let mut uses_composite_or_mut = parse_composite_type(return_type).is_some();
    let mut reg_cursor = 0usize;

    for (idx, p_name) in ordered_params.iter().enumerate() {
        let p_ty = contract
            .params
            .get(p_name)
            .map(String::as_str)
            .unwrap_or("u64");
        match parse_composite_type(p_ty) {
            Some(CompositeType::MutScalar(inner)) => {
                uses_composite_or_mut = true;
                if reg_cursor >= arg_regs.len() {
                    return Err(format!("exceeded register args for {}", abi.as_str()));
                }
                let ptr = ARG_MEM_BASE + (idx as u64) * 0x1000;
                regs[arg_regs[reg_cursor] as usize] = dag.bv_const(ptr);
                reg_cursor += 1;
                let v = dag.bv_var(p_name);
                let sz = scalar_byte_size(&inner);
                let ptr_bv = dag.bv_const(ptr);
                init_mem.store(&mut dag, ptr_bv, v, sz);
                post_mem_reads.push((p_name.clone(), ptr, sz, is_signed_ty(&inner)));
                expanded_params.push((p_name.clone(), inner));
            }
            Some(CompositeType::FixedArray { elem, len, .. }) => {
                uses_composite_or_mut = true;
                if reg_cursor >= arg_regs.len() {
                    return Err(format!("exceeded register args for {}", abi.as_str()));
                }
                let ptr = ARG_MEM_BASE + (idx as u64) * 0x1000;
                regs[arg_regs[reg_cursor] as usize] = dag.bv_const(ptr);
                reg_cursor += 1;
                let sz = scalar_byte_size(&elem);
                let esigned = is_signed_ty(&elem);
                for k in 0..len {
                    let ename = format!("{p_name}[{k}]");
                    let v = dag.bv_var(&ename);
                    let elem_addr = ptr + (k as u64) * u64::from(sz);
                    let addr_bv = dag.bv_const(elem_addr);
                    init_mem.store(&mut dag, addr_bv, v, sz);
                    post_mem_reads.push((ename.clone(), elem_addr, sz, esigned));
                    expanded_params.push((ename, elem.clone()));
                }
            }
            Some(CompositeType::Struct { fields, mutable }) => {
                uses_composite_or_mut = true;
                if !mutable && fields.len() <= 2 && reg_cursor + fields.len() <= arg_regs.len() {
                    for (fname, fty) in fields {
                        let vname = format!("{p_name}.{fname}");
                        regs[arg_regs[reg_cursor] as usize] = dag.bv_var(&vname);
                        reg_cursor += 1;
                        expanded_params.push((vname, fty));
                    }
                } else {
                    if reg_cursor >= arg_regs.len() {
                        return Err(format!("exceeded register args for {}", abi.as_str()));
                    }
                    let ptr = ARG_MEM_BASE + (idx as u64) * 0x1000;
                    regs[arg_regs[reg_cursor] as usize] = dag.bv_const(ptr);
                    reg_cursor += 1;
                    let mut off = 0u64;
                    for (fname, fty) in fields {
                        let sz = scalar_byte_size(&fty);
                        let align = u64::from(sz).max(1);
                        off = (off + align - 1) & !(align - 1);
                        let vname = format!("{p_name}.{fname}");
                        let v = dag.bv_var(&vname);
                        let addr_bv = dag.bv_const(ptr + off);
                        init_mem.store(&mut dag, addr_bv, v, sz);
                        post_mem_reads.push((vname.clone(), ptr + off, sz, is_signed_ty(&fty)));
                        expanded_params.push((vname, fty));
                        off += u64::from(sz);
                    }
                }
            }
            Some(CompositeType::Tuple(elems)) => {
                uses_composite_or_mut = true;
                if elems.len() <= 2 && reg_cursor + elems.len() <= arg_regs.len() {
                    for (eidx, ety) in elems.into_iter().enumerate() {
                        let vname = format!("{p_name}.{eidx}");
                        regs[arg_regs[reg_cursor] as usize] = dag.bv_var(&vname);
                        reg_cursor += 1;
                        expanded_params.push((vname, ety));
                    }
                } else {
                    return Err(String::from("tuple parameter > 2 fields not modeled in B2"));
                }
            }
            Some(CompositeType::Option(_)) | Some(CompositeType::Result { .. }) => {
                return Err(String::from(
                    "Option/Result layout is unspecified in compiled binaries; use a #[repr(C)] struct for binary B2/V4",
                ));
            }
            None => {
                if reg_cursor >= arg_regs.len() {
                    return Err(format!(
                        "function has {} params, exceeding {} register args for {}",
                        ordered_params.len(),
                        arg_regs.len(),
                        abi.as_str()
                    ));
                }
                regs[arg_regs[reg_cursor] as usize] = dag.bv_var(p_name);
                reg_cursor += 1;
                expanded_params.push((p_name.clone(), String::from(p_ty)));
            }
        }
    }

    let st = SymState {
        regs,
        mem: init_mem,
        flags: SymFlags {
            lhs: dag.zero,
            rhs: dag.zero,
            w64: true,
            is_test: false,
        },
        abi,
        backedges: BTreeMap::new(),
    };
    let mut exec_env = SymExecEnv {
        binary_bytes,
        arch,
        decoded_cache: BTreeMap::new(),
    };
    let init_pc = dag.b_true;
    let exit = sym_exec(
        &mut dag,
        &mut exec_env,
        ops,
        0,
        st,
        init_pc,
        ret_reg_for_abi(abi),
        MAX_SYM_BUDGET,
        0,
    )?;

    let total_fail = dag.bool_or(exit.unwind_fail, exit.mem.rodata_fault);

    // Collect post-state memory bindings & 2-register composite struct/tuple return values
    let mut post_bvs: BTreeMap<String, SymBv> = BTreeMap::new();
    for (vname, addr, sz, signed) in &post_mem_reads {
        let addr_bv = dag.bv_const(*addr);
        let loaded = exit.mem.load(&mut dag, addr_bv, *sz, *signed, true);
        post_bvs.insert(vname.clone(), loaded);
    }
    let sec_ret = exit
        .regs
        .get(secondary_ret_reg_for_abi(abi) as usize)
        .copied()
        .unwrap_or(dag.zero);
    match parse_composite_type(return_type) {
        Some(CompositeType::Struct { fields, .. }) if fields.len() == 2 => {
            post_bvs.insert(format!("result.{}", fields[0].0), exit.ret_val);
            post_bvs.insert(format!("result.{}", fields[1].0), sec_ret);
        }
        Some(CompositeType::Tuple(elems)) if elems.len() == 2 => {
            post_bvs.insert(String::from("result.0"), exit.ret_val);
            post_bvs.insert(String::from("result.1"), sec_ret);
        }
        Some(CompositeType::Option(_)) | Some(CompositeType::Result { .. }) => {
            return Err(String::from(
                "Option/Result return layout is unspecified in compiled binaries; use a #[repr(C)] struct for binary B2/V4",
            ));
        }
        _ => {}
    }

    let mut all_types = expand_composite_params(&contract.params);
    expand_named_type("result", return_type, &mut all_types);
    let signed_ret = is_signed_ty(return_type);

    let req_ast = parse_predicate(&contract.requires_expr)?;
    let ens_ast = parse_predicate(&contract.ensures_expr)?;

    // Build SMT-LIB2 script for Z3 on scalar specs; composite/mutating specs use built-in `cellproof-qfbv-cdcl`
    let mut script = String::new();
    if !uses_composite_or_mut {
        if let (Ok(req_bv), Ok(ens_bv)) = (
            contract_expr_to_qfbv(&req_ast, &all_types, signed_ret),
            contract_expr_to_qfbv(&ens_ast, &all_types, signed_ret),
        ) {
            script.push_str("(set-logic QF_BV)\n");
            script.push_str(&format!("(set-option :smt.random_seed {smt_seed})\n"));
            script.push_str("(set-option :timeout 10000)\n");
            for p_name in &ordered_params {
                let ty = contract
                    .params
                    .get(p_name)
                    .map(String::as_str)
                    .unwrap_or("u64");
                script.push_str(&format!("(declare-const {p_name} (_ BitVec 64))\n"));
                if let Some((lo, hi)) = type_bounds(ty) {
                    if is_signed_ty(ty) && (lo > i64::MIN as i128 || hi < i64::MAX as i128) {
                        script.push_str(&format!(
                            "(assert (and (bvsge {p_name} {}) (bvsle {p_name} {})))\n",
                            bv_lit(lo as i64 as u64),
                            bv_lit(hi as i64 as u64)
                        ));
                    } else if !is_signed_ty(ty) && hi < u64::MAX as i128 {
                        script.push_str(&format!(
                            "(assert (bvule {p_name} {}))\n",
                            bv_lit(hi as u64)
                        ));
                    }
                }
                if !is_bool_ty(ty) {
                    script.push_str(&format!(
                        "(define-fun __m_{p_name} () (_ BitVec 68) {})\n",
                        widen_smt64_to_bv68(p_name, ty)
                    ));
                }
            }
            script.push_str(&emit_dag_smt_defs(&dag));
            if is_bool_ty(return_type) {
                script.push_str(&format!(
                    "(define-fun result () Bool (not (= (bvand __bv{} #x00000000000000ff) #x0000000000000000)))\n",
                    exit.ret_val.0
                ));
            } else {
                script.push_str(&format!(
                    "(define-fun result () (_ BitVec 64) __bv{})\n",
                    exit.ret_val.0
                ));
                script.push_str(&format!(
                    "(define-fun __m_result () (_ BitVec 68) {})\n",
                    widen_smt64_to_bv68("result", return_type)
                ));
            }
            script.push_str(&format!("(assert {req_bv})\n"));
            script.push_str(&format!(
                "(assert (or __b{} (not {ens_bv})))\n",
                total_fail.0
            ));
            script.push_str("(check-sat)\n(get-model)\n");
        }
    }

    Ok(LiftedBinaryProblem {
        dag,
        ret_bv: exit.ret_val,
        unwind_fail: total_fail,
        ordered_params,
        expanded_params,
        post_bvs,
        smt_script: script,
    })
}

#[derive(Clone)]
enum QfBvTerm {
    Bv(Bv),
    Bool(i32),
}

fn lower_contract_expr_to_bv_solver(
    solver: &mut BvSolver,
    expr: &Expr,
    vars: &BTreeMap<String, QfBvTerm>,
) -> Result<QfBvTerm, String> {
    match expr {
        Expr::Int(v) => {
            let max_mag = (1i128 << (CONTRACT_BV_WIDTH - 2)) - 1;
            if *v < -max_mag || *v > max_mag {
                return Err(format!(
                    "integer literal {v} exceeds 68-bit mathematical contract range"
                ));
            }
            Ok(QfBvTerm::Bv(
                solver.bv_const(i128_to_bv68_bits(*v), CONTRACT_BV_WIDTH),
            ))
        }
        Expr::Bool(b) => Ok(QfBvTerm::Bool(if *b { LIT_TRUE } else { LIT_FALSE })),
        Expr::Str(_) => Err(String::from("string predicates unsupported in QF_BV")),
        Expr::Var(name) => match vars.get(name) {
            Some(QfBvTerm::Bv(b)) => Ok(QfBvTerm::Bv(b.clone())),
            Some(QfBvTerm::Bool(l)) => Ok(QfBvTerm::Bool(*l)),
            None => Err(format!("unknown variable '{name}' in binary contract")),
        },
        Expr::Unary(UnaryOp::Not, inner) => {
            let QfBvTerm::Bool(b) = lower_contract_expr_to_bv_solver(solver, inner, vars)? else {
                return Err(String::from("logical not requires boolean"));
            };
            Ok(QfBvTerm::Bool(solver.not(b)))
        }
        Expr::Unary(UnaryOp::Neg, inner) => {
            let QfBvTerm::Bv(v) = lower_contract_expr_to_bv_solver(solver, inner, vars)? else {
                return Err(String::from("unary neg requires bitvector"));
            };
            Ok(QfBvTerm::Bv(solver.bv_neg(&v)))
        }
        Expr::Unary(UnaryOp::BitNot, inner) => {
            let QfBvTerm::Bv(v) = lower_contract_expr_to_bv_solver(solver, inner, vars)? else {
                return Err(String::from("bitnot requires bitvector"));
            };
            Ok(QfBvTerm::Bv(solver.bv_not(&v)))
        }
        Expr::Binary(op, l, r) => {
            let lv = lower_contract_expr_to_bv_solver(solver, l, vars)?;
            let rv = lower_contract_expr_to_bv_solver(solver, r, vars)?;
            match (op, lv, rv) {
                (BinaryOp::Implies, QfBvTerm::Bool(a), QfBvTerm::Bool(b)) => {
                    Ok(QfBvTerm::Bool(solver.implies(a, b)))
                }
                (BinaryOp::Or, QfBvTerm::Bool(a), QfBvTerm::Bool(b)) => {
                    Ok(QfBvTerm::Bool(solver.or(a, b)))
                }
                (BinaryOp::And, QfBvTerm::Bool(a), QfBvTerm::Bool(b)) => {
                    Ok(QfBvTerm::Bool(solver.and(a, b)))
                }
                (BinaryOp::Eq, QfBvTerm::Bool(a), QfBvTerm::Bool(b)) => {
                    Ok(QfBvTerm::Bool(solver.iff(a, b)))
                }
                (BinaryOp::Ne, QfBvTerm::Bool(a), QfBvTerm::Bool(b)) => {
                    Ok(QfBvTerm::Bool(solver.xor(a, b)))
                }
                (BinaryOp::Eq, QfBvTerm::Bv(a), QfBvTerm::Bv(b)) => {
                    Ok(QfBvTerm::Bool(solver.bv_eq(&a, &b)))
                }
                (BinaryOp::Ne, QfBvTerm::Bv(a), QfBvTerm::Bv(b)) => {
                    let eq = solver.bv_eq(&a, &b);
                    Ok(QfBvTerm::Bool(solver.not(eq)))
                }
                (BinaryOp::Lt, QfBvTerm::Bv(a), QfBvTerm::Bv(b)) => {
                    Ok(QfBvTerm::Bool(solver.bv_slt(&a, &b)))
                }
                (BinaryOp::Le, QfBvTerm::Bv(a), QfBvTerm::Bv(b)) => {
                    Ok(QfBvTerm::Bool(solver.bv_sle(&a, &b)))
                }
                (BinaryOp::Gt, QfBvTerm::Bv(a), QfBvTerm::Bv(b)) => {
                    Ok(QfBvTerm::Bool(solver.bv_slt(&b, &a)))
                }
                (BinaryOp::Ge, QfBvTerm::Bv(a), QfBvTerm::Bv(b)) => {
                    Ok(QfBvTerm::Bool(solver.bv_sle(&b, &a)))
                }
                (BinaryOp::Add, QfBvTerm::Bv(a), QfBvTerm::Bv(b)) => {
                    Ok(QfBvTerm::Bv(solver.bv_add(&a, &b)))
                }
                (BinaryOp::Sub, QfBvTerm::Bv(a), QfBvTerm::Bv(b)) => {
                    Ok(QfBvTerm::Bv(solver.bv_sub(&a, &b)))
                }
                (BinaryOp::Mul, QfBvTerm::Bv(a), QfBvTerm::Bv(b)) => {
                    Ok(QfBvTerm::Bv(solver.bv_mul(&a, &b)))
                }
                (BinaryOp::Div, QfBvTerm::Bv(a), QfBvTerm::Bv(b)) => {
                    Ok(QfBvTerm::Bv(solver.bv_sdiv_srem(&a, &b).0))
                }
                (BinaryOp::Mod, QfBvTerm::Bv(a), QfBvTerm::Bv(b)) => {
                    Ok(QfBvTerm::Bv(solver.bv_sdiv_srem(&a, &b).1))
                }
                (BinaryOp::BitAnd, QfBvTerm::Bv(a), QfBvTerm::Bv(b)) => {
                    Ok(QfBvTerm::Bv(solver.bv_and(&a, &b)))
                }
                (BinaryOp::BitOr, QfBvTerm::Bv(a), QfBvTerm::Bv(b)) => {
                    Ok(QfBvTerm::Bv(solver.bv_or(&a, &b)))
                }
                (BinaryOp::BitXor, QfBvTerm::Bv(a), QfBvTerm::Bv(b)) => {
                    Ok(QfBvTerm::Bv(solver.bv_xor(&a, &b)))
                }
                (BinaryOp::Shl, QfBvTerm::Bv(a), QfBvTerm::Bv(b)) => {
                    Ok(QfBvTerm::Bv(solver.bv_shl(&a, &b)))
                }
                (BinaryOp::Shr, QfBvTerm::Bv(a), QfBvTerm::Bv(b)) => {
                    Ok(QfBvTerm::Bv(solver.bv_ashr(&a, &b)))
                }
                _ => Err(String::from("type mismatch in QF_BV binary predicate")),
            }
        }
        Expr::Call(name, args) => match name.as_str() {
            "min" if args.len() == 2 => {
                let QfBvTerm::Bv(a) = lower_contract_expr_to_bv_solver(solver, &args[0], vars)?
                else {
                    return Err(String::from("min requires bitvectors"));
                };
                let QfBvTerm::Bv(b) = lower_contract_expr_to_bv_solver(solver, &args[1], vars)?
                else {
                    return Err(String::from("min requires bitvectors"));
                };
                let c = solver.bv_sle(&a, &b);
                Ok(QfBvTerm::Bv(solver.bv_ite(c, &a, &b)))
            }
            "max" if args.len() == 2 => {
                let QfBvTerm::Bv(a) = lower_contract_expr_to_bv_solver(solver, &args[0], vars)?
                else {
                    return Err(String::from("max requires bitvectors"));
                };
                let QfBvTerm::Bv(b) = lower_contract_expr_to_bv_solver(solver, &args[1], vars)?
                else {
                    return Err(String::from("max requires bitvectors"));
                };
                let c = solver.bv_sle(&b, &a);
                Ok(QfBvTerm::Bv(solver.bv_ite(c, &a, &b)))
            }
            "abs" if args.len() == 1 => {
                let QfBvTerm::Bv(a) = lower_contract_expr_to_bv_solver(solver, &args[0], vars)?
                else {
                    return Err(String::from("abs requires bitvector"));
                };
                let zero = solver.bv_const(0, CONTRACT_BV_WIDTH);
                let neg_c = solver.bv_slt(&a, &zero);
                let neg_a = solver.bv_neg(&a);
                Ok(QfBvTerm::Bv(solver.bv_ite(neg_c, &neg_a, &a)))
            }
            "wrap64" if args.len() == 1 => {
                let QfBvTerm::Bv(a) = lower_contract_expr_to_bv_solver(solver, &args[0], vars)?
                else {
                    return Err(String::from("wrap64 requires bitvector"));
                };
                let lo64 = solver.bv_extract(&a, 63, 0);
                Ok(QfBvTerm::Bv(
                    solver.bv_zero_extend(&lo64, CONTRACT_BV_WIDTH - 64),
                ))
            }
            "wrapping_add" if args.len() == 2 => {
                let QfBvTerm::Bv(a) = lower_contract_expr_to_bv_solver(solver, &args[0], vars)?
                else {
                    return Err(String::from("wrapping_add requires bitvectors"));
                };
                let QfBvTerm::Bv(b) = lower_contract_expr_to_bv_solver(solver, &args[1], vars)?
                else {
                    return Err(String::from("wrapping_add requires bitvectors"));
                };
                let a64 = solver.bv_extract(&a, 63, 0);
                let b64 = solver.bv_extract(&b, 63, 0);
                let sum64 = solver.bv_add(&a64, &b64);
                Ok(QfBvTerm::Bv(
                    solver.bv_zero_extend(&sum64, CONTRACT_BV_WIDTH - 64),
                ))
            }
            "wrapping_sub" if args.len() == 2 => {
                let QfBvTerm::Bv(a) = lower_contract_expr_to_bv_solver(solver, &args[0], vars)?
                else {
                    return Err(String::from("wrapping_sub requires bitvectors"));
                };
                let QfBvTerm::Bv(b) = lower_contract_expr_to_bv_solver(solver, &args[1], vars)?
                else {
                    return Err(String::from("wrapping_sub requires bitvectors"));
                };
                let a64 = solver.bv_extract(&a, 63, 0);
                let b64 = solver.bv_extract(&b, 63, 0);
                let diff64 = solver.bv_sub(&a64, &b64);
                Ok(QfBvTerm::Bv(
                    solver.bv_zero_extend(&diff64, CONTRACT_BV_WIDTH - 64),
                ))
            }
            "wrapping_mul" if args.len() == 2 => {
                let QfBvTerm::Bv(a) = lower_contract_expr_to_bv_solver(solver, &args[0], vars)?
                else {
                    return Err(String::from("wrapping_mul requires bitvectors"));
                };
                let QfBvTerm::Bv(b) = lower_contract_expr_to_bv_solver(solver, &args[1], vars)?
                else {
                    return Err(String::from("wrapping_mul requires bitvectors"));
                };
                let a64 = solver.bv_extract(&a, 63, 0);
                let b64 = solver.bv_extract(&b, 63, 0);
                let prod64 = solver.bv_mul(&a64, &b64);
                Ok(QfBvTerm::Bv(
                    solver.bv_zero_extend(&prod64, CONTRACT_BV_WIDTH - 64),
                ))
            }
            "old" if args.len() == 1 => {
                let mut old_vars = vars.clone();
                for (k, v) in vars {
                    if let Some(stripped) = k.strip_prefix("old::") {
                        old_vars.insert(String::from(stripped), v.clone());
                    }
                }
                lower_contract_expr_to_bv_solver(solver, &args[0], &old_vars)
            }
            "index" if args.len() == 2 => {
                let Expr::Var(base) = &args[0] else {
                    return Err(String::from("index() requires array variable"));
                };
                let QfBvTerm::Bv(idx_bv) =
                    lower_contract_expr_to_bv_solver(solver, &args[1], vars)?
                else {
                    return Err(String::from("index() subscript must be bitvector"));
                };
                let mut elems: Vec<(usize, &QfBvTerm)> = Vec::new();
                for k in 0..64usize {
                    if let Some(v) = vars.get(&format!("{base}[{k}]")) {
                        elems.push((k, v));
                    } else {
                        break;
                    }
                }
                if elems.is_empty() {
                    return Err(format!("unknown binary spec array '{base}'"));
                }
                match elems[0].1 {
                    QfBvTerm::Bv(first_bv) => {
                        let mut acc = first_bv.clone();
                        for (k, term) in elems.into_iter().skip(1) {
                            let QfBvTerm::Bv(ebv) = term else {
                                return Err(String::from("mixed element types in spec array"));
                            };
                            let k_bv = solver.bv_const(k as u128, CONTRACT_BV_WIDTH);
                            let eq = solver.bv_eq(&idx_bv, &k_bv);
                            acc = solver.bv_ite(eq, ebv, &acc);
                        }
                        Ok(QfBvTerm::Bv(acc))
                    }
                    QfBvTerm::Bool(first_b) => {
                        let mut acc = *first_b;
                        for (k, term) in elems.into_iter().skip(1) {
                            let QfBvTerm::Bool(eb) = term else {
                                return Err(String::from("mixed element types in spec array"));
                            };
                            let k_bv = solver.bv_const(k as u128, CONTRACT_BV_WIDTH);
                            let eq = solver.bv_eq(&idx_bv, &k_bv);
                            acc = solver.mux(eq, *eb, acc);
                        }
                        Ok(QfBvTerm::Bool(acc))
                    }
                }
            }
            "len" if args.len() == 1 => {
                let Expr::Var(base) = &args[0] else {
                    return Err(String::from("len() requires array variable"));
                };
                let mut count = 0usize;
                while vars.contains_key(&format!("{base}[{count}]")) {
                    count += 1;
                }
                if count > 0 {
                    Ok(QfBvTerm::Bv(
                        solver.bv_const(count as u128, CONTRACT_BV_WIDTH),
                    ))
                } else {
                    Err(format!("unknown array length for '{base}'"))
                }
            }
            _ => Err(format!("builtin '{name}' unsupported in QF_BV")),
        },
    }
}

fn bitblast_sym_dag_bv(
    dag: &SymDag,
    id: SymBv,
    solver: &mut BvSolver,
    bv_memo: &mut [Option<Bv>],
    bool_memo: &mut [Option<i32>],
) -> Bv {
    let idx = id.0 as usize;
    if let Some(cached) = &bv_memo[idx] {
        return cached.clone();
    }
    let res = match &dag.bvs[idx] {
        BvNode::Const(v) => solver.bv_const(u128::from(*v), 64),
        BvNode::Var(name) => solver.bv_var(name, 64),
        BvNode::Not(a) => {
            let av = bitblast_sym_dag_bv(dag, *a, solver, bv_memo, bool_memo);
            solver.bv_not(&av)
        }
        BvNode::Neg(a) => {
            let av = bitblast_sym_dag_bv(dag, *a, solver, bv_memo, bool_memo);
            solver.bv_neg(&av)
        }
        BvNode::Sext8(a) => {
            let av = bitblast_sym_dag_bv(dag, *a, solver, bv_memo, bool_memo);
            let lo = solver.bv_extract(&av, 7, 0);
            solver.bv_sign_extend(&lo, 56)
        }
        BvNode::Sext16(a) => {
            let av = bitblast_sym_dag_bv(dag, *a, solver, bv_memo, bool_memo);
            let lo = solver.bv_extract(&av, 15, 0);
            solver.bv_sign_extend(&lo, 48)
        }
        BvNode::Sext32(a) => {
            let av = bitblast_sym_dag_bv(dag, *a, solver, bv_memo, bool_memo);
            let lo = solver.bv_extract(&av, 31, 0);
            solver.bv_sign_extend(&lo, 32)
        }
        BvNode::Bin {
            kind,
            lhs,
            rhs,
            w64,
        } => {
            let l = bitblast_sym_dag_bv(dag, *lhs, solver, bv_memo, bool_memo);
            let r = bitblast_sym_dag_bv(dag, *rhs, solver, bv_memo, bool_memo);
            let core = match kind {
                AluKind::Add => solver.bv_add(&l, &r),
                AluKind::Sub => solver.bv_sub(&l, &r),
                AluKind::Mul => solver.bv_mul(&l, &r),
                AluKind::Udiv => {
                    if *w64 {
                        solver.bv_udiv_urem(&l, &r).0
                    } else {
                        let l32 = solver.bv_extract(&l, 31, 0);
                        let r32 = solver.bv_extract(&r, 31, 0);
                        let q32 = solver.bv_udiv_urem(&l32, &r32).0;
                        solver.bv_zero_extend(&q32, 32)
                    }
                }
                AluKind::Sdiv => {
                    if *w64 {
                        solver.bv_sdiv_srem(&l, &r).0
                    } else {
                        let l32 = solver.bv_extract(&l, 31, 0);
                        let r32 = solver.bv_extract(&r, 31, 0);
                        let q32 = solver.bv_sdiv_srem(&l32, &r32).0;
                        solver.bv_zero_extend(&q32, 32)
                    }
                }
                AluKind::Urem => {
                    if *w64 {
                        solver.bv_udiv_urem(&l, &r).1
                    } else {
                        let l32 = solver.bv_extract(&l, 31, 0);
                        let r32 = solver.bv_extract(&r, 31, 0);
                        let rem32 = solver.bv_udiv_urem(&l32, &r32).1;
                        solver.bv_zero_extend(&rem32, 32)
                    }
                }
                AluKind::Srem => {
                    if *w64 {
                        solver.bv_sdiv_srem(&l, &r).1
                    } else {
                        let l32 = solver.bv_extract(&l, 31, 0);
                        let r32 = solver.bv_extract(&r, 31, 0);
                        let rem32 = solver.bv_sdiv_srem(&l32, &r32).1;
                        solver.bv_zero_extend(&rem32, 32)
                    }
                }
                AluKind::And => solver.bv_and(&l, &r),
                AluKind::Or => solver.bv_or(&l, &r),
                AluKind::Xor => solver.bv_xor(&l, &r),
                AluKind::Shl => {
                    let mask = solver.bv_const(if *w64 { 63 } else { 31 }, 64);
                    let sh = solver.bv_and(&r, &mask);
                    solver.bv_shl(&l, &sh)
                }
                AluKind::Lshr => {
                    let mask = solver.bv_const(if *w64 { 63 } else { 31 }, 64);
                    let sh = solver.bv_and(&r, &mask);
                    if *w64 {
                        solver.bv_lshr(&l, &sh)
                    } else {
                        let lo = solver.bv_extract(&l, 31, 0);
                        let zext = solver.bv_zero_extend(&lo, 32);
                        solver.bv_lshr(&zext, &sh)
                    }
                }
                AluKind::Ashr => {
                    let mask = solver.bv_const(if *w64 { 63 } else { 31 }, 64);
                    let sh = solver.bv_and(&r, &mask);
                    if *w64 {
                        solver.bv_ashr(&l, &sh)
                    } else {
                        let l32 = solver.bv_extract(&l, 31, 0);
                        let sh32 = solver.bv_extract(&sh, 31, 0);
                        let r32 = solver.bv_ashr(&l32, &sh32);
                        solver.bv_zero_extend(&r32, 32)
                    }
                }
            };
            if *w64 {
                core
            } else {
                let lo = solver.bv_extract(&core, 31, 0);
                solver.bv_zero_extend(&lo, 32)
            }
        }
        BvNode::Ite { cond, t, f } => {
            let c = bitblast_sym_dag_bool(dag, *cond, solver, bv_memo, bool_memo);
            let tv = bitblast_sym_dag_bv(dag, *t, solver, bv_memo, bool_memo);
            let fv = bitblast_sym_dag_bv(dag, *f, solver, bv_memo, bool_memo);
            solver.bv_ite(c, &tv, &fv)
        }
    };
    bv_memo[idx] = Some(res.clone());
    res
}

fn bitblast_sym_dag_bool(
    dag: &SymDag,
    id: SymBool,
    solver: &mut BvSolver,
    bv_memo: &mut [Option<Bv>],
    bool_memo: &mut [Option<i32>],
) -> i32 {
    let idx = id.0 as usize;
    if let Some(cached) = bool_memo[idx] {
        return cached;
    }
    let res = match &dag.bools[idx] {
        BoolNode::Const(b) => {
            if *b {
                LIT_TRUE
            } else {
                LIT_FALSE
            }
        }
        BoolNode::Not(a) => {
            let av = bitblast_sym_dag_bool(dag, *a, solver, bv_memo, bool_memo);
            solver.not(av)
        }
        BoolNode::And(a, b) => {
            let av = bitblast_sym_dag_bool(dag, *a, solver, bv_memo, bool_memo);
            let bv = bitblast_sym_dag_bool(dag, *b, solver, bv_memo, bool_memo);
            solver.and(av, bv)
        }
        BoolNode::Or(a, b) => {
            let av = bitblast_sym_dag_bool(dag, *a, solver, bv_memo, bool_memo);
            let bv = bitblast_sym_dag_bool(dag, *b, solver, bv_memo, bool_memo);
            solver.or(av, bv)
        }
        BoolNode::Cmp {
            cond,
            lhs,
            rhs,
            w64,
        } => {
            let l_full = bitblast_sym_dag_bv(dag, *lhs, solver, bv_memo, bool_memo);
            let r_full = bitblast_sym_dag_bv(dag, *rhs, solver, bv_memo, bool_memo);
            let (l, r) = if *w64 {
                (l_full, r_full)
            } else {
                (
                    solver.bv_extract(&l_full, 31, 0),
                    solver.bv_extract(&r_full, 31, 0),
                )
            };
            match cond {
                Cond::Eq => solver.bv_eq(&l, &r),
                Cond::Ne => {
                    let e = solver.bv_eq(&l, &r);
                    solver.not(e)
                }
                Cond::Ult => solver.bv_ult(&l, &r),
                Cond::Uge => {
                    let lt = solver.bv_ult(&l, &r);
                    solver.not(lt)
                }
                Cond::Ule => solver.bv_ule(&l, &r),
                Cond::Ugt => solver.bv_ult(&r, &l),
                Cond::Slt => solver.bv_slt(&l, &r),
                Cond::Sge => {
                    let lt = solver.bv_slt(&l, &r);
                    solver.not(lt)
                }
                Cond::Sle => solver.bv_sle(&l, &r),
                Cond::Sgt => solver.bv_slt(&r, &l),
            }
        }
        BoolNode::Test {
            cond,
            lhs,
            rhs,
            w64,
        } => {
            let l_full = bitblast_sym_dag_bv(dag, *lhs, solver, bv_memo, bool_memo);
            let r_full = bitblast_sym_dag_bv(dag, *rhs, solver, bv_memo, bool_memo);
            let m_full = solver.bv_and(&l_full, &r_full);
            let (m, w) = if *w64 {
                (m_full, 64)
            } else {
                (solver.bv_extract(&m_full, 31, 0), 32)
            };
            let zero = solver.bv_const(0, w);
            match cond {
                Cond::Eq => solver.bv_eq(&m, &zero),
                Cond::Ne => {
                    let e = solver.bv_eq(&m, &zero);
                    solver.not(e)
                }
                Cond::Slt => solver.bv_slt(&m, &zero),
                Cond::Sge => {
                    let lt = solver.bv_slt(&m, &zero);
                    solver.not(lt)
                }
                Cond::Sle => solver.bv_sle(&m, &zero),
                Cond::Sgt => solver.bv_slt(&zero, &m),
                _ => LIT_FALSE,
            }
        }
    };
    bool_memo[idx] = Some(res);
    res
}

pub(super) enum BuiltinSolveResult {
    Proved {
        elapsed_ms: u64,
        rup_clauses: usize,
        rup_derived: usize,
    },
    Counterexample {
        inputs: BTreeMap<String, String>,
        elapsed_ms: u64,
    },
    Unknown,
}

pub(super) fn solve_lifted_with_builtin_qfbv(
    problem: &LiftedBinaryProblem,
    contract: &ContractSpec,
    return_type: &str,
    limits: &RunnerLimits,
) -> BuiltinSolveResult {
    let start = std::time::Instant::now();
    let mut solver = BvSolver::new();
    let mut pre_vars: BTreeMap<String, QfBvTerm> = BTreeMap::new();

    let mut all_types = expand_composite_params(&contract.params);
    expand_named_type("result", return_type, &mut all_types);

    for (p_name, ty) in &problem.expanded_params {
        let bv = solver.bv_var(p_name, 64);
        if is_bool_ty(ty) {
            let low8 = solver.bv_extract(&bv, 7, 0);
            let z8 = solver.bv_const(0, 8);
            let is_z = solver.bv_eq(&low8, &z8);
            let b_lit = solver.not(is_z);
            pre_vars.insert(p_name.clone(), QfBvTerm::Bool(b_lit));
            pre_vars.insert(format!("old::{p_name}"), QfBvTerm::Bool(b_lit));
        } else {
            if let Some((lo, hi)) = type_bounds(ty) {
                if is_signed_ty(ty) && (lo > i64::MIN as i128 || hi < i64::MAX as i128) {
                    let lo_bv = solver.bv_const(u128::from(lo as i64 as u64), 64);
                    let hi_bv = solver.bv_const(u128::from(hi as i64 as u64), 64);
                    let ge = solver.bv_sle(&lo_bv, &bv);
                    let le = solver.bv_sle(&bv, &hi_bv);
                    solver.assert_true(ge);
                    solver.assert_true(le);
                } else if !is_signed_ty(ty) && hi < u64::MAX as i128 {
                    let hi_bv = solver.bv_const(u128::from(hi as u64), 64);
                    let le = solver.bv_ule(&bv, &hi_bv);
                    solver.assert_true(le);
                }
            }
            let math_bv = widen_bv64_to_contract(&solver, &bv, ty);
            pre_vars.insert(p_name.clone(), QfBvTerm::Bv(math_bv.clone()));
            pre_vars.insert(format!("old::{p_name}"), QfBvTerm::Bv(math_bv));
        }
    }

    let mut bv_memo = vec![None; problem.dag.bvs.len()];
    let mut bool_memo = vec![None; problem.dag.bools.len()];
    let ret_bv = bitblast_sym_dag_bv(
        &problem.dag,
        problem.ret_bv,
        &mut solver,
        &mut bv_memo,
        &mut bool_memo,
    );
    let unwind_lit = bitblast_sym_dag_bool(
        &problem.dag,
        problem.unwind_fail,
        &mut solver,
        &mut bv_memo,
        &mut bool_memo,
    );

    let mut post_vars = pre_vars.clone();
    for (k, &sym_id) in &problem.post_bvs {
        let bv = bitblast_sym_dag_bv(
            &problem.dag,
            sym_id,
            &mut solver,
            &mut bv_memo,
            &mut bool_memo,
        );
        let k_ty = all_types.get(k).map(String::as_str).unwrap_or("u64");
        if is_bool_ty(k_ty) {
            let low8 = solver.bv_extract(&bv, 7, 0);
            let z8 = solver.bv_const(0, 8);
            let is_z = solver.bv_eq(&low8, &z8);
            post_vars.insert(k.clone(), QfBvTerm::Bool(solver.not(is_z)));
        } else {
            let math_bv = widen_bv64_to_contract(&solver, &bv, k_ty);
            post_vars.insert(k.clone(), QfBvTerm::Bv(math_bv));
        }
    }

    if is_bool_ty(return_type) {
        let low8 = solver.bv_extract(&ret_bv, 7, 0);
        let z8 = solver.bv_const(0, 8);
        let is_z = solver.bv_eq(&low8, &z8);
        post_vars.insert(String::from("result"), QfBvTerm::Bool(solver.not(is_z)));
    } else {
        let math_ret = widen_bv64_to_contract(&solver, &ret_bv, return_type);
        post_vars.insert(String::from("result"), QfBvTerm::Bv(math_ret));
    }

    let (req_ast, ens_ast) = match (
        parse_predicate(&contract.requires_expr),
        parse_predicate(&contract.ensures_expr),
    ) {
        (Ok(r), Ok(e)) => (r, e),
        (Err(_), _) | (_, Err(_)) => return BuiltinSolveResult::Unknown,
    };
    let req_lit = match lower_contract_expr_to_bv_solver(&mut solver, &req_ast, &pre_vars) {
        Ok(QfBvTerm::Bool(l)) => l,
        _ => return BuiltinSolveResult::Unknown,
    };
    let ens_lit = match lower_contract_expr_to_bv_solver(&mut solver, &ens_ast, &post_vars) {
        Ok(QfBvTerm::Bool(l)) => l,
        _ => return BuiltinSolveResult::Unknown,
    };

    // Assert: requires && (unwind_fail || !ensures)
    let not_ens = solver.not(ens_lit);
    let violated = solver.or(unwind_lit, not_ens);
    solver.assert_true(req_lit);
    solver.assert_true(violated);

    let outcome = solver.solve(
        DEFAULT_MAX_CONFLICTS,
        limits.timeout_ms.min(8_000),
        limits.cancel_token.as_ref(),
    );
    let elapsed_ms = start.elapsed().as_millis() as u64;
    match outcome {
        SatOutcome::Unsat => match solver.verify_last_unsat_rup() {
            Ok(rup) => BuiltinSolveResult::Proved {
                elapsed_ms,
                rup_clauses: rup.original_clause_count,
                rup_derived: rup.derived_clause_count,
            },
            Err(_) => BuiltinSolveResult::Unknown,
        },
        SatOutcome::Sat(model) => {
            let mut inputs = BTreeMap::new();
            for (p_name, ty) in &problem.expanded_params {
                if is_signed_ty(ty) {
                    if let Some(v) = solver.model_i128(&model, p_name, true) {
                        inputs.insert(p_name.clone(), v.to_string());
                    }
                } else if let Some(v) = solver.model_u64(&model, p_name) {
                    inputs.insert(p_name.clone(), v.to_string());
                }
            }
            BuiltinSolveResult::Counterexample { inputs, elapsed_ms }
        }
        SatOutcome::Unknown(_) => BuiltinSolveResult::Unknown,
    }
}
