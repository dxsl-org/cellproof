// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Dual `QF_BV` backend lowering for Layer B2: linear 68-bit SMT-LIB2 emission for Z3 and
//! direct Pure-Rust `BvSolver` (`cellproof-qfbv-cdcl+rup`) bit-blasting.

use std::collections::BTreeMap;
use std::sync::Arc;

use cellproof_core::binary::{
    extract_readonly_sections_for_arch, inspect_binary_for_arch, symbol_matches, BinaryArch,
    CallingAbi,
};
use cellproof_core::vacuity_ast::{
    expand_composite_params, expand_named_type, parse_composite_type, parse_predicate, type_bounds,
    BinaryOp, CompositeType, ContractSpec, Expr, UnaryOp,
};

use crate::adapters::CalleeContractSummary;
use crate::qfbv_solver::{
    lower_contract_expr_dyn, Bv, BvSolver, ContractBvTerm, SatOutcome, DEFAULT_MAX_CONFLICTS,
    LIT_FALSE, LIT_TRUE,
};
use crate::runner::RunnerLimits;

use super::sym_dag::{
    sym_exec, BinaryTrapSite, BoolNode, BvNode, FlagOp, FrameCtx, ModularCallSite, SymBool, SymBv,
    SymDag, SymExecEnv, SymFlags, SymMemory, SymState,
};
use super::{
    arg_regs_for_abi, num_regs_for_abi, ret_reg_for_abi, secondary_ret_reg_for_abi, sp_reg_for_abi,
    AluKind, Cond, MicroOp, ARG_MEM_BASE, MAX_LOOP_UNROLL, MAX_SYM_BUDGET, RET_ADDR_SENTINEL,
    STACK_BASE,
};

// ---------------------------------------------------------------------------
// Section 5: Dual Backend Lowering (Linear 136-bit SMT-LIB2 for Z3 + Dynamic Pure-Rust BvSolver)
// ---------------------------------------------------------------------------

const CONTRACT_SMT_WIDTH: usize = 136;

fn bv_lit(v: u64) -> String {
    format!("#x{v:016x}")
}

fn bv_smt_lit(v: i128) -> String {
    let hi_byte: u8 = if v < 0 { 0xff } else { 0x00 };
    format!("#x{hi_byte:02x}{:032x}", v as u128)
}

fn is_bool_ty(ty: &str) -> bool {
    matches!(ty.trim().to_ascii_lowercase().as_str(), "bool" | "boolean")
}

fn widen_smt64_to_contract(expr64: &str, ty: &str) -> String {
    match ty.trim().to_ascii_lowercase().as_str() {
        "i8" => format!("((_ sign_extend 128) ((_ extract 7 0) {expr64}))"),
        "u8" => format!("((_ zero_extend 128) ((_ extract 7 0) {expr64}))"),
        "i16" => format!("((_ sign_extend 120) ((_ extract 15 0) {expr64}))"),
        "u16" => format!("((_ zero_extend 120) ((_ extract 15 0) {expr64}))"),
        "i32" => format!("((_ sign_extend 104) ((_ extract 31 0) {expr64}))"),
        "u32" => format!("((_ zero_extend 104) ((_ extract 31 0) {expr64}))"),
        t if is_signed_ty(t) => format!("((_ sign_extend 72) {expr64})"),
        _ => format!("((_ zero_extend 72) {expr64})"),
    }
}

fn widen_bv64_to_dyn_contract(solver: &BvSolver, bv: &Bv, ty: &str) -> ContractBvTerm {
    match ty.trim().to_ascii_lowercase().as_str() {
        "i8" => ContractBvTerm::Int {
            bv: solver.bv_extract(bv, 7, 0),
            orig_width: 8,
            orig_signed: true,
        },
        "u8" => {
            let lo = solver.bv_extract(bv, 7, 0);
            ContractBvTerm::Int {
                bv: solver.bv_zero_extend(&lo, 1),
                orig_width: 8,
                orig_signed: false,
            }
        }
        "i16" => ContractBvTerm::Int {
            bv: solver.bv_extract(bv, 15, 0),
            orig_width: 16,
            orig_signed: true,
        },
        "u16" => {
            let lo = solver.bv_extract(bv, 15, 0);
            ContractBvTerm::Int {
                bv: solver.bv_zero_extend(&lo, 1),
                orig_width: 16,
                orig_signed: false,
            }
        }
        "i32" => ContractBvTerm::Int {
            bv: solver.bv_extract(bv, 31, 0),
            orig_width: 32,
            orig_signed: true,
        },
        "u32" => {
            let lo = solver.bv_extract(bv, 31, 0);
            ContractBvTerm::Int {
                bv: solver.bv_zero_extend(&lo, 1),
                orig_width: 32,
                orig_signed: false,
            }
        }
        t if is_signed_ty(t) => ContractBvTerm::Int {
            bv: bv.clone(),
            orig_width: 64,
            orig_signed: true,
        },
        _ => ContractBvTerm::Int {
            bv: solver.bv_zero_extend(bv, 1),
            orig_width: 64,
            orig_signed: false,
        },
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
            BvNode::MulHi {
                lhs,
                rhs,
                signed,
                w64,
            } => {
                emit_bv(dag, *lhs, emitted_bv, emitted_bool, out);
                emit_bv(dag, *rhs, emitted_bv, emitted_bool, out);
                let l = format!("__bv{}", lhs.0);
                let r = format!("__bv{}", rhs.0);
                let ext = if *signed {
                    "sign_extend"
                } else {
                    "zero_extend"
                };
                if *w64 {
                    format!("((_ extract 127 64) (bvmul ((_ {ext} 64) {l}) ((_ {ext} 64) {r})))")
                } else {
                    format!(
                        "((_ zero_extend 32) ((_ extract 63 32) (bvmul ((_ {ext} 32) ((_ extract 31 0) {l})) ((_ {ext} 32) ((_ extract 31 0) {r})))))"
                    )
                }
            }
            BvNode::MulHiSu { lhs, rhs } => {
                emit_bv(dag, *lhs, emitted_bv, emitted_bool, out);
                emit_bv(dag, *rhs, emitted_bv, emitted_bool, out);
                let l = format!("__bv{}", lhs.0);
                let r = format!("__bv{}", rhs.0);
                format!("((_ extract 127 64) (bvmul ((_ sign_extend 64) {l}) ((_ zero_extend 64) {r})))")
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

fn contract_expr_to_qfbv_with_prefix(
    expr: &Expr,
    types: &BTreeMap<String, String>,
    prefix: &str,
) -> Result<String, String> {
    match expr {
        Expr::Int(v) => Ok(bv_smt_lit(*v)),
        Expr::Bool(b) => Ok(String::from(if *b { "true" } else { "false" })),
        Expr::Str(_) => Err(String::from("string predicates unsupported in QF_BV")),
        Expr::Var(name) => {
            let ty = types
                .get(name)
                .ok_or_else(|| format!("unknown variable '{name}' in binary contract"))?;
            if is_bool_ty(ty) {
                Ok(format!("{prefix}{name}"))
            } else if prefix.is_empty() {
                Ok(format!("__m_{name}"))
            } else {
                Ok(format!("{prefix}{name}"))
            }
        }
        Expr::Unary(UnaryOp::Not, inner) => Ok(format!(
            "(not {})",
            contract_expr_to_qfbv_with_prefix(inner, types, prefix)?
        )),
        Expr::Unary(UnaryOp::Neg, inner) => Ok(format!(
            "(bvneg {})",
            contract_expr_to_qfbv_with_prefix(inner, types, prefix)?
        )),
        Expr::Unary(UnaryOp::BitNot, inner) => Ok(format!(
            "(bvnot {})",
            contract_expr_to_qfbv_with_prefix(inner, types, prefix)?
        )),
        Expr::Binary(op, l, r) => {
            let ls = contract_expr_to_qfbv_with_prefix(l, types, prefix)?;
            let rs = contract_expr_to_qfbv_with_prefix(r, types, prefix)?;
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
                let a = contract_expr_to_qfbv_with_prefix(&args[0], types, prefix)?;
                let b = contract_expr_to_qfbv_with_prefix(&args[1], types, prefix)?;
                Ok(format!("(ite (bvsle {a} {b}) {a} {b})"))
            }
            "max" if args.len() == 2 => {
                let a = contract_expr_to_qfbv_with_prefix(&args[0], types, prefix)?;
                let b = contract_expr_to_qfbv_with_prefix(&args[1], types, prefix)?;
                Ok(format!("(ite (bvsge {a} {b}) {a} {b})"))
            }
            "abs" if args.len() == 1 => {
                let a = contract_expr_to_qfbv_with_prefix(&args[0], types, prefix)?;
                Ok(format!(
                    "(ite (bvslt {a} {}) (bvneg {a}) {a})",
                    bv_smt_lit(0)
                ))
            }
            "floor_div" | "floor_mod" if args.len() == 2 => {
                let a = contract_expr_to_qfbv_with_prefix(&args[0], types, prefix)?;
                let b = contract_expr_to_qfbv_with_prefix(&args[1], types, prefix)?;
                let z = bv_smt_lit(0);
                let one = bv_smt_lit(1);
                let q = format!("(bvsdiv {a} {b})");
                let rem = format!("(bvsrem {a} {b})");
                let adj =
                    format!("(and (not (= {rem} {z})) (not (= (bvslt {a} {z}) (bvslt {b} {z}))))");
                if name == "floor_div" {
                    Ok(format!("(ite {adj} (bvsub {q} {one}) {q})"))
                } else {
                    Ok(format!("(ite {adj} (bvadd {rem} {b}) {rem})"))
                }
            }
            "wrap64" if args.len() == 1 => {
                let a = contract_expr_to_qfbv_with_prefix(&args[0], types, prefix)?;
                Ok(format!("((_ zero_extend 72) ((_ extract 63 0) {a}))"))
            }
            "wrapping_add" if args.len() == 2 => {
                let a = contract_expr_to_qfbv_with_prefix(&args[0], types, prefix)?;
                let b = contract_expr_to_qfbv_with_prefix(&args[1], types, prefix)?;
                Ok(format!(
                    "((_ zero_extend 72) (bvadd ((_ extract 63 0) {a}) ((_ extract 63 0) {b})))"
                ))
            }
            "wrapping_sub" if args.len() == 2 => {
                let a = contract_expr_to_qfbv_with_prefix(&args[0], types, prefix)?;
                let b = contract_expr_to_qfbv_with_prefix(&args[1], types, prefix)?;
                Ok(format!(
                    "((_ zero_extend 72) (bvsub ((_ extract 63 0) {a}) ((_ extract 63 0) {b})))"
                ))
            }
            "wrapping_mul" if args.len() == 2 => {
                let a = contract_expr_to_qfbv_with_prefix(&args[0], types, prefix)?;
                let b = contract_expr_to_qfbv_with_prefix(&args[1], types, prefix)?;
                Ok(format!(
                    "((_ zero_extend 72) (bvmul ((_ extract 63 0) {a}) ((_ extract 63 0) {b})))"
                ))
            }
            _ => Err(format!("builtin '{name}' unsupported in QF_BV")),
        },
    }
}

fn contract_expr_to_qfbv(
    expr: &Expr,
    types: &BTreeMap<String, String>,
    _signed_default: bool,
) -> Result<String, String> {
    contract_expr_to_qfbv_with_prefix(expr, types, "")
}

pub(super) struct LiftedBinaryProblem {
    pub(super) dag: SymDag,
    pub(super) ret_bv: SymBv,
    pub(super) unwind_fail: SymBool,
    pub(super) trap_sites: Vec<BinaryTrapSite>,
    pub(super) ordered_params: Vec<String>,
    pub(super) expanded_params: Vec<(String, String)>,
    pub(super) post_bvs: BTreeMap<String, SymBv>,
    pub(super) modular_calls: Vec<ModularCallSite>,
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
pub(super) fn lift_binary_to_dag_with_callees(
    ops: &[MicroOp],
    op_offsets: &[usize],
    binary_bytes: Option<&[u8]>,
    self_addr: u64,
    arch: BinaryArch,
    abi: CallingAbi,
    contract: &ContractSpec,
    param_order: &[String],
    return_type: &str,
    smt_seed: u32,
    callee_contracts: &BTreeMap<String, CalleeContractSummary>,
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

    // Win64 reserves 32 bytes of caller-allocated shadow space `[rsp+8..rsp+40]`
    let stack_top_write = if abi == CallingAbi::Win64 {
        STACK_BASE + 40
    } else {
        STACK_BASE + 8
    };
    let mut writable_ranges: Vec<(u64, u64)> = vec![(STACK_BASE - 0x10000, stack_top_write)];
    let mut readable_ranges: Vec<(u64, u64)> = vec![(STACK_BASE - 0x10000, stack_top_write)];
    for (vaddr, bytes) in &ro_vec {
        if !bytes.is_empty() {
            readable_ranges.push((*vaddr, vaddr.wrapping_add(bytes.len() as u64)));
        }
    }

    // Multi-pointer aliasing guard: reject C/Zig raw pointer params when >= 2 pointer params exist
    // and at least one is mutable (Rust `&mut` guarantees disjointness via borrow checker).
    let mut ptr_param_count = 0usize;
    let mut mut_ptr_count = 0usize;
    let mut has_raw_star_ptr = false;
    for p_name in &ordered_params {
        let p_ty = contract
            .params
            .get(p_name)
            .map(String::as_str)
            .unwrap_or("u64");
        if p_ty.contains('*') {
            has_raw_star_ptr = true;
        }
        match parse_composite_type(p_ty) {
            Some(CompositeType::MutScalar(_)) => {
                ptr_param_count += 1;
                mut_ptr_count += 1;
            }
            Some(CompositeType::FixedArray { mutable, .. }) => {
                ptr_param_count += 1;
                if mutable {
                    mut_ptr_count += 1;
                }
            }
            Some(CompositeType::Struct { mutable: true, .. }) => {
                ptr_param_count += 1;
                mut_ptr_count += 1;
            }
            _ => {}
        }
    }
    if has_raw_star_ptr && ptr_param_count >= 2 && mut_ptr_count >= 1 {
        return Err(String::from(
            "SubsetRefused: raw pointer parameters may alias; B2 assumes disjoint memory regions (use Rust &mut or single mutable pointer)",
        ));
    }

    let mut init_mem = SymMemory::with_ro_sections(
        &dag,
        Arc::new(ro_vec),
        Arc::new(Vec::new()),
        Arc::new(Vec::new()),
    );
    if matches!(abi, CallingAbi::SysVAmd64 | CallingAbi::Win64) {
        let sp_bv = dag.bv_const(STACK_BASE);
        let ret_tok = dag.bv_const(RET_ADDR_SENTINEL);
        init_mem.store(&mut dag, sp_bv, ret_tok, 8);
    }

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
                writable_ranges.push((ptr, ptr + u64::from(sz)));
                readable_ranges.push((ptr, ptr + u64::from(sz)));
                post_mem_reads.push((p_name.clone(), ptr, sz, is_signed_ty(&inner)));
                expanded_params.push((p_name.clone(), inner));
            }
            Some(CompositeType::FixedArray { elem, len, mutable }) => {
                uses_composite_or_mut = true;
                if reg_cursor >= arg_regs.len() {
                    return Err(format!("exceeded register args for {}", abi.as_str()));
                }
                let ptr = ARG_MEM_BASE + (idx as u64) * 0x1000;
                regs[arg_regs[reg_cursor] as usize] = dag.bv_const(ptr);
                reg_cursor += 1;
                let sz = scalar_byte_size(&elem);
                let esigned = is_signed_ty(&elem);
                let total_len = (len as u64) * u64::from(sz);
                if mutable {
                    writable_ranges.push((ptr, ptr + total_len));
                }
                readable_ranges.push((ptr, ptr + total_len));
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
                    if mutable {
                        writable_ranges.push((ptr, ptr + off));
                    }
                    readable_ranges.push((ptr, ptr + off));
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
            Some(CompositeType::Option(_))
            | Some(CompositeType::Result { .. })
            | Some(CompositeType::BoundedSlice { .. }) => {
                return Err(String::from(
                    "Option/Result/BoundedSlice layout is unspecified in compiled binaries; use a fixed array or #[repr(C)] struct for binary B2/V4",
                ));
            }
            None => {
                let sym_var = dag.bv_var(p_name);
                if reg_cursor < arg_regs.len() {
                    regs[arg_regs[reg_cursor] as usize] = sym_var;
                } else {
                    let stack_slot = reg_cursor - arg_regs.len();
                    if stack_slot >= 8 {
                        return Err(format!(
                            "function has {} params, exceeding stack-arg limit for {}",
                            ordered_params.len(),
                            abi.as_str()
                        ));
                    }
                    let stack_arg_base = match abi {
                        CallingAbi::Win64 => STACK_BASE + 40,
                        CallingAbi::SysVAmd64 => STACK_BASE + 8,
                        _ => STACK_BASE,
                    };
                    let slot_addr = stack_arg_base + (stack_slot as u64) * 8;
                    let slot_bv = dag.bv_const(slot_addr);
                    init_mem.store(&mut dag, slot_bv, sym_var, 8);
                    readable_ranges.push((slot_addr, slot_addr + 8));
                }
                reg_cursor += 1;
                expanded_params.push((p_name.clone(), String::from(p_ty)));
            }
        }
    }

    init_mem.writable_ranges = Arc::new(writable_ranges);
    init_mem.readable_ranges = Arc::new(readable_ranges);
    let st = SymState {
        regs,
        mem: init_mem,
        flags: SymFlags {
            lhs: dag.zero,
            rhs: dag.zero,
            w64: true,
            op: FlagOp::Sub,
        },
        abi,
        backedges: BTreeMap::new(),
    };
    let mut callee_summaries: BTreeMap<u64, CalleeContractSummary> = BTreeMap::new();
    let mut addr_to_sym_name: BTreeMap<u64, String> = BTreeMap::new();
    if let Some(bin) = binary_bytes {
        if let Ok(info) = inspect_binary_for_arch(bin, Some(arch)) {
            for sym in &info.symbols {
                if !sym.is_executable || sym.addr == 0 {
                    continue;
                }
                addr_to_sym_name
                    .entry(sym.addr)
                    .or_insert_with(|| sym.normalized_name.clone());
                if sym.addr == self_addr || callee_contracts.is_empty() {
                    continue;
                }
                for (cname, summary) in callee_contracts {
                    if cname == &contract.function {
                        continue;
                    }
                    if symbol_matches(sym, cname) {
                        let all_scalar = summary
                            .contract
                            .params
                            .values()
                            .all(|t| parse_composite_type(t).is_none())
                            && parse_composite_type(&summary.return_type).is_none();
                        if all_scalar {
                            callee_summaries.insert(sym.addr, summary.clone());
                        }
                        break;
                    }
                }
            }
        }
    }

    let mut exec_env = SymExecEnv {
        binary_bytes,
        arch,
        decoded_cache: BTreeMap::new(),
        callee_summaries,
        addr_to_sym_name,
        modular_calls: Vec::new(),
        call_counter: 0,
        active_addrs: if self_addr != 0 {
            vec![self_addr]
        } else {
            Vec::new()
        },
        trap_sites: Vec::new(),
        abi_ud2_sites: Vec::new(),
        rust_mangled_ud2_is_abi_assume: false,
        refuse_unanchored_arg_ptr: false,
        max_loop_unroll: MAX_LOOP_UNROLL,
    };
    let root_frame = FrameCtx::new(ops, op_offsets, self_addr);
    let init_pc = dag.b_true;
    let exit = sym_exec(
        &mut dag,
        &mut exec_env,
        &root_frame,
        0,
        st,
        init_pc,
        ret_reg_for_abi(abi),
        MAX_SYM_BUDGET,
        0,
    )?;
    let modular_calls = exec_env.modular_calls;
    let trap_sites = exec_env.trap_sites;

    let total_fail = exit.total_fail(&mut dag);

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
                        "(define-fun __m_{p_name} () (_ BitVec {CONTRACT_SMT_WIDTH}) {})\n",
                        widen_smt64_to_contract(p_name, ty)
                    ));
                }
            }
            // Declare fresh symbolic return & caller-saved clobber variables introduced by modular call summaries
            let mut extra_declared: std::collections::BTreeSet<&str> =
                ordered_params.iter().map(String::as_str).collect();
            for node in &dag.bvs {
                if let BvNode::Var(vname) = node {
                    if extra_declared.insert(vname.as_str()) {
                        script.push_str(&format!("(declare-const {vname} (_ BitVec 64))\n"));
                    }
                }
            }
            script.push_str(&emit_dag_smt_defs(&dag));
            let mut mod_pre_fails: Vec<String> = Vec::new();
            let mut mod_smt_ok = true;
            for (mc_idx, mc) in modular_calls.iter().enumerate() {
                let pref = format!("__mc{mc_idx}_");
                let mut mc_types = mc.contract.params.clone();
                mc_types.insert(String::from("result"), mc.return_type.clone());
                if is_bool_ty(&mc.return_type) {
                    script.push_str(&format!(
                        "(assert (or (= {} #x0000000000000000) (= {} #x0000000000000001)))\n",
                        mc.ret_var_name, mc.ret_var_name
                    ));
                    script.push_str(&format!(
                        "(define-fun {pref}result () Bool (not (= (bvand {} #x00000000000000ff) #x0000000000000000)))\n",
                        mc.ret_var_name
                    ));
                } else {
                    if let Some((lo, hi)) = type_bounds(&mc.return_type) {
                        if is_signed_ty(&mc.return_type)
                            && (lo > i64::MIN as i128 || hi < i64::MAX as i128)
                        {
                            script.push_str(&format!(
                                "(assert (and (bvsge {} {}) (bvsle {} {})))\n",
                                mc.ret_var_name,
                                bv_lit(lo as i64 as u64),
                                mc.ret_var_name,
                                bv_lit(hi as i64 as u64)
                            ));
                        } else if !is_signed_ty(&mc.return_type) && hi < u64::MAX as i128 {
                            script.push_str(&format!(
                                "(assert (bvule {} {}))\n",
                                mc.ret_var_name,
                                bv_lit(hi as u64)
                            ));
                        }
                    }
                    script.push_str(&format!(
                        "(define-fun {pref}result () (_ BitVec {CONTRACT_SMT_WIDTH}) {})\n",
                        widen_smt64_to_contract(&mc.ret_var_name, &mc.return_type)
                    ));
                }
                for (pname, &arg_sym) in &mc.args {
                    let pty = mc
                        .contract
                        .params
                        .get(pname)
                        .map(String::as_str)
                        .unwrap_or("u64");
                    if is_bool_ty(pty) {
                        script.push_str(&format!(
                            "(define-fun {pref}{pname} () Bool (not (= (bvand __bv{} #x00000000000000ff) #x0000000000000000)))\n",
                            arg_sym.0
                        ));
                    } else {
                        script.push_str(&format!(
                            "(define-fun {pref}{pname} () (_ BitVec {CONTRACT_SMT_WIDTH}) {})\n",
                            widen_smt64_to_contract(&format!("__bv{}", arg_sym.0), pty)
                        ));
                    }
                }
                match (
                    parse_predicate(&mc.contract.requires_expr)
                        .and_then(|a| contract_expr_to_qfbv_with_prefix(&a, &mc_types, &pref)),
                    parse_predicate(&mc.contract.ensures_expr)
                        .and_then(|a| contract_expr_to_qfbv_with_prefix(&a, &mc_types, &pref)),
                ) {
                    (Ok(mc_req), Ok(mc_ens)) => {
                        script.push_str(&format!("(assert (=> __b{} {mc_ens}))\n", mc.path_cond.0));
                        mod_pre_fails.push(format!("(and __b{} (not {mc_req}))", mc.path_cond.0));
                    }
                    _ => {
                        mod_smt_ok = false;
                        break;
                    }
                }
            }
            if !mod_smt_ok {
                script.clear();
            } else {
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
                        "(define-fun __m_result () (_ BitVec {CONTRACT_SMT_WIDTH}) {})\n",
                        widen_smt64_to_contract("result", return_type)
                    ));
                }
                script.push_str(&format!("(assert {req_bv})\n"));
                let mut fail_disj = vec![format!("__b{}", total_fail.0), format!("(not {ens_bv})")];
                fail_disj.extend(mod_pre_fails);
                script.push_str(&format!("(assert (or {}))\n", fail_disj.join(" ")));
                script.push_str("(check-sat)\n(get-model)\n");
            }
        }
    }

    Ok(LiftedBinaryProblem {
        dag,
        ret_bv: exit.ret_val,
        unwind_fail: total_fail,
        trap_sites,
        ordered_params,
        expanded_params,
        post_bvs,
        modular_calls,
        smt_script: script,
    })
}

pub(super) fn bitblast_sym_dag_bv(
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
        BvNode::MulHi {
            lhs,
            rhs,
            signed,
            w64,
        } => {
            let l = bitblast_sym_dag_bv(dag, *lhs, solver, bv_memo, bool_memo);
            let r = bitblast_sym_dag_bv(dag, *rhs, solver, bv_memo, bool_memo);
            if *w64 {
                let (le, re) = if *signed {
                    (solver.bv_sign_extend(&l, 64), solver.bv_sign_extend(&r, 64))
                } else {
                    (solver.bv_zero_extend(&l, 64), solver.bv_zero_extend(&r, 64))
                };
                let prod = solver.bv_mul(&le, &re);
                solver.bv_extract(&prod, 127, 64)
            } else {
                let l32 = solver.bv_extract(&l, 31, 0);
                let r32 = solver.bv_extract(&r, 31, 0);
                let (le, re) = if *signed {
                    (
                        solver.bv_sign_extend(&l32, 32),
                        solver.bv_sign_extend(&r32, 32),
                    )
                } else {
                    (
                        solver.bv_zero_extend(&l32, 32),
                        solver.bv_zero_extend(&r32, 32),
                    )
                };
                let prod = solver.bv_mul(&le, &re);
                let hi32 = solver.bv_extract(&prod, 63, 32);
                solver.bv_zero_extend(&hi32, 32)
            }
        }
        BvNode::MulHiSu { lhs, rhs } => {
            let l = bitblast_sym_dag_bv(dag, *lhs, solver, bv_memo, bool_memo);
            let r = bitblast_sym_dag_bv(dag, *rhs, solver, bv_memo, bool_memo);
            let le = solver.bv_sign_extend(&l, 64);
            let re = solver.bv_zero_extend(&r, 64);
            let prod = solver.bv_mul(&le, &re);
            solver.bv_extract(&prod, 127, 64)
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

pub(super) fn bitblast_sym_dag_bool(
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
        trap_addr: Option<u64>,
        trap_detail: Option<String>,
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
    let mut pre_vars: BTreeMap<String, ContractBvTerm> = BTreeMap::new();

    let mut all_types = expand_composite_params(&contract.params);
    expand_named_type("result", return_type, &mut all_types);

    for (p_name, ty) in &problem.expanded_params {
        let bv = solver.bv_var(p_name, 64);
        if is_bool_ty(ty) {
            let low8 = solver.bv_extract(&bv, 7, 0);
            let z8 = solver.bv_const(0, 8);
            let is_z = solver.bv_eq(&low8, &z8);
            let b_lit = solver.not(is_z);
            pre_vars.insert(p_name.clone(), ContractBvTerm::Bool(b_lit));
            pre_vars.insert(format!("old::{p_name}"), ContractBvTerm::Bool(b_lit));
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
            let math_term = widen_bv64_to_dyn_contract(&solver, &bv, ty);
            pre_vars.insert(p_name.clone(), math_term.clone());
            pre_vars.insert(format!("old::{p_name}"), math_term);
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
    let trap_lits: Vec<(i32, u64, &'static str, &str)> = problem
        .trap_sites
        .iter()
        .map(|s| {
            let lit = bitblast_sym_dag_bool(
                &problem.dag,
                s.cond,
                &mut solver,
                &mut bv_memo,
                &mut bool_memo,
            );
            (lit, s.addr, s.bug_class, s.detail.as_str())
        })
        .collect();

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
            post_vars.insert(k.clone(), ContractBvTerm::Bool(solver.not(is_z)));
        } else {
            let math_term = widen_bv64_to_dyn_contract(&solver, &bv, k_ty);
            post_vars.insert(k.clone(), math_term);
        }
    }

    if is_bool_ty(return_type) {
        let low8 = solver.bv_extract(&ret_bv, 7, 0);
        let z8 = solver.bv_const(0, 8);
        let is_z = solver.bv_eq(&low8, &z8);
        post_vars.insert(
            String::from("result"),
            ContractBvTerm::Bool(solver.not(is_z)),
        );
    } else {
        let math_ret = widen_bv64_to_dyn_contract(&solver, &ret_bv, return_type);
        post_vars.insert(String::from("result"), math_ret);
    }

    let (req_ast, ens_ast) = match (
        parse_predicate(&contract.requires_expr),
        parse_predicate(&contract.ensures_expr),
    ) {
        (Ok(r), Ok(e)) => (r, e),
        (Err(_), _) | (_, Err(_)) => return BuiltinSolveResult::Unknown,
    };
    let req_lit = match lower_contract_expr_dyn(&mut solver, &req_ast, &pre_vars) {
        Ok(ContractBvTerm::Bool(l)) => l,
        _ => return BuiltinSolveResult::Unknown,
    };
    let ens_lit = match lower_contract_expr_dyn(&mut solver, &ens_ast, &post_vars) {
        Ok(ContractBvTerm::Bool(l)) => l,
        _ => return BuiltinSolveResult::Unknown,
    };

    // Modular inter-procedural call-site precondition checks & postcondition assumptions
    let mut all_fail = unwind_lit;
    for mc in &problem.modular_calls {
        let pc_lit = bitblast_sym_dag_bool(
            &problem.dag,
            mc.path_cond,
            &mut solver,
            &mut bv_memo,
            &mut bool_memo,
        );
        let mc_ret_bv = bitblast_sym_dag_bv(
            &problem.dag,
            mc.ret_sym,
            &mut solver,
            &mut bv_memo,
            &mut bool_memo,
        );
        let mut mc_vars: BTreeMap<String, ContractBvTerm> = BTreeMap::new();
        for (pname, &arg_sym) in &mc.args {
            let arg_bv = bitblast_sym_dag_bv(
                &problem.dag,
                arg_sym,
                &mut solver,
                &mut bv_memo,
                &mut bool_memo,
            );
            let pty = mc
                .contract
                .params
                .get(pname)
                .map(String::as_str)
                .unwrap_or("u64");
            if is_bool_ty(pty) {
                let low8 = solver.bv_extract(&arg_bv, 7, 0);
                let z8 = solver.bv_const(0, 8);
                let is_z = solver.bv_eq(&low8, &z8);
                let b_lit = solver.not(is_z);
                mc_vars.insert(pname.clone(), ContractBvTerm::Bool(b_lit));
                mc_vars.insert(format!("old::{pname}"), ContractBvTerm::Bool(b_lit));
            } else {
                let term = widen_bv64_to_dyn_contract(&solver, &arg_bv, pty);
                mc_vars.insert(pname.clone(), term.clone());
                mc_vars.insert(format!("old::{pname}"), term);
            }
        }
        if is_bool_ty(&mc.return_type) {
            let one64 = solver.bv_const(1, 64);
            let le1 = solver.bv_ule(&mc_ret_bv, &one64);
            solver.assert_true(le1);
            let low8 = solver.bv_extract(&mc_ret_bv, 7, 0);
            let z8 = solver.bv_const(0, 8);
            let is_z = solver.bv_eq(&low8, &z8);
            mc_vars.insert(
                String::from("result"),
                ContractBvTerm::Bool(solver.not(is_z)),
            );
        } else {
            if let Some((lo, hi)) = type_bounds(&mc.return_type) {
                if is_signed_ty(&mc.return_type) && (lo > i64::MIN as i128 || hi < i64::MAX as i128)
                {
                    let lo_bv = solver.bv_const(u128::from(lo as i64 as u64), 64);
                    let hi_bv = solver.bv_const(u128::from(hi as i64 as u64), 64);
                    let ge = solver.bv_sle(&lo_bv, &mc_ret_bv);
                    let le = solver.bv_sle(&mc_ret_bv, &hi_bv);
                    solver.assert_true(ge);
                    solver.assert_true(le);
                } else if !is_signed_ty(&mc.return_type) && hi < u64::MAX as i128 {
                    let hi_bv = solver.bv_const(u128::from(hi as u64), 64);
                    let le = solver.bv_ule(&mc_ret_bv, &hi_bv);
                    solver.assert_true(le);
                }
            }
            let r_term = widen_bv64_to_dyn_contract(&solver, &mc_ret_bv, &mc.return_type);
            mc_vars.insert(String::from("result"), r_term);
        }
        let (mc_req_ast, mc_ens_ast) = match (
            parse_predicate(&mc.contract.requires_expr),
            parse_predicate(&mc.contract.ensures_expr),
        ) {
            (Ok(r), Ok(e)) => (r, e),
            _ => return BuiltinSolveResult::Unknown,
        };
        let mc_req_lit = match lower_contract_expr_dyn(&mut solver, &mc_req_ast, &mc_vars) {
            Ok(ContractBvTerm::Bool(l)) => l,
            _ => return BuiltinSolveResult::Unknown,
        };
        let mc_ens_lit = match lower_contract_expr_dyn(&mut solver, &mc_ens_ast, &mc_vars) {
            Ok(ContractBvTerm::Bool(l)) => l,
            _ => return BuiltinSolveResult::Unknown,
        };
        let not_pc = solver.not(pc_lit);
        let imp = solver.or(not_pc, mc_ens_lit);
        solver.assert_true(imp);
        let not_mc_req = solver.not(mc_req_lit);
        let mc_fail = solver.and(pc_lit, not_mc_req);
        all_fail = solver.or(all_fail, mc_fail);
    }

    // Assert: requires && (all_fail || !ensures)
    let not_ens = solver.not(ens_lit);
    let violated = solver.or(all_fail, not_ens);
    solver.assert_true(req_lit);
    solver.assert_true(violated);

    let outcome = solver.solve(
        DEFAULT_MAX_CONFLICTS,
        limits.timeout_ms.min(25_000),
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
            let triggered = trap_lits.iter().find(|&&(lit, _, _, _)| {
                if lit == LIT_FALSE {
                    return false;
                }
                let var = lit.unsigned_abs().saturating_sub(1) as usize;
                let val = model.get(var).copied().unwrap_or(false);
                if lit > 0 {
                    val
                } else {
                    !val
                }
            });
            let trap_addr = triggered.map(|&(_, addr, _, _)| addr);
            let trap_detail = triggered.map(|&(_, _, cls, det)| format!("[{cls}] {det}"));
            BuiltinSolveResult::Counterexample {
                inputs,
                elapsed_ms,
                trap_addr,
                trap_detail,
            }
        }
        SatOutcome::Unknown(_) => BuiltinSolveResult::Unknown,
    }
}
