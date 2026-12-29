// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Zero-Manual-Proof `V4` Lean 4 `bv_decide` theorem driver synthesizer for `x86_64`, `aarch64`,
//! and `riscv64` binaries.

use std::collections::BTreeMap;

use cellproof_core::binary::{extract_binary_function, BinaryArch, CallingAbi};
use cellproof_core::vacuity_ast::{
    is_mutable_param_type, parse_composite_type, parse_predicate, BinaryOp, CompositeType, Expr,
    UnaryOp,
};

use crate::adapters::VerifyRequestContext;

use super::lifters::{
    extract_elf64_x86_symbol, lift_aarch64_bytes_to_lean, lift_riscv64_bytes_to_lean_at,
    lift_x86_64_bytes_to_lean,
};

fn is_signed_lean_ty(ty: &str) -> bool {
    matches!(
        ty.trim().to_ascii_lowercase().as_str(),
        "i8" | "i16" | "i32" | "i64" | "isize" | "int"
    )
}

fn is_bool_lean_ty(ty: &str) -> bool {
    matches!(ty.trim().to_ascii_lowercase().as_str(), "bool" | "boolean")
}

fn expr_to_lean_bv64_mapped(
    expr: &Expr,
    param_types: &BTreeMap<String, String>,
    var_map: &BTreeMap<String, String>,
    signed_default: bool,
) -> Result<String, String> {
    match expr {
        Expr::Int(v) => {
            if *v < 0 {
                Ok(format!("(-({} : BitVec 64))", v.unsigned_abs()))
            } else {
                Ok(format!("({v} : BitVec 64)"))
            }
        }
        Expr::Bool(b) => Ok(String::from(if *b { "true" } else { "false" })),
        Expr::Str(_) => Err(String::from("string literals unsupported in V4 bv_decide")),
        Expr::Var(name) => {
            let ident = if let Some(mapped) = var_map.get(name) {
                mapped.clone()
            } else if param_types.contains_key(name) {
                name.clone()
            } else {
                return Err(format!("unknown variable '{name}' in V4 contract"));
            };
            if param_types.get(name).is_some_and(|t| is_bool_lean_ty(t)) {
                Ok(format!("(({ident}) != 0#64)"))
            } else {
                Ok(ident)
            }
        }
        Expr::Unary(UnaryOp::Not, inner) => Ok(format!(
            "(!({}))",
            expr_to_lean_bv64_mapped(inner, param_types, var_map, signed_default)?
        )),
        Expr::Unary(UnaryOp::Neg, inner) => Ok(format!(
            "(-({}))",
            expr_to_lean_bv64_mapped(inner, param_types, var_map, signed_default)?
        )),
        Expr::Unary(UnaryOp::BitNot, inner) => Ok(format!(
            "(~~~({}))",
            expr_to_lean_bv64_mapped(inner, param_types, var_map, signed_default)?
        )),
        Expr::Binary(op, l, r) => {
            let ls = expr_to_lean_bv64_mapped(l, param_types, var_map, signed_default)?;
            let rs = expr_to_lean_bv64_mapped(r, param_types, var_map, signed_default)?;
            let signed = match (l.as_ref(), r.as_ref()) {
                (Expr::Var(n), _) => param_types.get(n).is_some_and(|t| is_signed_lean_ty(t)),
                (_, Expr::Var(n)) => param_types.get(n).is_some_and(|t| is_signed_lean_ty(t)),
                _ => signed_default,
            };
            let s = match op {
                BinaryOp::Implies => format!("((!({ls})) || ({rs}))"),
                BinaryOp::Or => format!("(({ls}) || ({rs}))"),
                BinaryOp::And => format!("(({ls}) && ({rs}))"),
                BinaryOp::Eq => format!("(({ls}) == ({rs}))"),
                BinaryOp::Ne => format!("(({ls}) != ({rs}))"),
                BinaryOp::Lt => format!(
                    "(BitVec.{} ({ls}) ({rs}))",
                    if signed { "slt" } else { "ult" }
                ),
                BinaryOp::Le => format!(
                    "(BitVec.{} ({ls}) ({rs}))",
                    if signed { "sle" } else { "ule" }
                ),
                BinaryOp::Gt => format!(
                    "(BitVec.{} ({rs}) ({ls}))",
                    if signed { "slt" } else { "ult" }
                ),
                BinaryOp::Ge => format!(
                    "(BitVec.{} ({rs}) ({ls}))",
                    if signed { "sle" } else { "ule" }
                ),
                BinaryOp::Add => format!("(({ls}) + ({rs}))"),
                BinaryOp::Sub => format!("(({ls}) - ({rs}))"),
                BinaryOp::Mul => format!("(({ls}) * ({rs}))"),
                BinaryOp::Div => {
                    if signed {
                        format!("(BitVec.sdiv ({ls}) ({rs}))")
                    } else {
                        format!("(({ls}) / ({rs}))")
                    }
                }
                BinaryOp::Mod => {
                    if signed {
                        format!("(BitVec.srem ({ls}) ({rs}))")
                    } else {
                        format!("(({ls}) % ({rs}))")
                    }
                }
                BinaryOp::BitAnd => format!("(({ls}) &&& ({rs}))"),
                BinaryOp::BitOr => format!("(({ls}) ||| ({rs}))"),
                BinaryOp::BitXor => format!("(({ls}) ^^^ ({rs}))"),
                BinaryOp::Shl => format!("(({ls}) <<< ({rs}))"),
                BinaryOp::Shr => {
                    if signed {
                        format!("(BitVec.sshiftRight ({ls}) ({rs}).toNat)")
                    } else {
                        format!("(({ls}) >>> ({rs}))")
                    }
                }
            };
            Ok(s)
        }
        Expr::Call(name, args) => match name.as_str() {
            "min" if args.len() == 2 => {
                let a = expr_to_lean_bv64_mapped(&args[0], param_types, var_map, signed_default)?;
                let b = expr_to_lean_bv64_mapped(&args[1], param_types, var_map, signed_default)?;
                let cmp = if signed_default { "sle" } else { "ule" };
                Ok(format!(
                    "(if BitVec.{cmp} ({a}) ({b}) then ({a}) else ({b}))"
                ))
            }
            "max" if args.len() == 2 => {
                let a = expr_to_lean_bv64_mapped(&args[0], param_types, var_map, signed_default)?;
                let b = expr_to_lean_bv64_mapped(&args[1], param_types, var_map, signed_default)?;
                let cmp = if signed_default { "sle" } else { "ule" };
                Ok(format!(
                    "(if BitVec.{cmp} ({b}) ({a}) then ({a}) else ({b}))"
                ))
            }
            "abs" if args.len() == 1 => {
                let a = expr_to_lean_bv64_mapped(&args[0], param_types, var_map, signed_default)?;
                Ok(format!(
                    "(if BitVec.slt ({a}) 0#64 then (-({a})) else ({a}))"
                ))
            }
            _ => Err(format!("builtin '{name}' unsupported in V4 auto synthesis")),
        },
    }
}

/// Translate a `.spec.toml` contract `Expr` into a Lean 4 `BitVec 64` / `Bool` expression
/// compatible with `Std.Tactic.BVDecide` (`bv_decide`) for Zero-Manual-Proof `V4` theorems.
pub fn expr_to_lean_bv64(
    expr: &Expr,
    param_types: &BTreeMap<String, String>,
    result_ident: &str,
    signed_default: bool,
) -> Result<String, String> {
    let mut var_map = BTreeMap::new();
    var_map.insert(String::from("result"), String::from(result_ident));
    expr_to_lean_bv64_mapped(expr, param_types, &var_map, signed_default)
}

/// Automatically synthesize a complete, kernel-checkable Lean 4 `V4` driver (`bv_decide`)
/// directly from a compiled binary (`ELF64` / `PE32+` / `Mach-O 64` across `x86_64`, `aarch64`,
/// or `riscv64`) and a `.spec.toml` `ContractSpec` — zero manual `.lean` files required!
///
/// Supports full ABI register arities (`0..=6` SysV, `0..=4` Win64, `0..=8` AAPCS64/LP64),
/// `bool` parameters/returns, and 2-register immutable struct/tuple parameters & returns.
/// Fails closed on `&mut`, arrays, and `Option`/`Result` (`#[repr(Rust)]` ABI unspecified).
///
/// Returns `(driver_lean_source, theorem_name, arch_label, instruction_count)`.
pub fn synthesize_auto_v4_lean_driver(
    binary_bytes: &[u8],
    ctx: &VerifyRequestContext,
) -> Result<(String, String, String, usize), String> {
    let (raw_name, arch, abi, fn_vaddr, code_bytes): (String, BinaryArch, CallingAbi, u64, &[u8]) =
        match extract_binary_function(binary_bytes, &ctx.function_name) {
            Ok(f) => (f.raw_name, f.arch, f.abi, f.addr, f.bytes),
            Err(orig_err) => match extract_elf64_x86_symbol(binary_bytes, &ctx.function_name) {
                Ok(s) => (
                    s.raw_name,
                    BinaryArch::X86_64,
                    CallingAbi::SysVAmd64,
                    s.vaddr,
                    s.bytes,
                ),
                Err(_) => return Err(format!("V4 auto extract failed: {orig_err}")),
            },
        };
    let (lean_pkg, state_ty, instr_ty, arch_label, lifted) = match arch {
        BinaryArch::X86_64 => (
            "CellProofX86",
            "CellProofX86.MachineState",
            "CellProofX86.Instr",
            "x86-64",
            lift_x86_64_bytes_to_lean(code_bytes),
        ),
        BinaryArch::Aarch64 => (
            "CellProofArm64",
            "CellProofArm64.ArmState",
            "CellProofArm64.Instr",
            "aarch64",
            lift_aarch64_bytes_to_lean(code_bytes),
        ),
        BinaryArch::Riscv64 => (
            "CellProofRiscv64",
            "CellProofRiscv64.RvState",
            "CellProofRiscv64.Instr",
            "riscv64",
            lift_riscv64_bytes_to_lean_at(code_bytes, fn_vaddr),
        ),
        other => {
            return Err(format!(
                "V4 auto requires x86_64, aarch64, or riscv64 binary (got {})",
                other.as_str()
            ));
        }
    };
    if lifted.is_empty() {
        return Err(String::from("V4 auto lifted instruction list is empty"));
    }
    if let Some(bad) = lifted.iter().find(|ins| ins.contains(".unsupported")) {
        return Err(format!(
            "V4 auto fail-closed: unmodeled machine instruction ({bad}) in {raw_name}"
        ));
    }

    let ordered_params: Vec<String> = if !ctx.param_order.is_empty() {
        ctx.param_order.clone()
    } else {
        ctx.contract.params.keys().cloned().collect()
    };

    // Flatten scalar and 1-2 field immutable struct/tuple parameters into ABI register binders.
    let mut reg_binders: Vec<String> = Vec::new();
    let mut bool_binders: Vec<String> = Vec::new();
    let mut all_types: BTreeMap<String, String> = BTreeMap::new();
    let mut var_map: BTreeMap<String, String> = BTreeMap::new();

    for pname in &ordered_params {
        let Some(ty_str) = ctx.contract.params.get(pname) else {
            return Err(format!("V4 auto missing type for parameter '{pname}'"));
        };
        if is_mutable_param_type(ty_str) {
            return Err(format!(
                "V4 auto does not support mutable reference/pointer parameter '{pname}: {ty_str}'; use offline B2 or split V4 spec"
            ));
        }
        match parse_composite_type(ty_str) {
            None => {
                reg_binders.push(pname.clone());
                if is_bool_lean_ty(ty_str) {
                    bool_binders.push(pname.clone());
                }
                var_map.insert(pname.clone(), pname.clone());
                all_types.insert(pname.clone(), ty_str.clone());
            }
            Some(CompositeType::Struct { fields, mutable }) => {
                if mutable {
                    return Err(format!(
                        "V4 auto does not support mutable struct parameter '{pname}: {ty_str}'"
                    ));
                }
                if fields.is_empty() || fields.len() > 2 {
                    return Err(format!(
                        "V4 auto supports 1-2 register struct parameters, got {} field(s) for '{pname}'",
                        fields.len()
                    ));
                }
                for (fname, fty) in fields {
                    if is_mutable_param_type(&fty) || parse_composite_type(&fty).is_some() {
                        return Err(format!(
                            "V4 auto requires scalar fields in struct parameter '{pname}.{fname}: {fty}'"
                        ));
                    }
                    let binder = format!("{pname}__{fname}");
                    let key = format!("{pname}.{fname}");
                    reg_binders.push(binder.clone());
                    if is_bool_lean_ty(&fty) {
                        bool_binders.push(binder.clone());
                    }
                    var_map.insert(key.clone(), binder);
                    all_types.insert(key, fty);
                }
            }
            Some(CompositeType::Tuple(elems)) => {
                if elems.len() > 2 {
                    return Err(format!(
                        "V4 auto supports up to 2-register tuple parameters, got {} elements for '{pname}'",
                        elems.len()
                    ));
                }
                for (idx, ety) in elems.into_iter().enumerate() {
                    if is_mutable_param_type(&ety) || parse_composite_type(&ety).is_some() {
                        return Err(format!(
                            "V4 auto requires scalar elements in tuple parameter '{pname}.{idx}: {ety}'"
                        ));
                    }
                    let binder = format!("{pname}__{idx}");
                    let key = format!("{pname}.{idx}");
                    reg_binders.push(binder.clone());
                    if is_bool_lean_ty(&ety) {
                        bool_binders.push(binder.clone());
                    }
                    var_map.insert(key.clone(), binder);
                    all_types.insert(key, ety);
                }
            }
            Some(CompositeType::Option(_)) | Some(CompositeType::Result { .. }) => {
                return Err(format!(
                    "V4 auto refuses Option/Result parameter '{pname}: {ty_str}' (unspecified #[repr(Rust)] ABI layout); use a #[repr(C)] 2-field struct {{ ... }}"
                ));
            }
            Some(CompositeType::FixedArray { .. }) | Some(CompositeType::MutScalar(_)) => {
                return Err(format!(
                    "V4 auto does not support memory/array/&mut parameter '{pname}: {ty_str}'"
                ));
            }
        }
    }

    // Bind scalar or 2-register struct/tuple return values.
    let is_pair_return: bool;
    let signed_ret: bool;
    match parse_composite_type(&ctx.return_type) {
        None => {
            is_pair_return = false;
            signed_ret = is_signed_lean_ty(&ctx.return_type);
            var_map.insert(String::from("result"), String::from("__out.2"));
            all_types.insert(String::from("result"), ctx.return_type.clone());
        }
        Some(CompositeType::Struct {
            fields,
            mutable: false,
        }) if fields.len() == 1 => {
            let (f0, t0) = &fields[0];
            if is_mutable_param_type(t0) || parse_composite_type(t0).is_some() {
                return Err(format!(
                    "V4 auto requires scalar fields in return struct '{f0}: {t0}'"
                ));
            }
            is_pair_return = false;
            signed_ret = is_signed_lean_ty(t0);
            var_map.insert(format!("result.{f0}"), String::from("__out.2"));
            all_types.insert(format!("result.{f0}"), t0.clone());
        }
        Some(CompositeType::Struct {
            fields,
            mutable: false,
        }) if fields.len() == 2 => {
            for (fname, fty) in &fields {
                if is_mutable_param_type(fty) || parse_composite_type(fty).is_some() {
                    return Err(format!(
                        "V4 auto requires scalar fields in return struct '{fname}: {fty}'"
                    ));
                }
            }
            is_pair_return = true;
            signed_ret = is_signed_lean_ty(&fields[0].1) && is_signed_lean_ty(&fields[1].1);
            var_map.insert(format!("result.{}", fields[0].0), String::from("__out.2.1"));
            var_map.insert(format!("result.{}", fields[1].0), String::from("__out.2.2"));
            all_types.insert(format!("result.{}", fields[0].0), fields[0].1.clone());
            all_types.insert(format!("result.{}", fields[1].0), fields[1].1.clone());
        }
        Some(CompositeType::Tuple(elems)) if elems.len() == 2 => {
            for (idx, ety) in elems.iter().enumerate() {
                if is_mutable_param_type(ety) || parse_composite_type(ety).is_some() {
                    return Err(format!(
                        "V4 auto requires scalar elements in return tuple 'result.{idx}: {ety}'"
                    ));
                }
            }
            is_pair_return = true;
            signed_ret = is_signed_lean_ty(&elems[0]) && is_signed_lean_ty(&elems[1]);
            var_map.insert(String::from("result.0"), String::from("__out.2.1"));
            var_map.insert(String::from("result.1"), String::from("__out.2.2"));
            all_types.insert(String::from("result.0"), elems[0].clone());
            all_types.insert(String::from("result.1"), elems[1].clone());
        }
        Some(CompositeType::Option(_)) | Some(CompositeType::Result { .. }) => {
            return Err(format!(
                "V4 auto refuses Option/Result return type '{}' (unspecified #[repr(Rust)] ABI layout); use a #[repr(C)] 2-field struct {{ ... }}",
                ctx.return_type
            ));
        }
        _ => {
            return Err(format!(
                "V4 auto unsupported return type '{}' (supports scalar or 2-register struct/tuple)",
                ctx.return_type
            ));
        }
    }

    let arity = reg_binders.len();
    let fuel = lifted.len().saturating_mul(4).saturating_add(8);
    let args_spaced = reg_binders.join(" ");
    let args_suffix = if args_spaced.is_empty() {
        String::new()
    } else {
        format!(" {args_spaced}")
    };

    let run_call = match (abi, is_pair_return, arity) {
        (CallingAbi::SysVAmd64, false, 0..=6) => {
            format!("CellProofX86.runSysV{arity} extractedProg {fuel} s0{args_suffix}")
        }
        (CallingAbi::SysVAmd64, true, 0..=6) => {
            format!("CellProofX86.runSysVPair{arity} extractedProg {fuel} s0{args_suffix}")
        }
        (CallingAbi::Win64, false, 0..=4) => {
            format!("CellProofX86.runWin64_{arity} extractedProg {fuel} s0{args_suffix}")
        }
        (CallingAbi::Win64, true, 0..=4) => {
            format!("CellProofX86.runWin64Pair{arity} extractedProg {fuel} s0{args_suffix}")
        }
        (CallingAbi::Aapcs64, false, 0..=8) => {
            format!("CellProofArm64.runAapcs{arity} extractedProg {fuel} s0{args_suffix}")
        }
        (CallingAbi::Aapcs64, true, 0..=8) => {
            format!("CellProofArm64.runAapcsPair{arity} extractedProg {fuel} s0{args_suffix}")
        }
        (CallingAbi::Riscv64Lp64, false, 0..=8) => {
            format!("CellProofRiscv64.runLp64_{arity} extractedProg {fuel} s0{args_suffix}")
        }
        (CallingAbi::Riscv64Lp64, true, 0..=8) => {
            format!("CellProofRiscv64.runLp64Pair{arity} extractedProg {fuel} s0{args_suffix}")
        }
        (abi, _, n) => {
            return Err(format!(
                "V4 auto ABI runner for {} with {n} register param(s) exceeds modeled register arity",
                abi.as_str()
            ));
        }
    };

    let req_ast = parse_predicate(&ctx.contract.requires_expr)?;
    let ens_ast = parse_predicate(&ctx.contract.ensures_expr)?;
    let mut req_lean = expr_to_lean_bv64_mapped(&req_ast, &all_types, &var_map, signed_ret)?;
    for bb in &bool_binders {
        req_lean = format!("(({req_lean}) && (({bb} == 0#64) || ({bb} == 1#64)))");
    }
    let ens_lean = expr_to_lean_bv64_mapped(&ens_ast, &all_types, &var_map, signed_ret)?;

    let sanitized_fn: String = ctx
        .function_name
        .chars()
        .map(|c| {
            if c.is_ascii_alphanumeric() || c == '_' {
                c
            } else {
                '_'
            }
        })
        .collect();
    let theorem_name = ctx
        .theorem_name
        .clone()
        .unwrap_or_else(|| format!("{sanitized_fn}_v4_auto"));

    let param_binders = if reg_binders.is_empty() {
        String::new()
    } else {
        format!(" ({args_spaced} : BitVec 64)")
    };

    let prog_def = format!(
        "@[simp] def extractedProg : List {instr_ty} := [\n  {}\n]\n",
        lifted.join(",\n  ")
    );
    let driver_src = format!(
        "import Std.Tactic.BVDecide\nimport {lean_pkg}\n\n{prog_def}\ntheorem {theorem_name} (s0 : {state_ty}){param_binders} :\n    ({req_lean}) = true →\n    (let __out := {run_call}; __out.1 = true ∧ ({ens_lean}) = true) := by\n  simp\n  bv_decide\n\n#print axioms {theorem_name}\n"
    );

    Ok((
        driver_src,
        theorem_name,
        String::from(arch_label),
        lifted.len(),
    ))
}
