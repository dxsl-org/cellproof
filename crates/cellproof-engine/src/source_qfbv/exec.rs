// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Path-sensitive symbolic execution over `BvSolver` for `source_qfbv`.

use std::collections::BTreeSet;

use super::*;

const MEASURE_WIDTH: usize = MATH_WIDTH + 2;

fn expr_may_return(expr: &SExpr) -> bool {
    match expr {
        SExpr::Try(_) | SExpr::EarlyReturn(_) => true,
        SExpr::Unary(_, e) | SExpr::Cast(e, _) | SExpr::ArrayRepeat(e, _) => expr_may_return(e),
        SExpr::Binary(_, l, r) | SExpr::Orelse(l, r) => expr_may_return(l) || expr_may_return(r),
        SExpr::Ternary {
            cond,
            then_e,
            else_e,
        } => expr_may_return(cond) || expr_may_return(then_e) || expr_may_return(else_e),
        SExpr::Block { stmts, tail } => {
            stmts_may_return(stmts) || tail.as_deref().is_some_and(expr_may_return)
        }
        SExpr::Call { args, .. } | SExpr::ArrayLit(args) | SExpr::TupleLit(args) => {
            args.iter().any(expr_may_return)
        }
        SExpr::MethodCall { recv, args, .. } => {
            expr_may_return(recv) || args.iter().any(expr_may_return)
        }
        SExpr::Index { base, index } => expr_may_return(base) || expr_may_return(index),
        SExpr::Subslice {
            base, start, end, ..
        } => {
            expr_may_return(base)
                || start.as_deref().is_some_and(expr_may_return)
                || end.as_deref().is_some_and(expr_may_return)
        }
        SExpr::Range { start, end, .. } => {
            start.as_deref().is_some_and(expr_may_return)
                || end.as_deref().is_some_and(expr_may_return)
        }
        SExpr::ExplicitTrap(_) => false,
        SExpr::FieldAccess { base, .. } => expr_may_return(base),
        SExpr::StructLit(fields) => fields.iter().any(|(_, e)| expr_may_return(e)),
        SExpr::Match {
            scrutinee,
            arms,
            default_arm,
        } => {
            expr_may_return(scrutinee)
                || arms.iter().any(|(_, e)| expr_may_return(e))
                || default_arm.as_deref().is_some_and(expr_may_return)
        }
        SExpr::Int(_, _)
        | SExpr::Bool(_)
        | SExpr::ByteSliceLit(_)
        | SExpr::NullLit
        | SExpr::Var(_) => false,
    }
}

fn stmts_may_return(stmts: &[Stmt]) -> bool {
    for st in stmts {
        match st {
            Stmt::Return(_) | Stmt::TailExpr(_) | Stmt::Break | Stmt::Continue => return true,
            Stmt::Let { init, .. }
            | Stmt::LetTuple { init, .. }
            | Stmt::Assign { rhs: init, .. }
            | Stmt::FieldAssign { rhs: init, .. }
            | Stmt::Assert(init)
            | Stmt::LoopInvariant(init)
            | Stmt::LoopDecreases(init)
            | Stmt::Expr(init) => {
                if expr_may_return(init) {
                    return true;
                }
            }
            Stmt::IndexAssign { index, rhs, .. } => {
                if expr_may_return(index) || expr_may_return(rhs) {
                    return true;
                }
            }
            Stmt::If {
                cond,
                then_body,
                else_body,
            } => {
                if expr_may_return(cond)
                    || stmts_may_return(then_body)
                    || stmts_may_return(else_body)
                {
                    return true;
                }
            }
            Stmt::IfLet {
                scrutinee,
                then_body,
                else_body,
                ..
            } => {
                if expr_may_return(scrutinee)
                    || stmts_may_return(then_body)
                    || stmts_may_return(else_body)
                {
                    return true;
                }
            }
            Stmt::While { cond, body } => {
                if expr_may_return(cond) || stmts_may_return(body) {
                    return true;
                }
            }
            Stmt::Loop { body } => {
                if stmts_may_return(body) {
                    return true;
                }
            }
            Stmt::ForRange {
                start,
                end,
                step,
                body,
                ..
            } => {
                if expr_may_return(start)
                    || expr_may_return(end)
                    || step.as_ref().is_some_and(expr_may_return)
                    || stmts_may_return(body)
                {
                    return true;
                }
            }
            Stmt::ForEach { iter, body, .. } => {
                if expr_may_return(iter) || stmts_may_return(body) {
                    return true;
                }
            }
            Stmt::Line(_) | Stmt::Noop => {}
        }
    }
    false
}

fn collect_assigned_vars_expr(expr: &SExpr, out: &mut BTreeSet<String>) {
    match expr {
        SExpr::Block { stmts, tail } => {
            collect_assigned_vars(stmts, out);
            if let Some(t) = tail {
                collect_assigned_vars_expr(t, out);
            }
        }
        SExpr::Unary(_, e)
        | SExpr::Cast(e, _)
        | SExpr::ArrayRepeat(e, _)
        | SExpr::Try(e)
        | SExpr::EarlyReturn(e)
        | SExpr::FieldAccess { base: e, .. } => collect_assigned_vars_expr(e, out),
        SExpr::Binary(_, l, r) | SExpr::Orelse(l, r) | SExpr::Index { base: l, index: r } => {
            collect_assigned_vars_expr(l, out);
            collect_assigned_vars_expr(r, out);
        }
        SExpr::Subslice {
            base, start, end, ..
        } => {
            collect_assigned_vars_expr(base, out);
            if let Some(s) = start {
                collect_assigned_vars_expr(s, out);
            }
            if let Some(e) = end {
                collect_assigned_vars_expr(e, out);
            }
        }
        SExpr::Range { start, end, .. } => {
            if let Some(s) = start {
                collect_assigned_vars_expr(s, out);
            }
            if let Some(e) = end {
                collect_assigned_vars_expr(e, out);
            }
        }
        SExpr::ExplicitTrap(_) => {}
        SExpr::Ternary {
            cond,
            then_e,
            else_e,
        } => {
            collect_assigned_vars_expr(cond, out);
            collect_assigned_vars_expr(then_e, out);
            collect_assigned_vars_expr(else_e, out);
        }
        SExpr::Call { args, .. } | SExpr::ArrayLit(args) | SExpr::TupleLit(args) => {
            for a in args {
                collect_assigned_vars_expr(a, out);
            }
        }
        SExpr::MethodCall { recv, args, .. } => {
            collect_assigned_vars_expr(recv, out);
            for a in args {
                collect_assigned_vars_expr(a, out);
            }
        }
        SExpr::StructLit(fields) => {
            for (_, e) in fields {
                collect_assigned_vars_expr(e, out);
            }
        }
        SExpr::Match {
            scrutinee,
            arms,
            default_arm,
        } => {
            collect_assigned_vars_expr(scrutinee, out);
            for (_, e) in arms {
                collect_assigned_vars_expr(e, out);
            }
            if let Some(de) = default_arm {
                collect_assigned_vars_expr(de, out);
            }
        }
        SExpr::Int(_, _)
        | SExpr::Bool(_)
        | SExpr::ByteSliceLit(_)
        | SExpr::NullLit
        | SExpr::Var(_) => {}
    }
}

fn collect_assigned_vars(stmts: &[Stmt], out: &mut BTreeSet<String>) {
    for st in stmts {
        match st {
            Stmt::Assign { name, rhs, .. }
            | Stmt::FieldAssign { name, rhs, .. }
            | Stmt::Let {
                name, init: rhs, ..
            } => {
                out.insert(name.clone());
                collect_assigned_vars_expr(rhs, out);
            }
            Stmt::LetTuple { names, init } => {
                for n in names {
                    out.insert(n.clone());
                }
                collect_assigned_vars_expr(init, out);
            }
            Stmt::IndexAssign { name, index, rhs } => {
                out.insert(name.clone());
                collect_assigned_vars_expr(index, out);
                collect_assigned_vars_expr(rhs, out);
            }
            Stmt::If {
                cond,
                then_body,
                else_body,
            } => {
                collect_assigned_vars_expr(cond, out);
                collect_assigned_vars(then_body, out);
                collect_assigned_vars(else_body, out);
            }
            Stmt::IfLet {
                scrutinee,
                then_body,
                else_body,
                ..
            } => {
                collect_assigned_vars_expr(scrutinee, out);
                collect_assigned_vars(then_body, out);
                collect_assigned_vars(else_body, out);
            }
            Stmt::While { cond, body } => {
                collect_assigned_vars_expr(cond, out);
                collect_assigned_vars(body, out);
            }
            Stmt::Loop { body } => {
                collect_assigned_vars(body, out);
            }
            Stmt::ForRange {
                var,
                start,
                end,
                step,
                body,
                ..
            } => {
                out.insert(var.clone());
                collect_assigned_vars_expr(start, out);
                collect_assigned_vars_expr(end, out);
                if let Some(s) = step {
                    collect_assigned_vars_expr(s, out);
                }
                collect_assigned_vars(body, out);
            }
            Stmt::ForEach { var, iter, body } => {
                out.insert(var.clone());
                collect_assigned_vars_expr(iter, out);
                collect_assigned_vars(body, out);
            }
            Stmt::Assert(e)
            | Stmt::LoopInvariant(e)
            | Stmt::LoopDecreases(e)
            | Stmt::Expr(e)
            | Stmt::Return(e)
            | Stmt::TailExpr(e) => collect_assigned_vars_expr(e, out),
            Stmt::Line(_) | Stmt::Break | Stmt::Continue | Stmt::Noop => {}
        }
    }
}

impl<'a> SymExec<'a> {
    fn havoc_symval_like(&mut self, prefix: &str, template: &SymVal) -> SymVal {
        match template {
            SymVal::Bool(_) => {
                self.havoc_counter += 1;
                let vname = format!("__havoc_{prefix}_{}", self.havoc_counter);
                let bv = self.solver.bv_var(&vname, 1);
                SymVal::Bool(bv.bits[0])
            }
            SymVal::Int { ty, .. } => {
                self.havoc_counter += 1;
                let vname = format!("__havoc_{prefix}_{}", self.havoc_counter);
                let bv = self.solver.bv_var(&vname, ty.width);
                if ty.safe_int53 {
                    let max53: i128 = (1i128 << 53) - 1;
                    let hi = self.solver.bv_const_i128(max53, ty.width);
                    let lo = self.solver.bv_const_i128(-max53, ty.width);
                    let le_hi = self.solver.bv_sle(&bv, &hi);
                    let ge_lo = self.solver.bv_sle(&lo, &bv);
                    let in_rng = self.solver.and(le_hi, ge_lo);
                    self.solver.assert_true(in_rng);
                } else if ty.math_unbounded {
                    let bound: i128 = (1i128 << 126) - 1;
                    let hi = self.solver.bv_const_i128(bound, ty.width);
                    let lo = self.solver.bv_const_i128(-bound, ty.width);
                    let le_hi = self.solver.bv_sle(&bv, &hi);
                    let ge_lo = self.solver.bv_sle(&lo, &bv);
                    let in_rng = self.solver.and(le_hi, ge_lo);
                    self.solver.assert_true(in_rng);
                }
                SymVal::Int { bv, ty: *ty }
            }
            SymVal::Array(elems) => {
                let mut out = Vec::with_capacity(elems.len());
                for (i, el) in elems.iter().enumerate() {
                    out.push(self.havoc_symval_like(&format!("{prefix}_{i}"), el));
                }
                SymVal::Array(out)
            }
            SymVal::Slice { elems, len_bv } => {
                self.havoc_counter += 1;
                let lname = format!("__havoc_{prefix}_len_{}", self.havoc_counter);
                let fresh_len = self.solver.bv_var(&lname, len_bv.width());
                let max_bv = self.solver.bv_const(elems.len() as u128, len_bv.width());
                let le_max = self.solver.bv_ule(&fresh_len, &max_bv);
                self.solver.assert_true(le_max);
                let mut out = Vec::with_capacity(elems.len());
                for (i, el) in elems.iter().enumerate() {
                    out.push(self.havoc_symval_like(&format!("{prefix}_{i}"), el));
                }
                SymVal::Slice {
                    elems: out,
                    len_bv: fresh_len,
                }
            }
            SymVal::Struct(fields) => {
                let mut out = BTreeMap::new();
                for (k, v) in fields {
                    out.insert(
                        k.clone(),
                        self.havoc_symval_like(&format!("{prefix}_{k}"), v),
                    );
                }
                SymVal::Struct(out)
            }
            SymVal::Uninit => SymVal::Uninit,
        }
    }

    fn widen_to_measure(&self, val: SymVal) -> Result<Bv, String> {
        let SymVal::Int { bv, ty } = val else {
            return Err(String::from("loop_decreases measure must be an integer"));
        };
        if bv.width() == MEASURE_WIDTH {
            Ok(bv)
        } else if bv.width() < MEASURE_WIDTH {
            let extra = MEASURE_WIDTH - bv.width();
            if ty.signed {
                Ok(self.solver.bv_sign_extend(&bv, extra))
            } else {
                Ok(self.solver.bv_zero_extend(&bv, extra))
            }
        } else {
            Ok(self.solver.bv_extract(&bv, MEASURE_WIDTH - 1, 0))
        }
    }

    fn eval_loop_measure(
        &mut self,
        decreases_opt: Option<&SExpr>,
        cond: &SExpr,
        env: &mut ExecEnv,
        guard: i32,
        call_depth: usize,
    ) -> Result<Bv, String> {
        if let Some(dec_e) = decreases_opt {
            let v = self.eval_expr(dec_e, env, guard, None, call_depth)?;
            return self.widen_to_measure(v);
        }
        if let SExpr::Binary(op, l, r) = cond {
            if matches!(*op, "<" | "<=" | ">" | ">=") {
                let lv = self.eval_expr(l, env, guard, None, call_depth)?;
                let rv = self.eval_expr(r, env, guard, Some(lv.ty()), call_depth)?;
                let lw = self.widen_to_measure(lv)?;
                let rw = self.widen_to_measure(rv)?;
                let one = self.solver.bv_const(1, MEASURE_WIDTH);
                return match *op {
                    "<" => Ok(self.solver.bv_sub(&rw, &lw)),
                    "<=" => {
                        let d = self.solver.bv_sub(&rw, &lw);
                        Ok(self.solver.bv_add(&d, &one))
                    }
                    ">" => Ok(self.solver.bv_sub(&lw, &rw)),
                    ">=" => {
                        let d = self.solver.bv_sub(&lw, &rw);
                        Ok(self.solver.bv_add(&d, &one))
                    }
                    _ => unreachable!(),
                };
            }
        }
        Err(String::from(
            "inductive while loop with loop_invariant requires loop_decreases(<measure>) for termination proof",
        ))
    }
    fn record_safety_classified(&mut self, cond: i32, bug_class: &'static str, reason: &str) {
        if cond != LIT_FALSE {
            self.safety_fail = self.solver.or(self.safety_fail, cond);
            self.safety_sites.push(SafetySite {
                cond,
                line: self.cur_line.max(1),
                bug_class,
                reason: reason.to_string(),
            });
        }
    }

    fn record_safety(&mut self, cond: i32, reason: &str) {
        let lower = reason.to_ascii_lowercase();
        let class = if lower.contains("division") || lower.contains("modulo") {
            "DivisionByZero"
        } else if lower.contains("shift") {
            "ShiftOutOfBounds"
        } else if lower.contains("out of bounds") || lower.contains("slice range") {
            "IndexOutOfBounds"
        } else if lower.contains("unwrap") || lower.contains("expect") {
            "UnwrapOnNoneOrErr"
        } else if lower.contains("invariant") || lower.contains("decreases") {
            "LoopInvariantViolation"
        } else if lower.contains("exhaustive") {
            "NonExhaustiveMatch"
        } else if lower.contains("callee") {
            "CalleePreconditionViolated"
        } else if lower.contains("safeint53") {
            "SafeInt53Overflow"
        } else if lower.contains("assert") || lower.contains("panic") || lower.contains("clamp") {
            "ExplicitPanicOrAssert"
        } else {
            "ArithmeticOverflow"
        };
        self.record_safety_classified(cond, class, reason);
    }

    fn active_in(&mut self, env: &ExecEnv, path: i32) -> i32 {
        let not_bc = self.solver.and(-env.has_broken, -env.has_continued);
        let not_stop = self.solver.and(-env.has_returned, not_bc);
        self.solver.and(path, not_stop)
    }

    fn record_envelope(&mut self, cond: i32) {
        if cond != LIT_FALSE {
            self.envelope_overflow = self.solver.or(self.envelope_overflow, cond);
        }
    }

    fn check_math_envelope(&mut self, path: i32, bv: &Bv, ty: SymType) {
        if !ty.math_unbounded || bv.width() < MATH_WIDTH {
            return;
        }
        // Require value to fit in signed (MATH_WIDTH - 2)-bit range so MATH_WIDTH signed math never wraps
        let b_lo = bv.bits[MATH_WIDTH - 3];
        let b_mid = bv.bits[MATH_WIDTH - 2];
        let b_hi = bv.bits[MATH_WIDTH - 1];
        let ok1 = self.solver.iff(b_lo, b_mid);
        let ok2 = self.solver.iff(b_mid, b_hi);
        let ok = self.solver.and(ok1, ok2);
        let bad = self.solver.and(path, -ok);
        self.record_envelope(bad);

        if ty.safe_int53 {
            let max53: i128 = (1i128 << 53) - 1;
            let hi = self.solver.bv_const_i128(max53, MATH_WIDTH);
            let lo = self.solver.bv_const_i128(-max53, MATH_WIDTH);
            let le_hi = self.solver.bv_sle(bv, &hi);
            let ge_lo = self.solver.bv_sle(&lo, bv);
            let in53 = self.solver.and(le_hi, ge_lo);
            let oob = self.solver.and(path, -in53);
            self.record_safety(oob, "SafeInt53 range overflow");
        }
    }

    fn cast_val(&mut self, val: &SymVal, target: SymType) -> Result<SymVal, String> {
        if matches!(val, SymVal::Struct(_) | SymVal::Uninit) {
            return Ok(val.clone());
        }
        if let SymVal::Array(elems) = val {
            let mut out = Vec::with_capacity(elems.len());
            for el in elems {
                out.push(self.cast_val(el, target)?);
            }
            return Ok(SymVal::Array(out));
        }
        if let SymVal::Slice { elems, len_bv } = val {
            let mut out = Vec::with_capacity(elems.len());
            for el in elems {
                out.push(self.cast_val(el, target)?);
            }
            return Ok(SymVal::Slice {
                elems: out,
                len_bv: len_bv.clone(),
            });
        }
        if target.is_bool {
            return match val {
                SymVal::Bool(b) => Ok(SymVal::Bool(*b)),
                SymVal::Int { bv, .. } => {
                    let zero = self.solver.bv_const(0, bv.width());
                    let eq = self.solver.bv_eq(bv, &zero);
                    Ok(SymVal::Bool(-eq))
                }
                SymVal::Array(_) | SymVal::Slice { .. } | SymVal::Struct(_) | SymVal::Uninit => {
                    unreachable!()
                }
            };
        }
        match val {
            SymVal::Bool(b) => {
                let mut bits = vec![LIT_FALSE; target.width];
                bits[0] = *b;
                Ok(SymVal::Int {
                    bv: Bv { bits },
                    ty: target,
                })
            }
            SymVal::Int { bv, ty } => {
                let resized = if bv.width() == target.width {
                    bv.clone()
                } else if bv.width() < target.width {
                    let extra = target.width - bv.width();
                    if ty.signed {
                        self.solver.bv_sign_extend(bv, extra)
                    } else {
                        self.solver.bv_zero_extend(bv, extra)
                    }
                } else {
                    self.solver.bv_extract(bv, target.width - 1, 0)
                };
                Ok(SymVal::Int {
                    bv: resized,
                    ty: target,
                })
            }
            SymVal::Array(_) | SymVal::Slice { .. } | SymVal::Struct(_) | SymVal::Uninit => {
                unreachable!()
            }
        }
    }

    fn promote_c_int(&mut self, val: &SymVal) -> Result<SymVal, String> {
        if self.lang.is_c_like() {
            if let SymVal::Int { ty, .. } = val {
                if !ty.math_unbounded && ty.width < 32 {
                    return self.cast_val(val, SymType::fixed(32, true));
                }
            }
        }
        Ok(val.clone())
    }

    fn unify_int_pair(
        &mut self,
        a: &SymVal,
        b: &SymVal,
        hint: Option<SymType>,
    ) -> Result<(Bv, Bv, SymType), String> {
        let a_prom = self.promote_c_int(a)?;
        let b_prom = self.promote_c_int(b)?;
        let SymVal::Int { bv: abv, ty: aty } = &a_prom else {
            return Err(String::from("expected integer operand"));
        };
        let SymVal::Int { bv: bbv, ty: bty } = &b_prom else {
            return Err(String::from("expected integer operand"));
        };
        let eff_hint = if self.lang.is_c_like() {
            hint.filter(|t| !t.is_bool && (t.math_unbounded || t.width >= 32))
        } else {
            hint.filter(|t| !t.is_bool)
        };
        let target = if aty.math_unbounded || bty.math_unbounded {
            if aty.safe_int53 || bty.safe_int53 {
                SymType::SAFE_INT53
            } else {
                SymType::MATH_INT
            }
        } else if let Some(h) = eff_hint {
            h
        } else if aty.width >= bty.width {
            *aty
        } else {
            *bty
        };
        let SymVal::Int { bv: a2, .. } = self.cast_val(
            &SymVal::Int {
                bv: abv.clone(),
                ty: *aty,
            },
            target,
        )?
        else {
            unreachable!()
        };
        let SymVal::Int { bv: b2, .. } = self.cast_val(
            &SymVal::Int {
                bv: bbv.clone(),
                ty: *bty,
            },
            target,
        )?
        else {
            unreachable!()
        };
        Ok((a2, b2, target))
    }

    fn checked_mul(&mut self, a: &Bv, b: &Bv, signed: bool) -> (Bv, i32) {
        let w = a.width();
        let prod = self.solver.bv_mul(a, b);
        if signed {
            // Check exact overflow using (w+2)-bit signed multiply only if small, or check sign-ext consistency
            let a_ext = self.solver.bv_sign_extend(a, w);
            let b_ext = self.solver.bv_sign_extend(b, w);
            let full = self.solver.bv_mul(&a_ext, &b_ext);
            let sb = prod.sign_bit();
            let mut ovf = LIT_FALSE;
            for &bit in full.bits.iter().take(2 * w).skip(w) {
                let diff = self.solver.xor(bit, sb);
                ovf = self.solver.or(ovf, diff);
            }
            (prod, ovf)
        } else {
            let a_ext = self.solver.bv_zero_extend(a, w);
            let b_ext = self.solver.bv_zero_extend(b, w);
            let full = self.solver.bv_mul(&a_ext, &b_ext);
            let mut ovf = LIT_FALSE;
            for &bit in full.bits.iter().take(2 * w).skip(w) {
                ovf = self.solver.or(ovf, bit);
            }
            (prod, ovf)
        }
    }

    fn mux_val(&mut self, cond: i32, t: &SymVal, f: &SymVal) -> Result<SymVal, String> {
        match (t, f) {
            (SymVal::Uninit, SymVal::Uninit) => Ok(SymVal::Uninit),
            (SymVal::Uninit, other) => {
                let z = zero_symval_like(self.solver, other);
                self.mux_val(cond, &z, other)
            }
            (other, SymVal::Uninit) => {
                let z = zero_symval_like(self.solver, other);
                self.mux_val(cond, other, &z)
            }
            (SymVal::Bool(a), SymVal::Bool(b)) => Ok(SymVal::Bool(self.solver.mux(cond, *a, *b))),
            (SymVal::Int { .. }, SymVal::Int { .. }) => {
                let (a, b, ty) = self.unify_int_pair(t, f, None)?;
                Ok(SymVal::Int {
                    bv: self.solver.bv_ite(cond, &a, &b),
                    ty,
                })
            }
            (SymVal::Array(ta), SymVal::Array(fa)) if ta.len() == fa.len() => {
                let mut out = Vec::with_capacity(ta.len());
                for (te, fe) in ta.iter().zip(fa.iter()) {
                    out.push(self.mux_val(cond, te, fe)?);
                }
                Ok(SymVal::Array(out))
            }
            (
                SymVal::Slice {
                    elems: ta,
                    len_bv: tl,
                },
                SymVal::Slice {
                    elems: fa,
                    len_bv: fl,
                },
            ) => {
                let cap = ta.len().max(fa.len());
                let z = ta
                    .first()
                    .or_else(|| fa.first())
                    .map(|e| zero_symval_like(self.solver, e))
                    .unwrap_or(SymVal::Uninit);
                let mut out = Vec::with_capacity(cap);
                for i in 0..cap {
                    let te = ta.get(i).unwrap_or(&z);
                    let fe = fa.get(i).unwrap_or(&z);
                    out.push(self.mux_val(cond, te, fe)?);
                }
                let merged_len = self.solver.bv_ite(cond, tl, fl);
                Ok(SymVal::Slice {
                    elems: out,
                    len_bv: merged_len,
                })
            }
            (SymVal::Struct(ts), SymVal::Struct(fs)) if ts.len() == fs.len() => {
                let mut out = BTreeMap::new();
                for (k, tv) in ts {
                    let fv = fs
                        .get(k)
                        .ok_or_else(|| format!("struct field mismatch '{k}' across branches"))?;
                    out.insert(k.clone(), self.mux_val(cond, tv, fv)?);
                }
                Ok(SymVal::Struct(out))
            }
            // Zig implicit `T -> ?T` coercion when one branch returns `null` and the other returns `T`
            (a, b)
                if self.lang == SourceLang::Zig && is_option_struct(a) && !is_option_struct(b) =>
            {
                let wrapped = make_option_some(b.clone());
                self.mux_val(cond, a, &wrapped)
            }
            (a, b)
                if self.lang == SourceLang::Zig && !is_option_struct(a) && is_option_struct(b) =>
            {
                let wrapped = make_option_some(a.clone());
                self.mux_val(cond, &wrapped, b)
            }
            _ => Err(String::from(
                "type mismatch across symbolic if/else branches",
            )),
        }
    }

    fn merge_envs(
        &mut self,
        cond: i32,
        then_env: &ExecEnv,
        else_env: &ExecEnv,
    ) -> Result<ExecEnv, String> {
        let mut vars = BTreeMap::new();
        for (k, tv) in &then_env.vars {
            if let Some(ev) = else_env.vars.get(k) {
                vars.insert(k.clone(), self.mux_val(cond, tv, ev)?);
            }
        }
        let has_returned = self
            .solver
            .mux(cond, then_env.has_returned, else_env.has_returned);
        let has_broken = self
            .solver
            .mux(cond, then_env.has_broken, else_env.has_broken);
        let has_continued = self
            .solver
            .mux(cond, then_env.has_continued, else_env.has_continued);
        let ret_val = match (&then_env.ret_val, &else_env.ret_val) {
            (Some(tr), Some(er)) => Some(self.mux_val(cond, tr, er)?),
            (Some(tr), None) => Some(tr.clone()),
            (None, Some(er)) => Some(er.clone()),
            (None, None) => None,
        };
        Ok(ExecEnv {
            vars,
            has_returned,
            has_broken,
            has_continued,
            ret_val,
        })
    }

    fn eval_slice_eq(&mut self, lv: &SymVal, rv: &SymVal) -> Result<i32, String> {
        fn extract_slice<'a>(
            v: &'a SymVal,
            solver: &BvSolver,
        ) -> Option<(&'a [SymVal], Bv, Option<usize>)> {
            match v {
                SymVal::Array(elems) => Some((
                    elems.as_slice(),
                    solver.bv_const(elems.len() as u128, 64),
                    Some(elems.len()),
                )),
                SymVal::Slice { elems, len_bv } => {
                    let mut const_len = Some(0usize);
                    for (bit_i, &b) in len_bv.bits.iter().enumerate() {
                        if b == LIT_TRUE {
                            if bit_i < 64 {
                                const_len = const_len.map(|acc| acc | (1usize << bit_i));
                            } else {
                                const_len = None;
                            }
                        } else if b != LIT_FALSE {
                            const_len = None;
                            break;
                        }
                    }
                    Some((elems.as_slice(), len_bv.clone(), const_len))
                }
                _ => None,
            }
        }
        let (l_elems, l_len, l_const_len) =
            extract_slice(lv, self.solver).ok_or_else(|| String::from("expected slice/array"))?;
        let (r_elems, r_len, r_const_len) =
            extract_slice(rv, self.solver).ok_or_else(|| String::from("expected slice/array"))?;
        // Fail closed if comparing a symbolic slice against a literal longer than its max_len bound!
        if l_const_len.is_none() {
            if let Some(rc) = r_const_len {
                if rc > l_elems.len() {
                    return Err(format!(
                        "slice/string literal length ({rc}) exceeds symbolic slice max_len ({})",
                        l_elems.len()
                    ));
                }
            }
        }
        if r_const_len.is_none() {
            if let Some(lc) = l_const_len {
                if lc > r_elems.len() {
                    return Err(format!(
                        "slice/string literal length ({lc}) exceeds symbolic slice max_len ({})",
                        r_elems.len()
                    ));
                }
            }
        }
        let w = l_len.width().max(r_len.width());
        let ll = if l_len.width() < w {
            self.solver.bv_zero_extend(&l_len, w - l_len.width())
        } else {
            l_len
        };
        let rl = if r_len.width() < w {
            self.solver.bv_zero_extend(&r_len, w - r_len.width())
        } else {
            r_len
        };
        let mut eq = self.solver.bv_eq(&ll, &rl);
        let max_cmp = l_elems.len().min(r_elems.len());
        for k in 0..max_cmp {
            let k_bv = self.solver.bv_const(k as u128, w);
            let in_bounds = self.solver.bv_ult(&k_bv, &ll);
            let elem_eq = match (&l_elems[k], &r_elems[k]) {
                (SymVal::Int { bv: a, .. }, SymVal::Int { bv: b, .. }) => {
                    let ew = a.width().max(b.width());
                    let a2 = if a.width() < ew {
                        self.solver.bv_zero_extend(a, ew - a.width())
                    } else {
                        a.clone()
                    };
                    let b2 = if b.width() < ew {
                        self.solver.bv_zero_extend(b, ew - b.width())
                    } else {
                        b.clone()
                    };
                    self.solver.bv_eq(&a2, &b2)
                }
                (SymVal::Bool(a), SymVal::Bool(b)) => self.solver.iff(*a, *b),
                _ => return Err(String::from("slice equality requires scalar elements")),
            };
            let imp = self.solver.or(-in_bounds, elem_eq);
            eq = self.solver.and(eq, imp);
        }
        Ok(eq)
    }

    fn match_single_pat(
        &mut self,
        scr_val: &SymVal,
        pat: &MatchPat,
        bind_out: &mut Option<(String, SymVal)>,
    ) -> Result<i32, String> {
        match (scr_val, pat) {
            (_, MatchPat::Wild) => Ok(LIT_TRUE),
            (SymVal::Struct(fields), MatchPat::Tuple(subpats)) => {
                let mut acc = LIT_TRUE;
                for (idx, sp) in subpats.iter().enumerate() {
                    let key = idx.to_string();
                    let fv = fields
                        .get(&key)
                        .ok_or_else(|| format!("tuple scrutinee missing element .{idx}"))?;
                    let m = self.match_single_pat(fv, sp, bind_out)?;
                    acc = self.solver.and(acc, m);
                }
                Ok(acc)
            }
            (SymVal::Bool(b), MatchPat::Bool(pb)) => Ok(if *pb { *b } else { -*b }),
            (SymVal::Slice { .. } | SymVal::Array(_), MatchPat::Bytes(bs)) => {
                let u8_ty = SymType::fixed(8, false);
                let elems: Vec<SymVal> = bs
                    .iter()
                    .map(|&b| SymVal::Int {
                        bv: self.solver.bv_const(u128::from(b), 8),
                        ty: u8_ty,
                    })
                    .collect();
                let lit_val = SymVal::Slice {
                    elems,
                    len_bv: self.solver.bv_const(bs.len() as u128, 64),
                };
                self.eval_slice_eq(scr_val, &lit_val)
            }
            (SymVal::Int { bv, ty }, MatchPat::Int(v)) => {
                let mask = if ty.width >= 128 {
                    u128::MAX
                } else {
                    (1u128 << ty.width) - 1
                };
                let c = self.solver.bv_const((*v as u128) & mask, ty.width);
                Ok(self.solver.bv_eq(bv, &c))
            }
            (SymVal::Int { bv, ty }, MatchPat::Range(lo, hi)) => {
                let mask = if ty.width >= 128 {
                    u128::MAX
                } else {
                    (1u128 << ty.width) - 1
                };
                let lo_c = self.solver.bv_const((*lo as u128) & mask, ty.width);
                let hi_c = self.solver.bv_const((*hi as u128) & mask, ty.width);
                let ge = if ty.signed {
                    self.solver.bv_sle(&lo_c, bv)
                } else {
                    self.solver.bv_ule(&lo_c, bv)
                };
                let le = if ty.signed {
                    self.solver.bv_sle(bv, &hi_c)
                } else {
                    self.solver.bv_ule(bv, &hi_c)
                };
                Ok(self.solver.and(ge, le))
            }
            (SymVal::Struct(fields), MatchPat::Adt { kind, bind, subpat }) => {
                let (tag_lit, payload_key) = match *kind {
                    "Some" => {
                        let Some(SymVal::Bool(t)) = fields.get("is_some") else {
                            return Err(String::from("Some pattern requires Option scrutinee"));
                        };
                        (*t, Some("value"))
                    }
                    "None" => {
                        let Some(SymVal::Bool(t)) = fields.get("is_some") else {
                            return Err(String::from("None pattern requires Option scrutinee"));
                        };
                        (-*t, None)
                    }
                    "Ok" => {
                        let Some(SymVal::Bool(t)) = fields.get("is_ok") else {
                            return Err(String::from("Ok pattern requires Result scrutinee"));
                        };
                        (*t, Some("value"))
                    }
                    "Err" => {
                        let Some(SymVal::Bool(t)) = fields.get("is_ok") else {
                            return Err(String::from("Err pattern requires Result scrutinee"));
                        };
                        (-*t, Some("err"))
                    }
                    _ => return Err(format!("unsupported ADT pattern '{kind}'")),
                };
                let mut cond = tag_lit;
                if let Some(pkey) = payload_key {
                    let payload = fields
                        .get(pkey)
                        .ok_or_else(|| format!("missing ADT payload field '{pkey}'"))?;
                    if let Some(bname) = bind {
                        *bind_out = Some((bname.clone(), payload.clone()));
                    }
                    if let Some(sp) = subpat {
                        let sub_lit = self.match_single_pat(payload, sp, bind_out)?;
                        cond = self.solver.and(cond, sub_lit);
                    }
                }
                Ok(cond)
            }
            _ => Err(String::from("match pattern type mismatch")),
        }
    }

    fn eval_expr(
        &mut self,
        expr: &SExpr,
        env: &mut ExecEnv,
        path: i32,
        hint: Option<SymType>,
        call_depth: usize,
    ) -> Result<SymVal, String> {
        let path = self.solver.and(path, -env.has_returned);
        match expr {
            SExpr::Bool(b) => Ok(SymVal::Bool(if *b { LIT_TRUE } else { LIT_FALSE })),
            SExpr::NullLit => Ok(make_option_none()),
            SExpr::Try(inner) => {
                let v = self.eval_expr(inner, env, path, None, call_depth)?;
                let live = self.solver.and(path, -env.has_returned);
                if is_option_struct(&v) {
                    let SymVal::Struct(fields) = v else {
                        unreachable!()
                    };
                    let Some(&SymVal::Bool(is_some)) = fields.get("is_some") else {
                        unreachable!()
                    };
                    let payload = fields.get("value").cloned().unwrap_or(SymVal::Uninit);
                    let ret_cond = self.solver.and(live, -is_some);
                    if ret_cond != LIT_FALSE {
                        let none_v = make_option_none();
                        env.ret_val = match &env.ret_val {
                            Some(prev_r) => Some(self.mux_val(ret_cond, &none_v, prev_r)?),
                            None => Some(none_v),
                        };
                        env.has_returned = self.solver.or(env.has_returned, ret_cond);
                    }
                    Ok(payload)
                } else if is_result_struct(&v) {
                    let SymVal::Struct(fields) = v else {
                        unreachable!()
                    };
                    let Some(&SymVal::Bool(is_ok)) = fields.get("is_ok") else {
                        unreachable!()
                    };
                    let ok_val = fields.get("value").cloned().unwrap_or(SymVal::Uninit);
                    let err_val = fields.get("err").cloned().unwrap_or(SymVal::Uninit);
                    let ret_cond = self.solver.and(live, -is_ok);
                    if ret_cond != LIT_FALSE {
                        let early_err = make_result_err(err_val);
                        env.ret_val = match &env.ret_val {
                            Some(prev_r) => Some(self.mux_val(ret_cond, &early_err, prev_r)?),
                            None => Some(early_err),
                        };
                        env.has_returned = self.solver.or(env.has_returned, ret_cond);
                    }
                    Ok(ok_val)
                } else {
                    Err(String::from("`?` operator requires Option or Result value"))
                }
            }
            SExpr::Orelse(lhs, rhs) => {
                let lv = self.eval_expr(lhs, env, path, None, call_depth)?;
                let live = self.solver.and(path, -env.has_returned);
                if !is_option_struct(&lv) {
                    return Err(String::from("`orelse` requires an optional `?T` value"));
                }
                let SymVal::Struct(fields) = lv else {
                    unreachable!()
                };
                let Some(&SymVal::Bool(is_some)) = fields.get("is_some") else {
                    unreachable!()
                };
                let some_val = fields.get("value").cloned().unwrap_or(SymVal::Uninit);
                let p_none = self.solver.and(live, -is_some);
                let mut else_env = env.clone();
                let rv = self.eval_expr(rhs, &mut else_env, p_none, hint, call_depth)?;
                *env = self.merge_envs(is_some, env, &else_env)?;
                if matches!(rv, SymVal::Uninit) {
                    Ok(some_val)
                } else {
                    self.mux_val(is_some, &some_val, &rv)
                }
            }
            SExpr::EarlyReturn(inner) => {
                let v = self.eval_expr(inner, env, path, None, call_depth)?;
                let live = self.solver.and(path, -env.has_returned);
                if live != LIT_FALSE {
                    env.ret_val = match &env.ret_val {
                        Some(prev_r) => Some(self.mux_val(live, &v, prev_r)?),
                        None => Some(v),
                    };
                    env.has_returned = self.solver.or(env.has_returned, live);
                }
                Ok(SymVal::Uninit)
            }
            SExpr::Int(v, lit_ty) => {
                let ty = lit_ty
                    .or_else(|| hint.filter(|t| !t.is_bool))
                    .unwrap_or_else(|| match self.lang {
                        SourceLang::Python | SourceLang::TypeScript => SymType::MATH_INT,
                        SourceLang::C | SourceLang::Cpp => SymType::fixed(32, true),
                        SourceLang::Rust | SourceLang::Zig => SymType::fixed(64, false),
                    });
                Ok(SymVal::Int {
                    bv: self.solver.bv_const(*v, ty.width),
                    ty,
                })
            }
            SExpr::ByteSliceLit(bs) => {
                let u8_ty = SymType::fixed(8, false);
                let elems: Vec<SymVal> = bs
                    .iter()
                    .map(|&b| SymVal::Int {
                        bv: self.solver.bv_const(u128::from(b), 8),
                        ty: u8_ty,
                    })
                    .collect();
                Ok(SymVal::Slice {
                    elems,
                    len_bv: self.solver.bv_const(bs.len() as u128, 64),
                })
            }
            SExpr::Range { .. } => Err(String::from(
                "standalone range expressions are only supported inside slice.get(...)",
            )),
            SExpr::Var(name) => env
                .vars
                .get(name)
                .cloned()
                .ok_or_else(|| format!("unknown variable '{name}' in source_qfbv")),
            SExpr::Cast(inner, target) => {
                let v = self.eval_expr(inner, env, path, Some(*target), call_depth)?;
                self.cast_val(&v, *target)
            }
            SExpr::Unary(op, inner) => {
                let u_hint = if self.lang.is_c_like() && matches!(*op, "~" | "-") {
                    hint.filter(|t| t.is_bool || t.math_unbounded || t.width >= 32)
                } else {
                    hint
                };
                let v = self.eval_expr(inner, env, path, u_hint, call_depth)?;
                let v = if matches!(*op, "~" | "-") {
                    self.promote_c_int(&v)?
                } else {
                    v
                };
                match (*op, v) {
                    ("!", SymVal::Bool(b)) => Ok(SymVal::Bool(-b)),
                    ("!", SymVal::Int { bv, .. }) => {
                        let z = self.solver.bv_const(0, bv.width());
                        Ok(SymVal::Bool(self.solver.bv_eq(&bv, &z)))
                    }
                    ("~", SymVal::Int { bv, ty }) => Ok(SymVal::Int {
                        bv: self.solver.bv_not(&bv),
                        ty,
                    }),
                    ("-", SymVal::Int { bv, ty }) => {
                        if !ty.signed && !ty.math_unbounded {
                            return Err(String::from("unary '-' on unsigned integer"));
                        }
                        if self
                            .lang
                            .checks_default_overflow(ty.signed, ty.math_unbounded)
                        {
                            let min_val = self.solver.bv_const(1u128 << (ty.width - 1), ty.width);
                            let is_min = self.solver.bv_eq(&bv, &min_val);
                            let bad = self.solver.and(path, is_min);
                            self.record_safety(bad, "signed unary negation overflow");
                        }
                        let neg = self.solver.bv_neg(&bv);
                        self.check_math_envelope(path, &neg, ty);
                        Ok(SymVal::Int { bv: neg, ty })
                    }
                    _ => Err(format!("unsupported unary op '{op}'")),
                }
            }
            SExpr::Ternary {
                cond,
                then_e,
                else_e,
            } => {
                let SymVal::Bool(c) =
                    self.eval_expr(cond, env, path, Some(SymType::BOOL), call_depth)?
                else {
                    return Err(String::from("ternary condition must be boolean"));
                };
                let p_then = self.solver.and(path, c);
                let p_else = self.solver.and(path, -c);
                let mut t_env = env.clone();
                let mut e_env = env.clone();
                let tv = self.eval_expr(then_e, &mut t_env, p_then, hint, call_depth)?;
                let ev = self.eval_expr(else_e, &mut e_env, p_else, hint, call_depth)?;
                *env = self.merge_envs(c, &t_env, &e_env)?;
                self.mux_val(c, &tv, &ev)
            }
            SExpr::Block { stmts, tail } => {
                let mut sub = env.clone();
                self.exec_stmts(stmts, &mut sub, path, hint, call_depth)?;
                let active = self.solver.and(path, -sub.has_returned);
                let val = if let Some(t) = tail {
                    self.eval_expr(t, &mut sub, active, hint, call_depth)?
                } else if let Some(r) = sub.ret_val.clone() {
                    r
                } else {
                    return Err(String::from("block expression produced no value"));
                };
                *env = sub;
                Ok(val)
            }
            SExpr::Binary(op, l, r) => {
                if *op == "&&" {
                    let SymVal::Bool(lv) =
                        self.eval_expr(l, env, path, Some(SymType::BOOL), call_depth)?
                    else {
                        return Err(String::from("'&&' requires boolean operands"));
                    };
                    let p_rhs = self.solver.and(path, lv);
                    let SymVal::Bool(rv) =
                        self.eval_expr(r, env, p_rhs, Some(SymType::BOOL), call_depth)?
                    else {
                        return Err(String::from("'&&' requires boolean operands"));
                    };
                    return Ok(SymVal::Bool(self.solver.and(lv, rv)));
                }
                if *op == "||" {
                    let SymVal::Bool(lv) =
                        self.eval_expr(l, env, path, Some(SymType::BOOL), call_depth)?
                    else {
                        return Err(String::from("'||' requires boolean operands"));
                    };
                    let p_rhs = self.solver.and(path, -lv);
                    let SymVal::Bool(rv) =
                        self.eval_expr(r, env, p_rhs, Some(SymType::BOOL), call_depth)?
                    else {
                        return Err(String::from("'||' requires boolean operands"));
                    };
                    return Ok(SymVal::Bool(self.solver.or(lv, rv)));
                }

                // Infer operand type hint cleanly (e.g. `x + 1` inherits `x`'s type!).
                // In C/C++, never narrow operands below `int` (32-bit signed) before arithmetic.
                let l_hint = if self.lang.is_c_like() {
                    hint.filter(|t| t.is_bool || t.math_unbounded || t.width >= 32)
                } else {
                    hint
                };
                let lv = self.eval_expr(l, env, path, l_hint, call_depth)?;
                let live_after_l = self.solver.and(path, -env.has_returned);
                let r_hint = match &lv {
                    SymVal::Int { ty, .. } => {
                        if self.lang.is_c_like() && !ty.math_unbounded && ty.width < 32 {
                            Some(SymType::fixed(32, true))
                        } else {
                            Some(*ty)
                        }
                    }
                    SymVal::Bool(_) => Some(SymType::BOOL),
                    SymVal::Array(_)
                    | SymVal::Slice { .. }
                    | SymVal::Struct(_)
                    | SymVal::Uninit => None,
                };
                let rv = self.eval_expr(r, env, live_after_l, r_hint, call_depth)?;
                let path = self.solver.and(live_after_l, -env.has_returned);

                if matches!(*op, "==" | "!=") {
                    if let (SymVal::Bool(a), SymVal::Bool(b)) = (&lv, &rv) {
                        let eq = self.solver.iff(*a, *b);
                        return Ok(SymVal::Bool(if *op == "==" { eq } else { -eq }));
                    }
                    if matches!(lv, SymVal::Slice { .. } | SymVal::Array(_))
                        && matches!(rv, SymVal::Slice { .. } | SymVal::Array(_))
                    {
                        let eq = self.eval_slice_eq(&lv, &rv)?;
                        return Ok(SymVal::Bool(if *op == "==" { eq } else { -eq }));
                    }
                    // Zig `opt == null` / `opt != null` (or `null == opt`)
                    if is_option_struct(&lv) && is_none_sentinel(&rv) {
                        let SymVal::Struct(m) = &lv else {
                            unreachable!()
                        };
                        let SymVal::Bool(is_some) = m["is_some"] else {
                            unreachable!()
                        };
                        return Ok(SymVal::Bool(if *op == "==" { -is_some } else { is_some }));
                    }
                    if is_none_sentinel(&lv) && is_option_struct(&rv) {
                        let SymVal::Struct(m) = &rv else {
                            unreachable!()
                        };
                        let SymVal::Bool(is_some) = m["is_some"] else {
                            unreachable!()
                        };
                        return Ok(SymVal::Bool(if *op == "==" { -is_some } else { is_some }));
                    }
                }
                let (a, b, ty) = self.unify_int_pair(&lv, &rv, hint)?;
                let check_ovf = self
                    .lang
                    .checks_default_overflow(ty.signed, ty.math_unbounded);

                match *op {
                    "==" => Ok(SymVal::Bool(self.solver.bv_eq(&a, &b))),
                    "!=" => {
                        let eq = self.solver.bv_eq(&a, &b);
                        Ok(SymVal::Bool(-eq))
                    }
                    "<" => Ok(SymVal::Bool(if ty.signed {
                        self.solver.bv_slt(&a, &b)
                    } else {
                        self.solver.bv_ult(&a, &b)
                    })),
                    "<=" => Ok(SymVal::Bool(if ty.signed {
                        self.solver.bv_sle(&a, &b)
                    } else {
                        self.solver.bv_ule(&a, &b)
                    })),
                    ">" => Ok(SymVal::Bool(if ty.signed {
                        self.solver.bv_slt(&b, &a)
                    } else {
                        self.solver.bv_ult(&b, &a)
                    })),
                    ">=" => Ok(SymVal::Bool(if ty.signed {
                        self.solver.bv_sle(&b, &a)
                    } else {
                        self.solver.bv_ule(&b, &a)
                    })),
                    "+" | "+%" => {
                        let res = self.solver.bv_add(&a, &b);
                        if *op == "+" && check_ovf {
                            let ovf = if ty.signed {
                                let same_s = self.solver.iff(a.sign_bit(), b.sign_bit());
                                let diff_r = self.solver.xor(a.sign_bit(), res.sign_bit());
                                self.solver.and(same_s, diff_r)
                            } else {
                                self.solver.bv_ult(&res, &a)
                            };
                            let bad = self.solver.and(path, ovf);
                            self.record_safety(bad, "arithmetic addition overflow");
                        }
                        self.check_math_envelope(path, &res, ty);
                        Ok(SymVal::Int { bv: res, ty })
                    }
                    "-" | "-%" => {
                        let res = self.solver.bv_sub(&a, &b);
                        if *op == "-" && check_ovf {
                            let ovf = if ty.signed {
                                let diff_s = self.solver.xor(a.sign_bit(), b.sign_bit());
                                let diff_r = self.solver.xor(a.sign_bit(), res.sign_bit());
                                self.solver.and(diff_s, diff_r)
                            } else {
                                self.solver.bv_ult(&a, &b)
                            };
                            let bad = self.solver.and(path, ovf);
                            self.record_safety(bad, "arithmetic subtraction overflow/underflow");
                        }
                        self.check_math_envelope(path, &res, ty);
                        Ok(SymVal::Int { bv: res, ty })
                    }
                    "*" | "*%" => {
                        let res = if *op == "*" && check_ovf {
                            let (p, ovf) = self.checked_mul(&a, &b, ty.signed);
                            let bad = self.solver.and(path, ovf);
                            self.record_safety(bad, "arithmetic multiplication overflow");
                            p
                        } else if ty.math_unbounded {
                            // Check exact widened sign-extension BEFORE truncating to MATH_WIDTH
                            // so huge products like (1<<68)*(1<<68) fail closed via envelope_overflow.
                            let (p, ovf) = self.checked_mul(&a, &b, true);
                            let bad = self.solver.and(path, ovf);
                            self.record_envelope(bad);
                            p
                        } else {
                            self.solver.bv_mul(&a, &b)
                        };
                        self.check_math_envelope(path, &res, ty);
                        Ok(SymVal::Int { bv: res, ty })
                    }
                    "/" | "//" | "%" => {
                        let zero = self.solver.bv_const(0, ty.width);
                        let div_zero = self.solver.bv_eq(&b, &zero);
                        let bad_dz = self.solver.and(path, div_zero);
                        self.record_safety(bad_dz, "division or modulo by zero");

                        if ty.signed && !ty.math_unbounded && check_ovf {
                            let min_v = self.solver.bv_const(1u128 << (ty.width - 1), ty.width);
                            let neg1 = self.solver.bv_const_ones(ty.width);
                            let is_min = self.solver.bv_eq(&a, &min_v);
                            let is_m1 = self.solver.bv_eq(&b, &neg1);
                            let div_ovf = self.solver.and(is_min, is_m1);
                            let bad_ovf = self.solver.and(path, div_ovf);
                            self.record_safety(bad_ovf, "signed division MIN / -1 overflow");
                        }

                        if self.lang == SourceLang::Python && (*op == "//" || *op == "%") {
                            let (qt, rt) = self.solver.bv_sdiv_srem(&a, &b);
                            let r_nz = -self.solver.bv_eq(&rt, &zero);
                            let diff_sign = self.solver.xor(a.sign_bit(), b.sign_bit());
                            let adj = self.solver.and(r_nz, diff_sign);
                            let one = self.solver.bv_const(1, ty.width);
                            let q_adj = self.solver.bv_sub(&qt, &one);
                            let r_adj = self.solver.bv_add(&rt, &b);
                            let q_final = self.solver.bv_ite(adj, &q_adj, &qt);
                            let r_final = self.solver.bv_ite(adj, &r_adj, &rt);
                            let res = if *op == "//" { q_final } else { r_final };
                            self.check_math_envelope(path, &res, ty);
                            return Ok(SymVal::Int { bv: res, ty });
                        }
                        if self.lang == SourceLang::Python && *op == "/" {
                            return Err(String::from(
                                "Python float division '/' is outside integer Monty subset (use '//')",
                            ));
                        }
                        let (q, rem) = if ty.signed {
                            self.solver.bv_sdiv_srem(&a, &b)
                        } else {
                            self.solver.bv_udiv_urem(&a, &b)
                        };
                        let res = if *op == "%" { rem } else { q };
                        self.check_math_envelope(path, &res, ty);
                        Ok(SymVal::Int { bv: res, ty })
                    }
                    "&" => Ok(SymVal::Int {
                        bv: self.solver.bv_and(&a, &b),
                        ty,
                    }),
                    "|" => Ok(SymVal::Int {
                        bv: self.solver.bv_or(&a, &b),
                        ty,
                    }),
                    "^" => Ok(SymVal::Int {
                        bv: self.solver.bv_xor(&a, &b),
                        ty,
                    }),
                    "<<" => {
                        if !ty.math_unbounded
                            && matches!(
                                self.lang,
                                SourceLang::Rust
                                    | SourceLang::Zig
                                    | SourceLang::C
                                    | SourceLang::Cpp
                            )
                        {
                            if let SymVal::Int {
                                bv: ref sh_bv,
                                ty: sh_ty,
                            } = rv
                            {
                                let cmp_w = sh_bv.width().max(16);
                                let sh_ext = if sh_bv.width() < cmp_w {
                                    if sh_ty.signed {
                                        self.solver.bv_sign_extend(sh_bv, cmp_w - sh_bv.width())
                                    } else {
                                        self.solver.bv_zero_extend(sh_bv, cmp_w - sh_bv.width())
                                    }
                                } else {
                                    sh_bv.clone()
                                };
                                let w_const = self.solver.bv_const(ty.width as u128, cmp_w);
                                let ge_w = if sh_ty.signed {
                                    self.solver.bv_sle(&w_const, &sh_ext)
                                } else {
                                    self.solver.bv_ule(&w_const, &sh_ext)
                                };
                                let bad_sh = if sh_ty.signed {
                                    let z = self.solver.bv_const(0, cmp_w);
                                    let neg = self.solver.bv_slt(&sh_ext, &z);
                                    self.solver.or(neg, ge_w)
                                } else {
                                    ge_w
                                };
                                let bad = self.solver.and(path, bad_sh);
                                self.record_safety(bad, "shift count out of range");
                            }
                        }
                        let res = self.solver.bv_shl(&a, &b);
                        self.check_math_envelope(path, &res, ty);
                        Ok(SymVal::Int { bv: res, ty })
                    }
                    ">>" => {
                        if !ty.math_unbounded
                            && matches!(
                                self.lang,
                                SourceLang::Rust
                                    | SourceLang::Zig
                                    | SourceLang::C
                                    | SourceLang::Cpp
                            )
                        {
                            if let SymVal::Int {
                                bv: ref sh_bv,
                                ty: sh_ty,
                            } = rv
                            {
                                let cmp_w = sh_bv.width().max(16);
                                let sh_ext = if sh_bv.width() < cmp_w {
                                    if sh_ty.signed {
                                        self.solver.bv_sign_extend(sh_bv, cmp_w - sh_bv.width())
                                    } else {
                                        self.solver.bv_zero_extend(sh_bv, cmp_w - sh_bv.width())
                                    }
                                } else {
                                    sh_bv.clone()
                                };
                                let w_const = self.solver.bv_const(ty.width as u128, cmp_w);
                                let ge_w = if sh_ty.signed {
                                    self.solver.bv_sle(&w_const, &sh_ext)
                                } else {
                                    self.solver.bv_ule(&w_const, &sh_ext)
                                };
                                let bad_sh = if sh_ty.signed {
                                    let z = self.solver.bv_const(0, cmp_w);
                                    let neg = self.solver.bv_slt(&sh_ext, &z);
                                    self.solver.or(neg, ge_w)
                                } else {
                                    ge_w
                                };
                                let bad = self.solver.and(path, bad_sh);
                                self.record_safety(bad, "shift count out of range");
                            }
                        }
                        let res = if ty.signed {
                            self.solver.bv_ashr(&a, &b)
                        } else {
                            self.solver.bv_lshr(&a, &b)
                        };
                        Ok(SymVal::Int { bv: res, ty })
                    }
                    other => Err(format!("unsupported binary operator '{other}'")),
                }
            }
            SExpr::ArrayLit(elems) => {
                let mut out = Vec::with_capacity(elems.len());
                for e in elems {
                    out.push(self.eval_expr(e, env, path, hint, call_depth)?);
                }
                Ok(SymVal::Array(out))
            }
            SExpr::ArrayRepeat(init_e, len) => {
                let v = self.eval_expr(init_e, env, path, hint, call_depth)?;
                Ok(SymVal::Array(vec![v; *len]))
            }
            SExpr::ExplicitTrap(msg) => {
                let live = self.active_in(env, path);
                self.record_safety_classified(live, "ExplicitPanicOrAssert", msg);
                env.has_returned = self.solver.or(env.has_returned, live);
                Ok(SymVal::Uninit)
            }
            SExpr::Index { base, index } => {
                let arr_v = self.eval_expr(base, env, path, hint, call_depth)?;
                let (elems, dyn_len_opt) = match arr_v {
                    SymVal::Array(elems) => (elems, None),
                    SymVal::Slice { elems, len_bv } => (elems, Some(len_bv)),
                    _ => {
                        return Err(String::from(
                            "indexing requires a fixed-size array or bounded slice",
                        ));
                    }
                };
                if elems.is_empty() {
                    self.record_safety_classified(
                        path,
                        "IndexOutOfBounds",
                        "array/slice index out of bounds (empty)",
                    );
                    return Err(String::from("cannot index empty array"));
                }
                let idx_v = self.eval_expr(index, env, path, None, call_depth)?;
                let SymVal::Int {
                    bv: idx_bv,
                    ty: idx_ty,
                } = idx_v
                else {
                    return Err(String::from("array index must be an integer"));
                };
                let len_bv = match dyn_len_opt {
                    Some(lb) => {
                        if lb.width() == idx_bv.width() {
                            lb
                        } else if lb.width() < idx_bv.width() {
                            self.solver.bv_zero_extend(&lb, idx_bv.width() - lb.width())
                        } else {
                            self.solver.bv_extract(&lb, idx_bv.width() - 1, 0)
                        }
                    }
                    None => self.solver.bv_const(elems.len() as u128, idx_bv.width()),
                };
                let ge_len = if idx_ty.signed {
                    self.solver.bv_sle(&len_bv, &idx_bv)
                } else {
                    self.solver.bv_ule(&len_bv, &idx_bv)
                };
                let oob = if idx_ty.signed {
                    let zero = self.solver.bv_const(0, idx_bv.width());
                    let lt0 = self.solver.bv_slt(&idx_bv, &zero);
                    self.solver.or(lt0, ge_len)
                } else {
                    ge_len
                };
                let bad = self.solver.and(path, oob);
                self.record_safety_classified(
                    bad,
                    "IndexOutOfBounds",
                    "array/slice index out of bounds",
                );

                let mut acc = elems[0].clone();
                for (k, elem) in elems.iter().enumerate().skip(1) {
                    let k_bv = self.solver.bv_const(k as u128, idx_bv.width());
                    let is_k = self.solver.bv_eq(&idx_bv, &k_bv);
                    acc = self.mux_val(is_k, elem, &acc)?;
                }
                Ok(acc)
            }
            SExpr::Subslice {
                base,
                start,
                end,
                inclusive,
            } => {
                let arr_v = self.eval_expr(base, env, path, None, call_depth)?;
                let len_ty = match self.lang {
                    SourceLang::Python | SourceLang::TypeScript => SymType::MATH_INT,
                    _ => SymType::fixed(64, false),
                };
                let (elems, cur_len) = match arr_v {
                    SymVal::Array(elems) => {
                        let lb = self.solver.bv_const(elems.len() as u128, len_ty.width);
                        (elems, lb)
                    }
                    SymVal::Slice { elems, len_bv } => {
                        let lb = if len_bv.width() == len_ty.width {
                            len_bv
                        } else if len_bv.width() < len_ty.width {
                            self.solver
                                .bv_zero_extend(&len_bv, len_ty.width - len_bv.width())
                        } else {
                            self.solver.bv_extract(&len_bv, len_ty.width - 1, 0)
                        };
                        (elems, lb)
                    }
                    _ => return Err(String::from("subslicing requires array or slice")),
                };
                let start_bv = if let Some(se) = start {
                    let sv = self.eval_expr(se, env, path, Some(len_ty), call_depth)?;
                    let SymVal::Int { bv, ty } = sv else {
                        return Err(String::from("slice start must be integer"));
                    };
                    if ty.signed {
                        let z = self.solver.bv_const(0, bv.width());
                        let neg = self.solver.bv_slt(&bv, &z);
                        let bad = self.solver.and(path, neg);
                        self.record_safety_classified(
                            bad,
                            "IndexOutOfBounds",
                            "negative slice start index",
                        );
                    }
                    let SymVal::Int { bv: casted, .. } =
                        self.cast_val(&SymVal::Int { bv, ty }, len_ty)?
                    else {
                        unreachable!()
                    };
                    casted
                } else {
                    self.solver.bv_const(0, len_ty.width)
                };
                let end_bv = if let Some(ee) = end {
                    let ev = self.eval_expr(ee, env, path, Some(len_ty), call_depth)?;
                    let SymVal::Int { bv, ty } = ev else {
                        return Err(String::from("slice end must be integer"));
                    };
                    if ty.signed {
                        let z = self.solver.bv_const(0, bv.width());
                        let neg = self.solver.bv_slt(&bv, &z);
                        let bad = self.solver.and(path, neg);
                        self.record_safety_classified(
                            bad,
                            "IndexOutOfBounds",
                            "negative slice end index",
                        );
                    }
                    let SymVal::Int { bv: mut casted, .. } =
                        self.cast_val(&SymVal::Int { bv, ty }, len_ty)?
                    else {
                        unreachable!()
                    };
                    if *inclusive {
                        let one = self.solver.bv_const(1, len_ty.width);
                        casted = self.solver.bv_add(&casted, &one);
                    }
                    casted
                } else {
                    cur_len.clone()
                };
                let start_gt_end = if len_ty.signed {
                    self.solver.bv_slt(&end_bv, &start_bv)
                } else {
                    self.solver.bv_ult(&end_bv, &start_bv)
                };
                let end_gt_len = if len_ty.signed {
                    self.solver.bv_slt(&cur_len, &end_bv)
                } else {
                    self.solver.bv_ult(&cur_len, &end_bv)
                };
                let bad_range = self.solver.or(start_gt_end, end_gt_len);
                let bad_r = self.solver.and(path, bad_range);
                self.record_safety_classified(
                    bad_r,
                    "IndexOutOfBounds",
                    "slice range out of bounds",
                );
                let new_len = self.solver.bv_sub(&end_bv, &start_bv);
                let cap = elems.len();
                let mut new_elems = Vec::with_capacity(cap);
                for k in 0..cap {
                    let k_bv = self.solver.bv_const(k as u128, len_ty.width);
                    let src_idx = self.solver.bv_add(&start_bv, &k_bv);
                    let mut acc = elems[0].clone();
                    for (j, elem) in elems.iter().enumerate().skip(1) {
                        let j_bv = self.solver.bv_const(j as u128, len_ty.width);
                        let is_j = self.solver.bv_eq(&src_idx, &j_bv);
                        acc = self.mux_val(is_j, elem, &acc)?;
                    }
                    new_elems.push(acc);
                }
                Ok(SymVal::Slice {
                    elems: new_elems,
                    len_bv: new_len,
                })
            }
            SExpr::Match {
                scrutinee,
                arms,
                default_arm,
            } => {
                let scr_val = self.eval_expr(scrutinee, env, path, None, call_depth)?;
                let path = self.solver.and(path, -env.has_returned);
                let mut matched_so_far = LIT_FALSE;
                let mut arm_results: Vec<(i32, SymVal, ExecEnv)> = Vec::new();
                for (pats, arm_expr) in arms {
                    let mut arm_match = LIT_FALSE;
                    let mut arm_bind: Option<(String, SymVal)> = None;
                    for pat in pats {
                        let p_lit = self.match_single_pat(&scr_val, pat, &mut arm_bind)?;
                        arm_match = self.solver.or(arm_match, p_lit);
                    }
                    let arm_cond = self.solver.and(-matched_so_far, arm_match);
                    let arm_path = self.solver.and(path, arm_cond);
                    let mut a_env = env.clone();
                    let saved_bind = if let Some((ref bname, ref bval)) = arm_bind {
                        let prev = a_env.vars.insert(bname.clone(), bval.clone());
                        Some((bname.clone(), prev))
                    } else {
                        None
                    };
                    let val = self.eval_expr(arm_expr, &mut a_env, arm_path, hint, call_depth)?;
                    if let Some((bname, prev)) = saved_bind {
                        if let Some(old) = prev {
                            a_env.vars.insert(bname, old);
                        } else {
                            a_env.vars.remove(&bname);
                        }
                    }
                    arm_results.push((arm_cond, val, a_env));
                    matched_so_far = self.solver.or(matched_so_far, arm_match);
                }
                let rem_cond = -matched_so_far;
                let rem_path = self.solver.and(path, rem_cond);
                let (mut acc_val, mut acc_env) = if let Some(def_e) = default_arm {
                    let mut d_env = env.clone();
                    let dv = self.eval_expr(def_e, &mut d_env, rem_path, hint, call_depth)?;
                    (dv, d_env)
                } else {
                    self.record_safety(rem_path, "non-exhaustive match/switch expression");
                    if let Some((_, v, e)) = arm_results.pop() {
                        (v, e)
                    } else {
                        return Err(String::from("empty match/switch expression"));
                    }
                };
                for (arm_cond, val, a_env) in arm_results.into_iter().rev() {
                    acc_val = self.mux_val(arm_cond, &val, &acc_val)?;
                    acc_env = self.merge_envs(arm_cond, &a_env, &acc_env)?;
                }
                *env = acc_env;
                Ok(acc_val)
            }
            SExpr::FieldAccess { base, field } => {
                let bv = self.eval_expr(base, env, path, None, call_depth)?;
                match bv {
                    SymVal::Struct(fields) => fields
                        .get(field)
                        .cloned()
                        .ok_or_else(|| format!("unknown struct/tuple field '.{field}'")),
                    _ => Err(format!("field access '.{field}' on non-struct value")),
                }
            }
            SExpr::StructLit(fields) => {
                let mut map = BTreeMap::new();
                for (fname, fexpr) in fields {
                    let v = self.eval_expr(fexpr, env, path, None, call_depth)?;
                    map.insert(fname.clone(), v);
                }
                Ok(SymVal::Struct(map))
            }
            SExpr::TupleLit(elems) => {
                let mut map = BTreeMap::new();
                for (idx, e) in elems.iter().enumerate() {
                    let v = self.eval_expr(e, env, path, None, call_depth)?;
                    map.insert(idx.to_string(), v);
                }
                Ok(SymVal::Struct(map))
            }
            SExpr::MethodCall { recv, method, args } => {
                if let SExpr::Var(mod_name) = recv.as_ref() {
                    if !env.vars.contains_key(mod_name) {
                        let qual = format!("{mod_name}.{method}");
                        if self.fns.contains_key(&qual) {
                            return self.eval_expr(
                                &SExpr::Call {
                                    name: qual,
                                    args: args.clone(),
                                },
                                env,
                                path,
                                hint,
                                call_depth,
                            );
                        }
                    }
                }
                let rv = self.eval_expr(recv, env, path, hint, call_depth)?;
                let live = self.solver.and(path, -env.has_returned);
                if is_option_struct(&rv) || is_result_struct(&rv) {
                    let is_opt = is_option_struct(&rv);
                    let SymVal::Struct(fields) = rv else {
                        unreachable!()
                    };
                    let tag = match fields.get(if is_opt { "is_some" } else { "is_ok" }) {
                        Some(SymVal::Bool(b)) => *b,
                        _ => unreachable!(),
                    };
                    let payload = fields.get("value").cloned().unwrap_or(SymVal::Uninit);
                    return match (method.as_str(), args.len()) {
                        ("is_some", 0) if is_opt => Ok(SymVal::Bool(tag)),
                        ("is_none", 0) if is_opt => Ok(SymVal::Bool(-tag)),
                        ("is_ok", 0) if !is_opt => Ok(SymVal::Bool(tag)),
                        ("is_err", 0) if !is_opt => Ok(SymVal::Bool(-tag)),
                        ("unwrap" | "expect", 0) => {
                            let bad = self.solver.and(live, -tag);
                            self.record_safety_classified(
                                bad,
                                "UnwrapOnNoneOrErr",
                                if method == "expect" {
                                    "expect() called on None/Err"
                                } else {
                                    "unwrap() called on None/Err"
                                },
                            );
                            Ok(payload)
                        }
                        ("unwrap_or", 1) => {
                            let p_def = self.solver.and(live, -tag);
                            let def_v = self.eval_expr(&args[0], env, p_def, hint, call_depth)?;
                            self.mux_val(tag, &payload, &def_v)
                        }
                        ("unwrap_or_default", 0) => {
                            let z = zero_symval_like(self.solver, &payload);
                            self.mux_val(tag, &payload, &z)
                        }
                        ("ok", 0) if !is_opt => {
                            let mut m = BTreeMap::new();
                            m.insert(String::from("is_some"), SymVal::Bool(tag));
                            m.insert(String::from("value"), payload);
                            Ok(SymVal::Struct(m))
                        }
                        _ => Err(format!(
                            "unsupported Option/Result method '.{method}' with {} arg(s)",
                            args.len()
                        )),
                    };
                }
                if matches!(rv, SymVal::Array(_) | SymVal::Slice { .. }) {
                    let len_ty = match self.lang {
                        SourceLang::Python | SourceLang::TypeScript => SymType::MATH_INT,
                        _ => SymType::fixed(64, false),
                    };
                    let (elems, len_bv) = match rv {
                        SymVal::Array(elems) => {
                            let lb = self.solver.bv_const(elems.len() as u128, len_ty.width);
                            (elems, lb)
                        }
                        SymVal::Slice { elems, len_bv } => {
                            let lb = if len_bv.width() == len_ty.width {
                                len_bv
                            } else if len_bv.width() < len_ty.width {
                                self.solver
                                    .bv_zero_extend(&len_bv, len_ty.width - len_bv.width())
                            } else {
                                self.solver.bv_extract(&len_bv, len_ty.width - 1, 0)
                            };
                            (elems, lb)
                        }
                        _ => unreachable!(),
                    };
                    match (method.as_str(), args.len()) {
                        ("as_bytes", 0) => {
                            return Ok(SymVal::Slice { elems, len_bv });
                        }
                        ("len", 0) => {
                            return Ok(SymVal::Int {
                                bv: len_bv,
                                ty: len_ty,
                            })
                        }
                        ("is_empty", 0) => {
                            let z = self.solver.bv_const(0, len_bv.width());
                            return Ok(SymVal::Bool(self.solver.bv_eq(&len_bv, &z)));
                        }
                        ("first", 0) => {
                            if elems.is_empty() {
                                return Ok(make_option_none());
                            }
                            let z = self.solver.bv_const(0, len_bv.width());
                            let non_empty = -self.solver.bv_eq(&len_bv, &z);
                            let mut m = BTreeMap::new();
                            m.insert(String::from("is_some"), SymVal::Bool(non_empty));
                            m.insert(String::from("value"), elems[0].clone());
                            return Ok(SymVal::Struct(m));
                        }
                        ("last", 0) => {
                            if elems.is_empty() {
                                return Ok(make_option_none());
                            }
                            let z = self.solver.bv_const(0, len_bv.width());
                            let non_empty = -self.solver.bv_eq(&len_bv, &z);
                            let one = self.solver.bv_const(1, len_bv.width());
                            let last_idx = self.solver.bv_sub(&len_bv, &one);
                            let mut acc = elems[0].clone();
                            for (k, el) in elems.iter().enumerate().skip(1) {
                                let k_bv = self.solver.bv_const(k as u128, last_idx.width());
                                let is_k = self.solver.bv_eq(&last_idx, &k_bv);
                                acc = self.mux_val(is_k, el, &acc)?;
                            }
                            let mut m = BTreeMap::new();
                            m.insert(String::from("is_some"), SymVal::Bool(non_empty));
                            m.insert(String::from("value"), acc);
                            return Ok(SymVal::Struct(m));
                        }
                        ("get", 1) => {
                            if let SExpr::Range {
                                start,
                                end,
                                inclusive,
                            } = &args[0]
                            {
                                let start_bv = if let Some(se) = start {
                                    let sv =
                                        self.eval_expr(se, env, path, Some(len_ty), call_depth)?;
                                    let SymVal::Int { bv, ty } = sv else {
                                        return Err(String::from("slice range start must be int"));
                                    };
                                    let SymVal::Int { bv: casted, .. } =
                                        self.cast_val(&SymVal::Int { bv, ty }, len_ty)?
                                    else {
                                        unreachable!()
                                    };
                                    casted
                                } else {
                                    self.solver.bv_const(0, len_ty.width)
                                };
                                let mut inc_ok = LIT_TRUE;
                                let end_bv = if let Some(ee) = end {
                                    let ev =
                                        self.eval_expr(ee, env, path, Some(len_ty), call_depth)?;
                                    let SymVal::Int { bv, ty } = ev else {
                                        return Err(String::from("slice range end must be int"));
                                    };
                                    let SymVal::Int { bv: mut casted, .. } =
                                        self.cast_val(&SymVal::Int { bv, ty }, len_ty)?
                                    else {
                                        unreachable!()
                                    };
                                    if *inclusive {
                                        let max_v = self.solver.bv_const(
                                            if len_ty.width >= 64 {
                                                u64::MAX as u128
                                            } else {
                                                (1u128 << len_ty.width) - 1
                                            },
                                            len_ty.width,
                                        );
                                        let is_max = self.solver.bv_eq(&casted, &max_v);
                                        inc_ok = -is_max;
                                        let one = self.solver.bv_const(1, len_ty.width);
                                        casted = self.solver.bv_add(&casted, &one);
                                    }
                                    casted
                                } else {
                                    len_bv.clone()
                                };
                                let start_le_end = if len_ty.signed {
                                    self.solver.bv_sle(&start_bv, &end_bv)
                                } else {
                                    self.solver.bv_ule(&start_bv, &end_bv)
                                };
                                let end_le_len = if len_ty.signed {
                                    self.solver.bv_sle(&end_bv, &len_bv)
                                } else {
                                    self.solver.bv_ule(&end_bv, &len_bv)
                                };
                                let bounds_ok = self.solver.and(start_le_end, end_le_len);
                                let ok_lit = self.solver.and(inc_ok, bounds_ok);
                                let raw_len = self.solver.bv_sub(&end_bv, &start_bv);
                                let zero_len = self.solver.bv_const(0, len_ty.width);
                                let new_len = self.solver.bv_ite(ok_lit, &raw_len, &zero_len);
                                let cap = elems.len();
                                let mut new_elems = Vec::with_capacity(cap);
                                if cap > 0 {
                                    for k in 0..cap {
                                        let k_bv = self.solver.bv_const(k as u128, len_ty.width);
                                        let src_idx = self.solver.bv_add(&start_bv, &k_bv);
                                        let mut acc = elems[0].clone();
                                        for (j, elem) in elems.iter().enumerate().skip(1) {
                                            let j_bv =
                                                self.solver.bv_const(j as u128, len_ty.width);
                                            let is_j = self.solver.bv_eq(&src_idx, &j_bv);
                                            acc = self.mux_val(is_j, elem, &acc)?;
                                        }
                                        new_elems.push(acc);
                                    }
                                }
                                let mut m = BTreeMap::new();
                                m.insert(String::from("is_some"), SymVal::Bool(ok_lit));
                                m.insert(
                                    String::from("value"),
                                    SymVal::Slice {
                                        elems: new_elems,
                                        len_bv: new_len,
                                    },
                                );
                                return Ok(SymVal::Struct(m));
                            }
                            if elems.is_empty() {
                                return Ok(make_option_none());
                            }
                            let idx_v = self.eval_expr(&args[0], env, path, None, call_depth)?;
                            let SymVal::Int {
                                bv: idx_bv,
                                ty: idx_ty,
                            } = idx_v
                            else {
                                return Err(String::from("slice.get() index must be integer"));
                            };
                            let cmp_len = if len_bv.width() == idx_bv.width() {
                                len_bv
                            } else if len_bv.width() < idx_bv.width() {
                                self.solver
                                    .bv_zero_extend(&len_bv, idx_bv.width() - len_bv.width())
                            } else {
                                self.solver.bv_extract(&len_bv, idx_bv.width() - 1, 0)
                            };
                            let lt_len = if idx_ty.signed {
                                let z = self.solver.bv_const(0, idx_bv.width());
                                let ge0 = self.solver.bv_sle(&z, &idx_bv);
                                let lt = self.solver.bv_slt(&idx_bv, &cmp_len);
                                self.solver.and(ge0, lt)
                            } else {
                                self.solver.bv_ult(&idx_bv, &cmp_len)
                            };
                            let mut acc = elems[0].clone();
                            for (k, el) in elems.iter().enumerate().skip(1) {
                                let k_bv = self.solver.bv_const(k as u128, idx_bv.width());
                                let is_k = self.solver.bv_eq(&idx_bv, &k_bv);
                                acc = self.mux_val(is_k, el, &acc)?;
                            }
                            let mut m = BTreeMap::new();
                            m.insert(String::from("is_some"), SymVal::Bool(lt_len));
                            m.insert(String::from("value"), acc);
                            return Ok(SymVal::Struct(m));
                        }
                        ("to_ascii_lowercase" | "to_ascii_uppercase", 0) => {
                            let lower = method == "to_ascii_lowercase";
                            let mut out_elems = Vec::with_capacity(elems.len());
                            for el in elems {
                                let SymVal::Int { bv, ty } = el else {
                                    return Err(format!(
                                        "slice.{method}() requires u8 byte elements"
                                    ));
                                };
                                let lo_c = self.solver.bv_const(
                                    u128::from(if lower { b'A' } else { b'a' }),
                                    ty.width,
                                );
                                let hi_c = self.solver.bv_const(
                                    u128::from(if lower { b'Z' } else { b'z' }),
                                    ty.width,
                                );
                                let ge = self.solver.bv_ule(&lo_c, &bv);
                                let le = self.solver.bv_ule(&bv, &hi_c);
                                let in_r = self.solver.and(ge, le);
                                let d = self.solver.bv_const(32, ty.width);
                                let mapped = if lower {
                                    self.solver.bv_add(&bv, &d)
                                } else {
                                    self.solver.bv_sub(&bv, &d)
                                };
                                out_elems.push(SymVal::Int {
                                    bv: self.solver.bv_ite(in_r, &mapped, &bv),
                                    ty,
                                });
                            }
                            return Ok(SymVal::Slice {
                                elems: out_elems,
                                len_bv,
                            });
                        }
                        ("trim_start" | "trim_end" | "trim", 0) => {
                            let is_ws = |solver: &mut BvSolver, bv: &Bv| -> i32 {
                                let mut acc = LIT_FALSE;
                                for ws in [b' ', b'\t', b'\n', 0x0c, b'\r'] {
                                    let c = solver.bv_const(u128::from(ws), bv.width());
                                    let eq = solver.bv_eq(bv, &c);
                                    acc = solver.or(acc, eq);
                                }
                                acc
                            };
                            let cap = elems.len();
                            for el in &elems {
                                if !matches!(el, SymVal::Int { .. }) {
                                    return Err(format!("slice.{method}() requires byte slice"));
                                }
                            }
                            let mut cur_start = self.solver.bv_const(0, len_ty.width);
                            let mut cur_end = len_bv.clone();
                            let one = self.solver.bv_const(1, len_ty.width);
                            if method == "trim_start" || method == "trim" {
                                let mut still = LIT_TRUE;
                                for (k, el) in elems.iter().enumerate() {
                                    let SymVal::Int { bv, .. } = el else {
                                        unreachable!()
                                    };
                                    let k_bv = self.solver.bv_const(k as u128, len_ty.width);
                                    let in_b = self.solver.bv_ult(&k_bv, &cur_end);
                                    let ws = is_ws(self.solver, bv);
                                    let in_ws = self.solver.and(in_b, ws);
                                    let step = self.solver.and(still, in_ws);
                                    still = step;
                                    let next_s = self.solver.bv_add(&cur_start, &one);
                                    cur_start = self.solver.bv_ite(step, &next_s, &cur_start);
                                }
                            }
                            if method == "trim_end" || method == "trim" {
                                for _ in 0..cap {
                                    let non_empty = self.solver.bv_ult(&cur_start, &cur_end);
                                    let last_idx = self.solver.bv_sub(&cur_end, &one);
                                    let mut last_bv = match &elems[0] {
                                        SymVal::Int { bv, .. } => bv.clone(),
                                        _ => unreachable!(),
                                    };
                                    for (j, el) in elems.iter().enumerate().skip(1) {
                                        let SymVal::Int { bv, .. } = el else {
                                            unreachable!()
                                        };
                                        let j_bv = self.solver.bv_const(j as u128, len_ty.width);
                                        let is_j = self.solver.bv_eq(&last_idx, &j_bv);
                                        last_bv = self.solver.bv_ite(is_j, bv, &last_bv);
                                    }
                                    let ws = is_ws(self.solver, &last_bv);
                                    let step = self.solver.and(non_empty, ws);
                                    cur_end = self.solver.bv_ite(step, &last_idx, &cur_end);
                                }
                            }
                            let new_len = self.solver.bv_sub(&cur_end, &cur_start);
                            let mut new_elems = Vec::with_capacity(cap);
                            if cap > 0 {
                                for k in 0..cap {
                                    let k_bv = self.solver.bv_const(k as u128, len_ty.width);
                                    let src_idx = self.solver.bv_add(&cur_start, &k_bv);
                                    let mut acc = elems[0].clone();
                                    for (j, el) in elems.iter().enumerate().skip(1) {
                                        let j_bv = self.solver.bv_const(j as u128, len_ty.width);
                                        let is_j = self.solver.bv_eq(&src_idx, &j_bv);
                                        acc = self.mux_val(is_j, el, &acc)?;
                                    }
                                    new_elems.push(acc);
                                }
                            }
                            return Ok(SymVal::Slice {
                                elems: new_elems,
                                len_bv: new_len,
                            });
                        }
                        ("eq_ignore_ascii_case", 1) => {
                            let rhs_v = self.eval_expr(&args[0], env, path, None, call_depth)?;
                            let lower_slice =
                                |solver: &mut BvSolver, v: &SymVal| -> Result<SymVal, String> {
                                    let (els, lb) = match v {
                                        SymVal::Array(e) => {
                                            (e.as_slice(), solver.bv_const(e.len() as u128, 64))
                                        }
                                        SymVal::Slice {
                                            elems: e,
                                            len_bv: l,
                                        } => (e.as_slice(), l.clone()),
                                        _ => {
                                            return Err(String::from(
                                                "eq_ignore_ascii_case requires slice",
                                            ))
                                        }
                                    };
                                    let mut out = Vec::with_capacity(els.len());
                                    for el in els {
                                        let SymVal::Int { bv, ty } = el else {
                                            return Err(String::from(
                                                "eq_ignore_ascii_case requires u8",
                                            ));
                                        };
                                        let ca = solver.bv_const(u128::from(b'A'), ty.width);
                                        let cz = solver.bv_const(u128::from(b'Z'), ty.width);
                                        let ge_a = solver.bv_ule(&ca, bv);
                                        let le_z = solver.bv_ule(bv, &cz);
                                        let is_up = solver.and(ge_a, le_z);
                                        let d = solver.bv_const(32, ty.width);
                                        let lo = solver.bv_add(bv, &d);
                                        out.push(SymVal::Int {
                                            bv: solver.bv_ite(is_up, &lo, bv),
                                            ty: *ty,
                                        });
                                    }
                                    Ok(SymVal::Slice {
                                        elems: out,
                                        len_bv: lb,
                                    })
                                };
                            let l_lo = lower_slice(self.solver, &SymVal::Slice { elems, len_bv })?;
                            let r_lo = lower_slice(self.solver, &rhs_v)?;
                            return Ok(SymVal::Bool(self.eval_slice_eq(&l_lo, &r_lo)?));
                        }
                        ("starts_with" | "ends_with" | "strip_prefix" | "strip_suffix", 1) => {
                            let needle_v = self.eval_expr(&args[0], env, path, None, call_depth)?;
                            let (n_elems, n_len) = match needle_v {
                                SymVal::Array(e) => {
                                    let lb = self.solver.bv_const(e.len() as u128, len_ty.width);
                                    (e, lb)
                                }
                                SymVal::Slice {
                                    elems: e,
                                    len_bv: l,
                                } => {
                                    let lb = if l.width() == len_ty.width {
                                        l
                                    } else if l.width() < len_ty.width {
                                        self.solver.bv_zero_extend(&l, len_ty.width - l.width())
                                    } else {
                                        self.solver.bv_extract(&l, len_ty.width - 1, 0)
                                    };
                                    (e, lb)
                                }
                                _ => {
                                    return Err(format!(
                                        "slice.{method}() requires slice/string argument"
                                    ));
                                }
                            };
                            if n_elems.len() > elems.len() {
                                return Err(format!(
                                    "slice.{method}() needle length ({}) exceeds symbolic slice max_len ({})",
                                    n_elems.len(),
                                    elems.len()
                                ));
                            }
                            let is_prefix = method == "starts_with" || method == "strip_prefix";
                            let len_ok = self.solver.bv_ule(&n_len, &len_bv);
                            let mut matched = len_ok;
                            let base_off = if is_prefix {
                                self.solver.bv_const(0, len_ty.width)
                            } else {
                                self.solver.bv_sub(&len_bv, &n_len)
                            };
                            for (k, nel) in n_elems.iter().enumerate() {
                                let SymVal::Int { bv: nbv, .. } = nel else {
                                    return Err(format!("slice.{method}() requires scalar bytes"));
                                };
                                let k_bv = self.solver.bv_const(k as u128, len_ty.width);
                                let active_k = self.solver.bv_ult(&k_bv, &n_len);
                                let idx = self.solver.bv_add(&base_off, &k_bv);
                                let mut h_bv = match &elems[0] {
                                    SymVal::Int { bv, .. } => bv.clone(),
                                    _ => {
                                        return Err(format!(
                                            "slice.{method}() requires scalar bytes"
                                        ))
                                    }
                                };
                                for (j, hel) in elems.iter().enumerate().skip(1) {
                                    let SymVal::Int { bv, .. } = hel else {
                                        return Err(format!(
                                            "slice.{method}() requires scalar bytes"
                                        ));
                                    };
                                    let j_bv = self.solver.bv_const(j as u128, len_ty.width);
                                    let is_j = self.solver.bv_eq(&idx, &j_bv);
                                    h_bv = self.solver.bv_ite(is_j, bv, &h_bv);
                                }
                                let eq = self.solver.bv_eq(&h_bv, nbv);
                                let imp = self.solver.or(-active_k, eq);
                                matched = self.solver.and(matched, imp);
                            }
                            if method == "starts_with" || method == "ends_with" {
                                return Ok(SymVal::Bool(matched));
                            }
                            let rem_len = self.solver.bv_sub(&len_bv, &n_len);
                            let zero_l = self.solver.bv_const(0, len_ty.width);
                            let out_len = self.solver.bv_ite(matched, &rem_len, &zero_l);
                            let cap = elems.len();
                            let out_elems = if is_prefix && cap > 0 {
                                let mut shifted = Vec::with_capacity(cap);
                                for k in 0..cap {
                                    let k_bv = self.solver.bv_const(k as u128, len_ty.width);
                                    let src_idx = self.solver.bv_add(&n_len, &k_bv);
                                    let mut acc = elems[0].clone();
                                    for (j, el) in elems.iter().enumerate().skip(1) {
                                        let j_bv = self.solver.bv_const(j as u128, len_ty.width);
                                        let is_j = self.solver.bv_eq(&src_idx, &j_bv);
                                        acc = self.mux_val(is_j, el, &acc)?;
                                    }
                                    shifted.push(acc);
                                }
                                shifted
                            } else {
                                elems
                            };
                            let mut m = BTreeMap::new();
                            m.insert(String::from("is_some"), SymVal::Bool(matched));
                            m.insert(
                                String::from("value"),
                                SymVal::Slice {
                                    elems: out_elems,
                                    len_bv: out_len,
                                },
                            );
                            return Ok(SymVal::Struct(m));
                        }
                        _ => return Err(format!("unsupported array/slice method '.{method}'")),
                    }
                }
                // Struct method dispatch (`self.method(args)` / `val.method(args)`)
                if matches!(rv, SymVal::Struct(_)) {
                    if let Some(helper) = self.fns.get(method) {
                        if let Some(ref reason) = helper.unmodeled_reason {
                            return Err(reason.clone());
                        }
                        if helper.params.len() == args.len() + 1 {
                            if call_depth >= MAX_SOURCE_CALL_DEPTH {
                                return Err(format!(
                                    "method call depth limit ({MAX_SOURCE_CALL_DEPTH}) exceeded at '{method}'"
                                ));
                            }
                            let mut child_vars = BTreeMap::new();
                            child_vars.insert(helper.params[0].0.clone(), rv);
                            for ((pname, pty), arg_expr) in
                                helper.params.iter().skip(1).zip(args.iter())
                            {
                                let av = self.eval_expr(arg_expr, env, path, *pty, call_depth)?;
                                let bound = if let Some(t) = pty {
                                    self.cast_val(&av, *t)?
                                } else {
                                    av
                                };
                                child_vars.insert(pname.clone(), bound);
                            }
                            let mut child_env = ExecEnv {
                                vars: child_vars,
                                has_returned: LIT_FALSE,
                                has_broken: LIT_FALSE,
                                has_continued: LIT_FALSE,
                                ret_val: None,
                            };
                            self.active_calls.push(method.clone());
                            let body_res = self.exec_stmts(
                                &helper.body,
                                &mut child_env,
                                path,
                                helper.ret_type.or(hint),
                                call_depth + 1,
                            );
                            self.active_calls.pop();
                            body_res?;
                            // Propagate `&mut self` mutations back to caller receiver variable
                            if let SExpr::Var(recv_var) = recv.as_ref() {
                                if helper
                                    .param_specs
                                    .first()
                                    .and_then(|s| s.as_deref())
                                    .is_some_and(is_mutable_param_type)
                                {
                                    if let Some(updated_self) =
                                        child_env.vars.get(&helper.params[0].0)
                                    {
                                        if let Some(prev_self) = env.vars.get(recv_var).cloned() {
                                            let merged =
                                                self.mux_val(live, updated_self, &prev_self)?;
                                            env.vars.insert(recv_var.clone(), merged);
                                        }
                                    }
                                }
                            }
                            let ret = child_env.ret_val.ok_or_else(|| {
                                format!("method '{method}' did not return a value")
                            })?;
                            return if let Some(rt) = helper.ret_type {
                                self.cast_val(&ret, rt)
                            } else {
                                Ok(ret)
                            };
                        }
                    }
                }
                let SymVal::Int { bv: a, ty } = rv else {
                    return Err(format!("method '.{method}' requires integer receiver"));
                };
                // 0-argument integer methods
                if args.is_empty() {
                    return match method.as_str() {
                        "abs" => {
                            if !ty.signed {
                                return Ok(SymVal::Int { bv: a, ty });
                            }
                            if self
                                .lang
                                .checks_default_overflow(ty.signed, ty.math_unbounded)
                            {
                                let min_v = self.solver.bv_const(1u128 << (ty.width - 1), ty.width);
                                let is_min = self.solver.bv_eq(&a, &min_v);
                                let bad = self.solver.and(path, is_min);
                                self.record_safety_classified(
                                    bad,
                                    "ArithmeticOverflow",
                                    "signed abs() overflow on MIN",
                                );
                            }
                            let neg = self.solver.bv_neg(&a);
                            let res = self.solver.bv_ite(a.sign_bit(), &neg, &a);
                            Ok(SymVal::Int { bv: res, ty })
                        }
                        "unsigned_abs" => {
                            let out_ty = SymType::fixed(ty.width, false);
                            if !ty.signed {
                                return Ok(SymVal::Int { bv: a, ty: out_ty });
                            }
                            let neg = self.solver.bv_neg(&a);
                            let res = self.solver.bv_ite(a.sign_bit(), &neg, &a);
                            Ok(SymVal::Int {
                                bv: res,
                                ty: out_ty,
                            })
                        }
                        "is_power_of_two" => {
                            let z = self.solver.bv_const(0, ty.width);
                            let nz = -self.solver.bv_eq(&a, &z);
                            let one = self.solver.bv_const(1, ty.width);
                            let am1 = self.solver.bv_sub(&a, &one);
                            let masked = self.solver.bv_and(&a, &am1);
                            let eq0 = self.solver.bv_eq(&masked, &z);
                            Ok(SymVal::Bool(self.solver.and(nz, eq0)))
                        }
                        "count_ones" => {
                            let out_ty = SymType::fixed(32, false);
                            let mut sum = self.solver.bv_const(0, 32);
                            for &bit in &a.bits {
                                let mut bbits = vec![LIT_FALSE; 32];
                                bbits[0] = bit;
                                let term = Bv { bits: bbits };
                                sum = self.solver.bv_add(&sum, &term);
                            }
                            Ok(SymVal::Int {
                                bv: sum,
                                ty: out_ty,
                            })
                        }
                        "count_zeros" => {
                            let out_ty = SymType::fixed(32, false);
                            let mut sum = self.solver.bv_const(0, 32);
                            for &bit in &a.bits {
                                let mut bbits = vec![LIT_FALSE; 32];
                                bbits[0] = -bit;
                                let term = Bv { bits: bbits };
                                sum = self.solver.bv_add(&sum, &term);
                            }
                            Ok(SymVal::Int {
                                bv: sum,
                                ty: out_ty,
                            })
                        }
                        "leading_zeros" => {
                            let out_ty = SymType::fixed(32, false);
                            let mut acc = self.solver.bv_const(ty.width as u128, 32);
                            for (i, &bit) in a.bits.iter().enumerate().take(ty.width) {
                                let lz = self.solver.bv_const((ty.width - 1 - i) as u128, 32);
                                acc = self.solver.bv_ite(bit, &lz, &acc);
                            }
                            Ok(SymVal::Int {
                                bv: acc,
                                ty: out_ty,
                            })
                        }
                        "trailing_zeros" => {
                            let out_ty = SymType::fixed(32, false);
                            let mut acc = self.solver.bv_const(ty.width as u128, 32);
                            for i in (0..ty.width).rev() {
                                let bit = a.bits[i];
                                let tz = self.solver.bv_const(i as u128, 32);
                                acc = self.solver.bv_ite(bit, &tz, &acc);
                            }
                            Ok(SymVal::Int {
                                bv: acc,
                                ty: out_ty,
                            })
                        }
                        "swap_bytes" if ty.width.is_multiple_of(8) => {
                            let nbytes = ty.width / 8;
                            let mut bits = Vec::with_capacity(ty.width);
                            for b_idx in (0..nbytes).rev() {
                                bits.extend_from_slice(&a.bits[b_idx * 8..(b_idx + 1) * 8]);
                            }
                            Ok(SymVal::Int {
                                bv: Bv { bits },
                                ty,
                            })
                        }
                        "is_ascii" => {
                            let c127 = self.solver.bv_const(127, ty.width);
                            Ok(SymVal::Bool(self.solver.bv_ule(&a, &c127)))
                        }
                        "is_ascii_digit" => {
                            let c0 = self.solver.bv_const(u128::from(b'0'), ty.width);
                            let c9 = self.solver.bv_const(u128::from(b'9'), ty.width);
                            let ge = self.solver.bv_ule(&c0, &a);
                            let le = self.solver.bv_ule(&a, &c9);
                            Ok(SymVal::Bool(self.solver.and(ge, le)))
                        }
                        "is_ascii_lowercase" => {
                            let ca = self.solver.bv_const(u128::from(b'a'), ty.width);
                            let cz = self.solver.bv_const(u128::from(b'z'), ty.width);
                            let ge = self.solver.bv_ule(&ca, &a);
                            let le = self.solver.bv_ule(&a, &cz);
                            Ok(SymVal::Bool(self.solver.and(ge, le)))
                        }
                        "is_ascii_uppercase" => {
                            let ca = self.solver.bv_const(u128::from(b'A'), ty.width);
                            let cz = self.solver.bv_const(u128::from(b'Z'), ty.width);
                            let ge = self.solver.bv_ule(&ca, &a);
                            let le = self.solver.bv_ule(&a, &cz);
                            Ok(SymVal::Bool(self.solver.and(ge, le)))
                        }
                        "is_ascii_alphabetic" => {
                            let cla = self.solver.bv_const(u128::from(b'a'), ty.width);
                            let clz = self.solver.bv_const(u128::from(b'z'), ty.width);
                            let cua = self.solver.bv_const(u128::from(b'A'), ty.width);
                            let cuz = self.solver.bv_const(u128::from(b'Z'), ty.width);
                            let lo_ge = self.solver.bv_ule(&cla, &a);
                            let lo_le = self.solver.bv_ule(&a, &clz);
                            let is_lo = self.solver.and(lo_ge, lo_le);
                            let hi_ge = self.solver.bv_ule(&cua, &a);
                            let hi_le = self.solver.bv_ule(&a, &cuz);
                            let is_hi = self.solver.and(hi_ge, hi_le);
                            Ok(SymVal::Bool(self.solver.or(is_lo, is_hi)))
                        }
                        "is_ascii_alphanumeric" => {
                            let c0 = self.solver.bv_const(u128::from(b'0'), ty.width);
                            let c9 = self.solver.bv_const(u128::from(b'9'), ty.width);
                            let d_ge = self.solver.bv_ule(&c0, &a);
                            let d_le = self.solver.bv_ule(&a, &c9);
                            let is_d = self.solver.and(d_ge, d_le);
                            let cla = self.solver.bv_const(u128::from(b'a'), ty.width);
                            let clz = self.solver.bv_const(u128::from(b'z'), ty.width);
                            let lo_ge = self.solver.bv_ule(&cla, &a);
                            let lo_le = self.solver.bv_ule(&a, &clz);
                            let is_lo = self.solver.and(lo_ge, lo_le);
                            let cua = self.solver.bv_const(u128::from(b'A'), ty.width);
                            let cuz = self.solver.bv_const(u128::from(b'Z'), ty.width);
                            let hi_ge = self.solver.bv_ule(&cua, &a);
                            let hi_le = self.solver.bv_ule(&a, &cuz);
                            let is_hi = self.solver.and(hi_ge, hi_le);
                            let alpha = self.solver.or(is_lo, is_hi);
                            Ok(SymVal::Bool(self.solver.or(is_d, alpha)))
                        }
                        "is_ascii_hexdigit" => {
                            let c0 = self.solver.bv_const(u128::from(b'0'), ty.width);
                            let c9 = self.solver.bv_const(u128::from(b'9'), ty.width);
                            let d_ge = self.solver.bv_ule(&c0, &a);
                            let d_le = self.solver.bv_ule(&a, &c9);
                            let is_d = self.solver.and(d_ge, d_le);
                            let cla = self.solver.bv_const(u128::from(b'a'), ty.width);
                            let clf = self.solver.bv_const(u128::from(b'f'), ty.width);
                            let lo_ge = self.solver.bv_ule(&cla, &a);
                            let lo_le = self.solver.bv_ule(&a, &clf);
                            let is_lo = self.solver.and(lo_ge, lo_le);
                            let cua = self.solver.bv_const(u128::from(b'A'), ty.width);
                            let cuf = self.solver.bv_const(u128::from(b'F'), ty.width);
                            let hi_ge = self.solver.bv_ule(&cua, &a);
                            let hi_le = self.solver.bv_ule(&a, &cuf);
                            let is_hi = self.solver.and(hi_ge, hi_le);
                            let hex_a = self.solver.or(is_lo, is_hi);
                            Ok(SymVal::Bool(self.solver.or(is_d, hex_a)))
                        }
                        "is_ascii_whitespace" => {
                            let mut acc = LIT_FALSE;
                            for ws in [b' ', b'\t', b'\n', 0x0c, b'\r'] {
                                let c = self.solver.bv_const(u128::from(ws), ty.width);
                                let eq = self.solver.bv_eq(&a, &c);
                                acc = self.solver.or(acc, eq);
                            }
                            Ok(SymVal::Bool(acc))
                        }
                        "to_ascii_lowercase" => {
                            let cua = self.solver.bv_const(u128::from(b'A'), ty.width);
                            let cuz = self.solver.bv_const(u128::from(b'Z'), ty.width);
                            let ge = self.solver.bv_ule(&cua, &a);
                            let le = self.solver.bv_ule(&a, &cuz);
                            let is_up = self.solver.and(ge, le);
                            let delta = self.solver.bv_const(32, ty.width);
                            let lowered = self.solver.bv_add(&a, &delta);
                            Ok(SymVal::Int {
                                bv: self.solver.bv_ite(is_up, &lowered, &a),
                                ty,
                            })
                        }
                        "to_ascii_uppercase" => {
                            let cla = self.solver.bv_const(u128::from(b'a'), ty.width);
                            let clz = self.solver.bv_const(u128::from(b'z'), ty.width);
                            let ge = self.solver.bv_ule(&cla, &a);
                            let le = self.solver.bv_ule(&a, &clz);
                            let is_lo = self.solver.and(ge, le);
                            let delta = self.solver.bv_const(32, ty.width);
                            let uppered = self.solver.bv_sub(&a, &delta);
                            Ok(SymVal::Int {
                                bv: self.solver.bv_ite(is_lo, &uppered, &a),
                                ty,
                            })
                        }
                        "to_le_bytes" | "to_be_bytes" => {
                            if ty.width % 8 != 0 || ty.math_unbounded {
                                return Err(format!("method '.{method}' requires fixed integer"));
                            }
                            let nbytes = ty.width / 8;
                            let u8_ty = SymType::fixed(8, false);
                            let mut out = Vec::with_capacity(nbytes);
                            if method == "to_le_bytes" {
                                for b in 0..nbytes {
                                    out.push(SymVal::Int {
                                        bv: Bv {
                                            bits: a.bits[b * 8..(b + 1) * 8].to_vec(),
                                        },
                                        ty: u8_ty,
                                    });
                                }
                            } else {
                                for b in (0..nbytes).rev() {
                                    out.push(SymVal::Int {
                                        bv: Bv {
                                            bits: a.bits[b * 8..(b + 1) * 8].to_vec(),
                                        },
                                        ty: u8_ty,
                                    });
                                }
                            }
                            Ok(SymVal::Array(out))
                        }
                        other => Err(format!("unsupported 0-arg method '.{other}'")),
                    };
                }
                // 2-argument integer method: `clamp(lo, hi)`
                if args.len() == 2 && method == "clamp" {
                    let lo_v = self.eval_expr(&args[0], env, path, Some(ty), call_depth)?;
                    let hi_v = self.eval_expr(&args[1], env, path, Some(ty), call_depth)?;
                    let (a2, lo2, ty2) =
                        self.unify_int_pair(&SymVal::Int { bv: a, ty }, &lo_v, Some(ty))?;
                    let (_, hi2, _) = self.unify_int_pair(
                        &SymVal::Int {
                            bv: a2.clone(),
                            ty: ty2,
                        },
                        &hi_v,
                        Some(ty2),
                    )?;
                    let bad_bounds = if ty2.signed {
                        self.solver.bv_slt(&hi2, &lo2)
                    } else {
                        self.solver.bv_ult(&hi2, &lo2)
                    };
                    let bad = self.solver.and(path, bad_bounds);
                    self.record_safety_classified(
                        bad,
                        "ExplicitPanicOrAssert",
                        "clamp() called with min > max",
                    );
                    let lt_lo = if ty2.signed {
                        self.solver.bv_slt(&a2, &lo2)
                    } else {
                        self.solver.bv_ult(&a2, &lo2)
                    };
                    let gt_hi = if ty2.signed {
                        self.solver.bv_slt(&hi2, &a2)
                    } else {
                        self.solver.bv_ult(&hi2, &a2)
                    };
                    let c1 = self.solver.bv_ite(lt_lo, &lo2, &a2);
                    let c2 = self.solver.bv_ite(gt_hi, &hi2, &c1);
                    return Ok(SymVal::Int { bv: c2, ty: ty2 });
                }
                if args.len() != 1 {
                    return Err(format!(
                        "unsupported method '.{method}' arity {}",
                        args.len()
                    ));
                }
                let av = self.eval_expr(&args[0], env, path, Some(ty), call_depth)?;
                // Shift / rotate methods accept u32 shift amount on any integer width
                if matches!(
                    method.as_str(),
                    "wrapping_shl"
                        | "wrapping_shr"
                        | "checked_shl"
                        | "checked_shr"
                        | "rotate_left"
                        | "rotate_right"
                ) {
                    let SymVal::Int { bv: sh_raw, .. } = av else {
                        return Err(format!("method '.{method}' requires integer shift amount"));
                    };
                    let sh_w = if sh_raw.width() == ty.width {
                        sh_raw.clone()
                    } else if sh_raw.width() < ty.width {
                        self.solver
                            .bv_zero_extend(&sh_raw, ty.width - sh_raw.width())
                    } else {
                        self.solver.bv_extract(&sh_raw, ty.width - 1, 0)
                    };
                    let mask_bv = self.solver.bv_const((ty.width - 1) as u128, ty.width);
                    let sh_mod = self.solver.bv_and(&sh_w, &mask_bv);
                    return match method.as_str() {
                        "wrapping_shl" => Ok(SymVal::Int {
                            bv: self.solver.bv_shl(&a, &sh_mod),
                            ty,
                        }),
                        "wrapping_shr" => {
                            let res = if ty.signed {
                                self.solver.bv_ashr(&a, &sh_mod)
                            } else {
                                self.solver.bv_lshr(&a, &sh_mod)
                            };
                            Ok(SymVal::Int { bv: res, ty })
                        }
                        "checked_shl" | "checked_shr" => {
                            let cmp_w = sh_raw.width().max(16);
                            let sh_cmp = if sh_raw.width() < cmp_w {
                                self.solver.bv_zero_extend(&sh_raw, cmp_w - sh_raw.width())
                            } else {
                                sh_raw
                            };
                            let w_const = self.solver.bv_const(ty.width as u128, cmp_w);
                            let ok_lit = self.solver.bv_ult(&sh_cmp, &w_const);
                            let res = if method == "checked_shl" {
                                self.solver.bv_shl(&a, &sh_mod)
                            } else if ty.signed {
                                self.solver.bv_ashr(&a, &sh_mod)
                            } else {
                                self.solver.bv_lshr(&a, &sh_mod)
                            };
                            let mut m = BTreeMap::new();
                            m.insert(String::from("is_some"), SymVal::Bool(ok_lit));
                            m.insert(String::from("value"), SymVal::Int { bv: res, ty });
                            Ok(SymVal::Struct(m))
                        }
                        "rotate_left" => {
                            let w_bv = self.solver.bv_const(ty.width as u128, ty.width);
                            let rem = self.solver.bv_sub(&w_bv, &sh_mod);
                            let lo = self.solver.bv_shl(&a, &sh_mod);
                            let hi = self.solver.bv_lshr(&a, &rem);
                            let z = self.solver.bv_const(0, ty.width);
                            let is_z = self.solver.bv_eq(&sh_mod, &z);
                            let rot = self.solver.bv_or(&lo, &hi);
                            Ok(SymVal::Int {
                                bv: self.solver.bv_ite(is_z, &a, &rot),
                                ty,
                            })
                        }
                        "rotate_right" => {
                            let w_bv = self.solver.bv_const(ty.width as u128, ty.width);
                            let rem = self.solver.bv_sub(&w_bv, &sh_mod);
                            let lo = self.solver.bv_lshr(&a, &sh_mod);
                            let hi = self.solver.bv_shl(&a, &rem);
                            let z = self.solver.bv_const(0, ty.width);
                            let is_z = self.solver.bv_eq(&sh_mod, &z);
                            let rot = self.solver.bv_or(&lo, &hi);
                            Ok(SymVal::Int {
                                bv: self.solver.bv_ite(is_z, &a, &rot),
                                ty,
                            })
                        }
                        _ => unreachable!(),
                    };
                }
                let (a2, b2, ty2) =
                    self.unify_int_pair(&SymVal::Int { bv: a, ty }, &av, Some(ty))?;
                match method.as_str() {
                    "wrapping_add" => Ok(SymVal::Int {
                        bv: self.solver.bv_add(&a2, &b2),
                        ty: ty2,
                    }),
                    "wrapping_sub" => Ok(SymVal::Int {
                        bv: self.solver.bv_sub(&a2, &b2),
                        ty: ty2,
                    }),
                    "wrapping_mul" => Ok(SymVal::Int {
                        bv: self.solver.bv_mul(&a2, &b2),
                        ty: ty2,
                    }),
                    "wrapping_div" | "wrapping_rem" => {
                        let z = self.solver.bv_const(0, ty2.width);
                        let dz = self.solver.bv_eq(&b2, &z);
                        let bad = self.solver.and(path, dz);
                        self.record_safety_classified(
                            bad,
                            "DivisionByZero",
                            "division/remainder by zero",
                        );
                        let (q, r) = if ty2.signed {
                            self.solver.bv_sdiv_srem(&a2, &b2)
                        } else {
                            self.solver.bv_udiv_urem(&a2, &b2)
                        };
                        Ok(SymVal::Int {
                            bv: if method == "wrapping_div" { q } else { r },
                            ty: ty2,
                        })
                    }
                    "checked_add" | "overflowing_add" => {
                        let sum = self.solver.bv_add(&a2, &b2);
                        let ovf = if ty2.signed {
                            let same_s = self.solver.iff(a2.sign_bit(), b2.sign_bit());
                            let diff_r = self.solver.xor(a2.sign_bit(), sum.sign_bit());
                            self.solver.and(same_s, diff_r)
                        } else {
                            self.solver.bv_ult(&sum, &a2)
                        };
                        let mut m = BTreeMap::new();
                        if method == "checked_add" {
                            m.insert(String::from("is_some"), SymVal::Bool(-ovf));
                            m.insert(String::from("value"), SymVal::Int { bv: sum, ty: ty2 });
                        } else {
                            m.insert(String::from("0"), SymVal::Int { bv: sum, ty: ty2 });
                            m.insert(String::from("1"), SymVal::Bool(ovf));
                        }
                        Ok(SymVal::Struct(m))
                    }
                    "checked_sub" | "overflowing_sub" => {
                        let diff = self.solver.bv_sub(&a2, &b2);
                        let ovf = if ty2.signed {
                            let diff_s = self.solver.xor(a2.sign_bit(), b2.sign_bit());
                            let diff_r = self.solver.xor(a2.sign_bit(), diff.sign_bit());
                            self.solver.and(diff_s, diff_r)
                        } else {
                            self.solver.bv_ult(&a2, &b2)
                        };
                        let mut m = BTreeMap::new();
                        if method == "checked_sub" {
                            m.insert(String::from("is_some"), SymVal::Bool(-ovf));
                            m.insert(String::from("value"), SymVal::Int { bv: diff, ty: ty2 });
                        } else {
                            m.insert(String::from("0"), SymVal::Int { bv: diff, ty: ty2 });
                            m.insert(String::from("1"), SymVal::Bool(ovf));
                        }
                        Ok(SymVal::Struct(m))
                    }
                    "checked_mul" | "overflowing_mul" => {
                        let (prod, ovf) = self.checked_mul(&a2, &b2, ty2.signed);
                        let mut m = BTreeMap::new();
                        if method == "checked_mul" {
                            m.insert(String::from("is_some"), SymVal::Bool(-ovf));
                            m.insert(String::from("value"), SymVal::Int { bv: prod, ty: ty2 });
                        } else {
                            m.insert(String::from("0"), SymVal::Int { bv: prod, ty: ty2 });
                            m.insert(String::from("1"), SymVal::Bool(ovf));
                        }
                        Ok(SymVal::Struct(m))
                    }
                    "checked_div" | "checked_rem" => {
                        let z = self.solver.bv_const(0, ty2.width);
                        let dz = self.solver.bv_eq(&b2, &z);
                        let bad = if ty2.signed {
                            let min_v = self.solver.bv_const(1u128 << (ty2.width - 1), ty2.width);
                            let neg1 = self.solver.bv_const_ones(ty2.width);
                            let is_min = self.solver.bv_eq(&a2, &min_v);
                            let is_m1 = self.solver.bv_eq(&b2, &neg1);
                            let ovf = self.solver.and(is_min, is_m1);
                            self.solver.or(dz, ovf)
                        } else {
                            dz
                        };
                        let (q, r) = if ty2.signed {
                            self.solver.bv_sdiv_srem(&a2, &b2)
                        } else {
                            self.solver.bv_udiv_urem(&a2, &b2)
                        };
                        let mut m = BTreeMap::new();
                        m.insert(String::from("is_some"), SymVal::Bool(-bad));
                        m.insert(
                            String::from("value"),
                            SymVal::Int {
                                bv: if method == "checked_div" { q } else { r },
                                ty: ty2,
                            },
                        );
                        Ok(SymVal::Struct(m))
                    }
                    "saturating_mul" => {
                        let (prod, ovf) = self.checked_mul(&a2, &b2, ty2.signed);
                        let sat = if ty2.signed {
                            let neg_res = self.solver.xor(a2.sign_bit(), b2.sign_bit());
                            let max_s = self
                                .solver
                                .bv_const((1u128 << (ty2.width - 1)) - 1, ty2.width);
                            let min_s = self.solver.bv_const(1u128 << (ty2.width - 1), ty2.width);
                            self.solver.bv_ite(neg_res, &min_s, &max_s)
                        } else {
                            self.solver.bv_const_ones(ty2.width)
                        };
                        Ok(SymVal::Int {
                            bv: self.solver.bv_ite(ovf, &sat, &prod),
                            ty: ty2,
                        })
                    }
                    "saturating_add" => {
                        let sum = self.solver.bv_add(&a2, &b2);
                        let res = if ty2.signed {
                            let same_s = self.solver.iff(a2.sign_bit(), b2.sign_bit());
                            let diff_r = self.solver.xor(a2.sign_bit(), sum.sign_bit());
                            let ovf = self.solver.and(same_s, diff_r);
                            let max_s = self
                                .solver
                                .bv_const((1u128 << (ty2.width - 1)) - 1, ty2.width);
                            let min_s = self.solver.bv_const(1u128 << (ty2.width - 1), ty2.width);
                            let sat = self.solver.bv_ite(a2.sign_bit(), &min_s, &max_s);
                            self.solver.bv_ite(ovf, &sat, &sum)
                        } else {
                            let ovf = self.solver.bv_ult(&sum, &a2);
                            let ones = self.solver.bv_const_ones(ty2.width);
                            self.solver.bv_ite(ovf, &ones, &sum)
                        };
                        Ok(SymVal::Int { bv: res, ty: ty2 })
                    }
                    "saturating_sub" => {
                        let diff = self.solver.bv_sub(&a2, &b2);
                        let res = if ty2.signed {
                            let diff_s = self.solver.xor(a2.sign_bit(), b2.sign_bit());
                            let diff_r = self.solver.xor(a2.sign_bit(), diff.sign_bit());
                            let ovf = self.solver.and(diff_s, diff_r);
                            let max_s = self
                                .solver
                                .bv_const((1u128 << (ty2.width - 1)) - 1, ty2.width);
                            let min_s = self.solver.bv_const(1u128 << (ty2.width - 1), ty2.width);
                            let sat = self.solver.bv_ite(a2.sign_bit(), &min_s, &max_s);
                            self.solver.bv_ite(ovf, &sat, &diff)
                        } else {
                            let under = self.solver.bv_ult(&a2, &b2);
                            let zero = self.solver.bv_const(0, ty2.width);
                            self.solver.bv_ite(under, &zero, &diff)
                        };
                        Ok(SymVal::Int { bv: res, ty: ty2 })
                    }
                    "min" => {
                        let lt = if ty2.signed {
                            self.solver.bv_slt(&a2, &b2)
                        } else {
                            self.solver.bv_ult(&a2, &b2)
                        };
                        Ok(SymVal::Int {
                            bv: self.solver.bv_ite(lt, &a2, &b2),
                            ty: ty2,
                        })
                    }
                    "max" => {
                        let gt = if ty2.signed {
                            self.solver.bv_slt(&b2, &a2)
                        } else {
                            self.solver.bv_ult(&b2, &a2)
                        };
                        Ok(SymVal::Int {
                            bv: self.solver.bv_ite(gt, &a2, &b2),
                            ty: ty2,
                        })
                    }
                    "abs_diff" => {
                        let lt = if ty2.signed {
                            self.solver.bv_slt(&a2, &b2)
                        } else {
                            self.solver.bv_ult(&a2, &b2)
                        };
                        let d1 = self.solver.bv_sub(&b2, &a2);
                        let d2 = self.solver.bv_sub(&a2, &b2);
                        let out_ty = SymType::fixed(ty2.width, false);
                        Ok(SymVal::Int {
                            bv: self.solver.bv_ite(lt, &d1, &d2),
                            ty: out_ty,
                        })
                    }
                    other => Err(format!("unsupported method '.{other}' in source_qfbv")),
                }
            }
            SExpr::Call { name, args } => {
                match (name.as_str(), args.len()) {
                    ("Some" | "Option::Some", 1) => {
                        let inner = self.eval_expr(&args[0], env, path, None, call_depth)?;
                        return Ok(make_option_some(inner));
                    }
                    ("Ok" | "Result::Ok", 1) => {
                        let inner = self.eval_expr(&args[0], env, path, None, call_depth)?;
                        return Ok(make_result_ok(inner));
                    }
                    ("Err" | "Result::Err", 1) => {
                        let inner = self.eval_expr(&args[0], env, path, None, call_depth)?;
                        return Ok(make_result_err(inner));
                    }
                    ("min", 2) => {
                        let a = self.eval_expr(&args[0], env, path, hint, call_depth)?;
                        let b = self.eval_expr(&args[1], env, path, Some(a.ty()), call_depth)?;
                        let (a2, b2, ty) = self.unify_int_pair(&a, &b, hint)?;
                        let lt = if ty.signed {
                            self.solver.bv_slt(&a2, &b2)
                        } else {
                            self.solver.bv_ult(&a2, &b2)
                        };
                        return Ok(SymVal::Int {
                            bv: self.solver.bv_ite(lt, &a2, &b2),
                            ty,
                        });
                    }
                    ("max", 2) => {
                        let a = self.eval_expr(&args[0], env, path, hint, call_depth)?;
                        let b = self.eval_expr(&args[1], env, path, Some(a.ty()), call_depth)?;
                        let (a2, b2, ty) = self.unify_int_pair(&a, &b, hint)?;
                        let gt = if ty.signed {
                            self.solver.bv_slt(&b2, &a2)
                        } else {
                            self.solver.bv_ult(&b2, &a2)
                        };
                        return Ok(SymVal::Int {
                            bv: self.solver.bv_ite(gt, &a2, &b2),
                            ty,
                        });
                    }
                    ("abs", 1) => {
                        let a = self.eval_expr(&args[0], env, path, hint, call_depth)?;
                        let SymVal::Int { bv, ty } = a else {
                            return Err(String::from("abs() requires integer argument"));
                        };
                        if !ty.signed {
                            return Ok(SymVal::Int { bv, ty });
                        }
                        let neg = self.solver.bv_neg(&bv);
                        let res = self.solver.bv_ite(bv.sign_bit(), &neg, &bv);
                        self.check_math_envelope(path, &res, ty);
                        return Ok(SymVal::Int { bv: res, ty });
                    }
                    ("len", 1) => {
                        let a = self.eval_expr(&args[0], env, path, hint, call_depth)?;
                        let len_ty = match self.lang {
                            SourceLang::Python | SourceLang::TypeScript => SymType::MATH_INT,
                            _ => SymType::fixed(64, false),
                        };
                        return match a {
                            SymVal::Array(elems) => Ok(SymVal::Int {
                                bv: self.solver.bv_const(elems.len() as u128, len_ty.width),
                                ty: len_ty,
                            }),
                            SymVal::Slice { len_bv, .. } => {
                                let lb = if len_bv.width() == len_ty.width {
                                    len_bv
                                } else if len_bv.width() < len_ty.width {
                                    self.solver
                                        .bv_zero_extend(&len_bv, len_ty.width - len_bv.width())
                                } else {
                                    self.solver.bv_extract(&len_bv, len_ty.width - 1, 0)
                                };
                                Ok(SymVal::Int { bv: lb, ty: len_ty })
                            }
                            _ => Err(String::from("len() requires array or slice")),
                        };
                    }
                    (
                        "u16::from_le_bytes" | "u16::from_be_bytes" | "u32::from_le_bytes"
                        | "u32::from_be_bytes" | "u64::from_le_bytes" | "u64::from_be_bytes"
                        | "i16::from_le_bytes" | "i16::from_be_bytes" | "i32::from_le_bytes"
                        | "i32::from_be_bytes" | "i64::from_le_bytes" | "i64::from_be_bytes",
                        1,
                    ) => {
                        let (ty_name, m_name) = name.split_once("::").unwrap();
                        let target_ty = SymType::parse(ty_name, self.lang)
                            .ok_or_else(|| format!("unsupported endian target '{ty_name}'"))?;
                        let need = target_ty.width / 8;
                        let av = self.eval_expr(&args[0], env, path, None, call_depth)?;
                        let elems = match av {
                            SymVal::Array(e) if e.len() == need => e,
                            _ => {
                                return Err(format!("{name}() requires fixed [u8; {need}] array"));
                            }
                        };
                        let is_le = m_name == "from_le_bytes";
                        let mut bits = Vec::with_capacity(target_ty.width);
                        if is_le {
                            for el in &elems {
                                let SymVal::Int { bv, .. } = el else {
                                    return Err(format!("{name}() requires u8 elements"));
                                };
                                if bv.width() < 8 {
                                    return Err(format!("{name}() requires 8-bit bytes"));
                                }
                                bits.extend_from_slice(&bv.bits[..8]);
                            }
                        } else {
                            for el in elems.iter().rev() {
                                let SymVal::Int { bv, .. } = el else {
                                    return Err(format!("{name}() requires u8 elements"));
                                };
                                if bv.width() < 8 {
                                    return Err(format!("{name}() requires 8-bit bytes"));
                                }
                                bits.extend_from_slice(&bv.bits[..8]);
                            }
                        }
                        return Ok(SymVal::Int {
                            bv: Bv { bits },
                            ty: target_ty,
                        });
                    }
                    (
                        "u8::try_from" | "u16::try_from" | "u32::try_from" | "u64::try_from"
                        | "usize::try_from" | "i8::try_from" | "i16::try_from" | "i32::try_from"
                        | "i64::try_from" | "isize::try_from",
                        1,
                    ) => {
                        let target_name = name.split("::").next().unwrap_or("u64");
                        let target_ty =
                            SymType::parse(target_name, self.lang).ok_or_else(|| {
                                format!("unsupported try_from target '{target_name}'")
                            })?;
                        let av = self.eval_expr(&args[0], env, path, None, call_depth)?;
                        let SymVal::Int { bv, ty } = av else {
                            return Err(format!("{name}() requires integer"));
                        };
                        let (lo_b, hi_b) = type_bounds(&target_name.to_ascii_lowercase())
                            .ok_or_else(|| format!("no bounds for '{target_name}'"))?;
                        let w = bv.width().max(target_ty.width) + 2;
                        let wide_v = if ty.signed {
                            self.solver.bv_sign_extend(&bv, w - bv.width())
                        } else {
                            self.solver.bv_zero_extend(&bv, w - bv.width())
                        };
                        let lo_c = self.solver.bv_const_i128(lo_b, w);
                        let hi_c = self.solver.bv_const_i128(hi_b, w);
                        let ge = self.solver.bv_sle(&lo_c, &wide_v);
                        let le = self.solver.bv_sle(&wide_v, &hi_c);
                        let fits = self.solver.and(ge, le);
                        let casted = self.cast_val(&SymVal::Int { bv, ty }, target_ty)?;
                        let mut m = BTreeMap::new();
                        m.insert(String::from("is_ok"), SymVal::Bool(fits));
                        m.insert(String::from("value"), casted);
                        m.insert(
                            String::from("err"),
                            SymVal::Int {
                                bv: self.solver.bv_const(1, 8),
                                ty: SymType::fixed(8, false),
                            },
                        );
                        return Ok(SymVal::Struct(m));
                    }
                    (
                        "u8::from" | "u16::from" | "u32::from" | "u64::from" | "usize::from"
                        | "i16::from" | "i32::from" | "i64::from" | "isize::from",
                        1,
                    ) => {
                        let target_name = name.split("::").next().unwrap_or("u64");
                        let target_ty = SymType::parse(target_name, self.lang)
                            .ok_or_else(|| format!("unsupported target type '{target_name}'"))?;
                        let av = self.eval_expr(&args[0], env, path, None, call_depth)?;
                        match av {
                            SymVal::Bool(b) => {
                                let mut bits = vec![LIT_FALSE; target_ty.width];
                                bits[0] = b;
                                return Ok(SymVal::Int {
                                    bv: Bv { bits },
                                    ty: target_ty,
                                });
                            }
                            SymVal::Int { bv, ty } => {
                                if ty.width > target_ty.width || (ty.signed && !target_ty.signed) {
                                    return Err(format!("lossy or invalid conversion {name}(...)"));
                                }
                                return self.cast_val(&SymVal::Int { bv, ty }, target_ty);
                            }
                            _ => return Err(format!("{name}() requires bool or scalar integer")),
                        }
                    }
                    ("@min", 2) => {
                        let a = self.eval_expr(&args[0], env, path, hint, call_depth)?;
                        let b = self.eval_expr(&args[1], env, path, Some(a.ty()), call_depth)?;
                        let (a2, b2, ty) = self.unify_int_pair(&a, &b, hint)?;
                        let lt = if ty.signed {
                            self.solver.bv_slt(&a2, &b2)
                        } else {
                            self.solver.bv_ult(&a2, &b2)
                        };
                        return Ok(SymVal::Int {
                            bv: self.solver.bv_ite(lt, &a2, &b2),
                            ty,
                        });
                    }
                    ("@max", 2) => {
                        let a = self.eval_expr(&args[0], env, path, hint, call_depth)?;
                        let b = self.eval_expr(&args[1], env, path, Some(a.ty()), call_depth)?;
                        let (a2, b2, ty) = self.unify_int_pair(&a, &b, hint)?;
                        let gt = if ty.signed {
                            self.solver.bv_slt(&b2, &a2)
                        } else {
                            self.solver.bv_ult(&b2, &a2)
                        };
                        return Ok(SymVal::Int {
                            bv: self.solver.bv_ite(gt, &a2, &b2),
                            ty,
                        });
                    }
                    ("@abs", 1) => {
                        let a = self.eval_expr(&args[0], env, path, hint, call_depth)?;
                        let SymVal::Int { bv, ty } = a else {
                            return Err(String::from("@abs() requires integer"));
                        };
                        let out_ty = SymType::fixed(ty.width, false);
                        let res = if ty.signed {
                            let neg = self.solver.bv_neg(&bv);
                            self.solver.bv_ite(bv.sign_bit(), &neg, &bv)
                        } else {
                            bv
                        };
                        return Ok(SymVal::Int {
                            bv: res,
                            ty: out_ty,
                        });
                    }
                    ("@intCast" | "@truncate", 1) => {
                        let a = self.eval_expr(&args[0], env, path, hint, call_depth)?;
                        return if let Some(h) = hint {
                            self.cast_val(&a, h)
                        } else {
                            Ok(a)
                        };
                    }
                    ("@clz" | "__builtin_clz" | "__builtin_clzll", 1) => {
                        let a = self.eval_expr(&args[0], env, path, None, call_depth)?;
                        let SymVal::Int { bv, ty } = a else {
                            return Err(format!("{name}() requires integer"));
                        };
                        if name.starts_with("__builtin_") {
                            let z = self.solver.bv_const(0, ty.width);
                            let is_z = self.solver.bv_eq(&bv, &z);
                            let bad = self.solver.and(path, is_z);
                            self.record_safety_classified(
                                bad,
                                "ArithmeticOverflow",
                                "__builtin_clz(0) is undefined behavior in C/C++",
                            );
                        }
                        let out_ty = SymType::fixed(32, false);
                        let mut acc = self.solver.bv_const(ty.width as u128, 32);
                        for (i, &bit) in bv.bits.iter().enumerate().take(ty.width) {
                            let lz = self.solver.bv_const((ty.width - 1 - i) as u128, 32);
                            acc = self.solver.bv_ite(bit, &lz, &acc);
                        }
                        return Ok(SymVal::Int {
                            bv: acc,
                            ty: out_ty,
                        });
                    }
                    ("@ctz" | "__builtin_ctz" | "__builtin_ctzll", 1) => {
                        let a = self.eval_expr(&args[0], env, path, None, call_depth)?;
                        let SymVal::Int { bv, ty } = a else {
                            return Err(format!("{name}() requires integer"));
                        };
                        if name.starts_with("__builtin_") {
                            let z = self.solver.bv_const(0, ty.width);
                            let is_z = self.solver.bv_eq(&bv, &z);
                            let bad = self.solver.and(path, is_z);
                            self.record_safety_classified(
                                bad,
                                "ArithmeticOverflow",
                                "__builtin_ctz(0) is undefined behavior in C/C++",
                            );
                        }
                        let out_ty = SymType::fixed(32, false);
                        let mut acc = self.solver.bv_const(ty.width as u128, 32);
                        for i in (0..ty.width).rev() {
                            let tz = self.solver.bv_const(i as u128, 32);
                            acc = self.solver.bv_ite(bv.bits[i], &tz, &acc);
                        }
                        return Ok(SymVal::Int {
                            bv: acc,
                            ty: out_ty,
                        });
                    }
                    ("@popCount" | "__builtin_popcount" | "__builtin_popcountll", 1) => {
                        let a = self.eval_expr(&args[0], env, path, None, call_depth)?;
                        let SymVal::Int { bv, .. } = a else {
                            return Err(format!("{name}() requires integer"));
                        };
                        let out_ty = SymType::fixed(32, false);
                        let mut sum = self.solver.bv_const(0, 32);
                        for &bit in &bv.bits {
                            let mut bbits = vec![LIT_FALSE; 32];
                            bbits[0] = bit;
                            sum = self.solver.bv_add(&sum, &Bv { bits: bbits });
                        }
                        return Ok(SymVal::Int {
                            bv: sum,
                            ty: out_ty,
                        });
                    }
                    ("@byteSwap" | "__builtin_bswap32" | "__builtin_bswap64", 1) => {
                        let a = self.eval_expr(&args[0], env, path, None, call_depth)?;
                        let SymVal::Int { bv, ty } = a else {
                            return Err(format!("{name}() requires integer"));
                        };
                        let nbytes = ty.width / 8;
                        let mut bits = Vec::with_capacity(ty.width);
                        for b_idx in (0..nbytes).rev() {
                            bits.extend_from_slice(&bv.bits[b_idx * 8..(b_idx + 1) * 8]);
                        }
                        return Ok(SymVal::Int {
                            bv: Bv { bits },
                            ty,
                        });
                    }
                    ("@addWithOverflow" | "@subWithOverflow" | "@mulWithOverflow", 2) => {
                        let a = self.eval_expr(&args[0], env, path, hint, call_depth)?;
                        let b = self.eval_expr(&args[1], env, path, Some(a.ty()), call_depth)?;
                        let (a2, b2, ty2) = self.unify_int_pair(&a, &b, hint)?;
                        let (res, ovf) = match name.as_str() {
                            "@addWithOverflow" => {
                                let sum = self.solver.bv_add(&a2, &b2);
                                let ovf = if ty2.signed {
                                    let same_s = self.solver.iff(a2.sign_bit(), b2.sign_bit());
                                    let diff_r = self.solver.xor(a2.sign_bit(), sum.sign_bit());
                                    self.solver.and(same_s, diff_r)
                                } else {
                                    self.solver.bv_ult(&sum, &a2)
                                };
                                (sum, ovf)
                            }
                            "@subWithOverflow" => {
                                let diff = self.solver.bv_sub(&a2, &b2);
                                let ovf = if ty2.signed {
                                    let diff_s = self.solver.xor(a2.sign_bit(), b2.sign_bit());
                                    let diff_r = self.solver.xor(a2.sign_bit(), diff.sign_bit());
                                    self.solver.and(diff_s, diff_r)
                                } else {
                                    self.solver.bv_ult(&a2, &b2)
                                };
                                (diff, ovf)
                            }
                            _ => self.checked_mul(&a2, &b2, ty2.signed),
                        };
                        let mut m = BTreeMap::new();
                        m.insert(String::from("0"), SymVal::Int { bv: res, ty: ty2 });
                        let mut obits = vec![LIT_FALSE; 8];
                        obits[0] = ovf;
                        m.insert(
                            String::from("1"),
                            SymVal::Int {
                                bv: Bv { bits: obits },
                                ty: SymType::fixed(8, false),
                            },
                        );
                        return Ok(SymVal::Struct(m));
                    }
                    ("int" | "BigInt", 1) => {
                        let a = self.eval_expr(
                            &args[0],
                            env,
                            path,
                            Some(SymType::MATH_INT),
                            call_depth,
                        )?;
                        return self.cast_val(&a, SymType::MATH_INT);
                    }
                    _ => {}
                }

                // Modular inter-procedural contract summary (O(1) non-recursive callee abstraction)
                let short_name = name
                    .rsplit_once("::")
                    .or_else(|| name.rsplit_once('.'))
                    .map(|(_, s)| s)
                    .unwrap_or(name.as_str());
                let summary_opt = self
                    .callee_contracts
                    .get(name)
                    .or_else(|| self.callee_contracts.get(short_name))
                    .filter(|_| {
                        name.as_str() != self.root_fn
                            && short_name != self.root_fn
                            && !self
                                .active_calls
                                .iter()
                                .any(|c| c == name || c == short_name)
                    });
                if let Some(summary) = summary_opt {
                    let has_mut_param = summary
                        .contract
                        .params
                        .values()
                        .any(|t| is_mutable_param_type(t));
                    if !has_mut_param && summary.contract.params.len() == args.len() {
                        let ordered_names: Vec<String> = if summary.param_order.len() == args.len()
                        {
                            summary.param_order.clone()
                        } else if let Some(h) = self.fns.get(name) {
                            h.params.iter().map(|(n, _)| n.clone()).collect()
                        } else if args.len() <= 1 {
                            summary.contract.params.keys().cloned().collect()
                        } else {
                            Vec::new()
                        };
                        if ordered_names.len() == args.len()
                            && ordered_names
                                .iter()
                                .all(|n| summary.contract.params.contains_key(n))
                        {
                            let mut evaluated_args = Vec::with_capacity(args.len());
                            let mut eval_ok = true;
                            for (pname, arg_expr) in ordered_names.iter().zip(args.iter()) {
                                let p_ty_str = &summary.contract.params[pname];
                                let p_hint = SymType::parse(p_ty_str, self.lang);
                                match self.eval_expr(arg_expr, env, path, p_hint, call_depth) {
                                    Ok(av) => {
                                        let cast_v = if let Some(pt) = p_hint {
                                            self.cast_val(&av, pt).unwrap_or(av)
                                        } else {
                                            av
                                        };
                                        evaluated_args.push((pname.clone(), cast_v));
                                    }
                                    Err(_) => {
                                        eval_ok = false;
                                        break;
                                    }
                                }
                            }
                            if eval_ok {
                                let live_path = self.solver.and(path, -env.has_returned);
                                let mut c_vars = BTreeMap::new();
                                let mut bind_ok = true;
                                for (pname, val) in &evaluated_args {
                                    if flatten_symval_to_contract(
                                        self.solver,
                                        pname,
                                        val,
                                        &mut c_vars,
                                    )
                                    .is_err()
                                        || flatten_symval_to_contract(
                                            self.solver,
                                            &format!("old::{pname}"),
                                            val,
                                            &mut c_vars,
                                        )
                                        .is_err()
                                    {
                                        bind_ok = false;
                                        break;
                                    }
                                }
                                if bind_ok {
                                    self.summary_counter += 1;
                                    let ret_var_name = format!(
                                        "__call_ret_{}_{}",
                                        short_name, self.summary_counter
                                    );
                                    let mut ret_extra = Vec::new();
                                    let mut ret_meta = Vec::new();
                                    if let Ok(fresh_ret) = alloc_param_symval(
                                        self.solver,
                                        &ret_var_name,
                                        None,
                                        &summary.return_type,
                                        self.lang,
                                        &mut ret_extra,
                                        &mut ret_meta,
                                    ) {
                                        if flatten_symval_to_contract(
                                            self.solver,
                                            "result",
                                            &fresh_ret,
                                            &mut c_vars,
                                        )
                                        .is_ok()
                                        {
                                            if let (Ok(req_ast), Ok(ens_ast)) = (
                                                parse_predicate(&summary.contract.requires_expr),
                                                parse_predicate(&summary.contract.ensures_expr),
                                            ) {
                                                if let (
                                                    Ok(ContractBvTerm::Bool(req_lit)),
                                                    Ok(ContractBvTerm::Bool(ens_lit)),
                                                ) = (
                                                    lower_contract_expr_dyn(
                                                        self.solver,
                                                        &req_ast,
                                                        &c_vars,
                                                    ),
                                                    lower_contract_expr_dyn(
                                                        self.solver,
                                                        &ens_ast,
                                                        &c_vars,
                                                    ),
                                                ) {
                                                    let not_req = self.solver.not(req_lit);
                                                    let pre_fail =
                                                        self.solver.and(live_path, not_req);
                                                    self.record_safety(
                                                        pre_fail,
                                                        &format!(
                                                            "callee `{short_name}` precondition violated"
                                                        ),
                                                    );
                                                    for ep in ret_extra {
                                                        self.solver.assert_true(ep);
                                                    }
                                                    let not_path = self.solver.not(live_path);
                                                    let imp = self.solver.or(not_path, ens_lit);
                                                    self.solver.assert_true(imp);
                                                    return Ok(fresh_ret);
                                                }
                                            }
                                        }
                                    }
                                }
                            }
                        }
                    }
                }

                // Intra-file pure helper function inlining
                if call_depth >= MAX_SOURCE_CALL_DEPTH {
                    return Err(format!(
                        "helper call depth limit ({MAX_SOURCE_CALL_DEPTH}) exceeded at '{name}'"
                    ));
                }
                let helper = self
                    .fns
                    .get(name)
                    .ok_or_else(|| format!("unmodeled external function call '{name}'"))?;
                if let Some(ref reason) = helper.unmodeled_reason {
                    return Err(reason.clone());
                }
                if helper.params.len() != args.len() {
                    return Err(format!(
                        "arity mismatch calling '{name}': expected {}, got {}",
                        helper.params.len(),
                        args.len()
                    ));
                }
                let mut child_vars = BTreeMap::new();
                for ((pname, pty), arg_expr) in helper.params.iter().zip(args.iter()) {
                    let av = self.eval_expr(arg_expr, env, path, *pty, call_depth)?;
                    let bound = if let Some(t) = pty {
                        self.cast_val(&av, *t)?
                    } else {
                        av
                    };
                    child_vars.insert(pname.clone(), bound);
                }
                let mut child_env = ExecEnv {
                    vars: child_vars,
                    has_returned: LIT_FALSE,
                    has_broken: LIT_FALSE,
                    has_continued: LIT_FALSE,
                    ret_val: None,
                };
                self.active_calls.push(name.clone());
                let body_res = self.exec_stmts(
                    &helper.body,
                    &mut child_env,
                    path,
                    helper.ret_type.or(hint),
                    call_depth + 1,
                );
                self.active_calls.pop();
                body_res?;
                let ret = child_env
                    .ret_val
                    .ok_or_else(|| format!("helper '{name}' did not return a value"))?;
                if let Some(rt) = helper.ret_type {
                    self.cast_val(&ret, rt)
                } else {
                    Ok(ret)
                }
            }
        }
    }

    pub(super) fn exec_stmts(
        &mut self,
        stmts: &[Stmt],
        env: &mut ExecEnv,
        path: i32,
        ret_hint: Option<SymType>,
        call_depth: usize,
    ) -> Result<(), String> {
        for stmt in stmts {
            if let Stmt::Line(ln) = stmt {
                self.cur_line = *ln;
                continue;
            }
            let active = self.active_in(env, path);
            if active == LIT_FALSE {
                break;
            }
            match stmt {
                Stmt::Line(_) | Stmt::Noop => {}
                Stmt::Break => {
                    env.has_broken = self.solver.or(env.has_broken, active);
                }
                Stmt::Continue => {
                    env.has_continued = self.solver.or(env.has_continued, active);
                }
                Stmt::LetTuple { names, init } => {
                    let v = self.eval_expr(init, env, active, None, call_depth)?;
                    match v {
                        SymVal::Struct(fields) => {
                            for (idx, nm) in names.iter().enumerate() {
                                if nm == "_" {
                                    continue;
                                }
                                let fv =
                                    fields.get(&idx.to_string()).cloned().ok_or_else(|| {
                                        format!("tuple destructuring missing element {idx}")
                                    })?;
                                env.vars.insert(nm.clone(), fv);
                            }
                        }
                        SymVal::Array(elems) => {
                            for (idx, nm) in names.iter().enumerate() {
                                if nm == "_" {
                                    continue;
                                }
                                let fv = elems.get(idx).cloned().ok_or_else(|| {
                                    format!("array destructuring missing element {idx}")
                                })?;
                                env.vars.insert(nm.clone(), fv);
                            }
                        }
                        _ => {
                            return Err(String::from(
                                "tuple destructuring requires a tuple or fixed array value",
                            ));
                        }
                    }
                }
                Stmt::Expr(SExpr::ByteSliceLit(_)) => {}
                Stmt::Expr(e) => {
                    let _ = self.eval_expr(e, env, active, None, call_depth)?;
                }
                Stmt::IfLet {
                    kind,
                    bind,
                    scrutinee,
                    then_body,
                    else_body,
                } => {
                    let scr_val = self.eval_expr(scrutinee, env, active, None, call_depth)?;
                    let live = self.solver.and(active, -env.has_returned);
                    let mut bound = None;
                    let pat = MatchPat::Adt {
                        kind,
                        bind: bind.clone(),
                        subpat: None,
                    };
                    let c = self.match_single_pat(&scr_val, &pat, &mut bound)?;
                    let p_then = self.solver.and(live, c);
                    let p_else = self.solver.and(live, -c);
                    let mut t_env = env.clone();
                    let mut e_env = env.clone();
                    let saved_bind = if let Some((ref bname, ref bval)) = bound {
                        let prev = t_env.vars.insert(bname.clone(), bval.clone());
                        Some((bname.clone(), prev))
                    } else {
                        None
                    };
                    if p_then != LIT_FALSE {
                        self.exec_stmts(then_body, &mut t_env, p_then, ret_hint, call_depth)?;
                    }
                    if let Some((bname, prev)) = saved_bind {
                        if let Some(old) = prev {
                            t_env.vars.insert(bname, old);
                        } else {
                            t_env.vars.remove(&bname);
                        }
                    }
                    if p_else != LIT_FALSE {
                        self.exec_stmts(else_body, &mut e_env, p_else, ret_hint, call_depth)?;
                    }
                    *env = self.merge_envs(c, &t_env, &e_env)?;
                }
                Stmt::Assert(cond_e) => {
                    let SymVal::Bool(c) =
                        self.eval_expr(cond_e, env, active, Some(SymType::BOOL), call_depth)?
                    else {
                        return Err(String::from("assert condition must be boolean"));
                    };
                    let bad = self.solver.and(active, -c);
                    self.record_safety(bad, "user assertion violated");
                }
                Stmt::LoopInvariant(cond_e) => {
                    let SymVal::Bool(c) =
                        self.eval_expr(cond_e, env, active, Some(SymType::BOOL), call_depth)?
                    else {
                        return Err(String::from("loop_invariant condition must be boolean"));
                    };
                    let bad = self.solver.and(active, -c);
                    self.record_safety(bad, "loop invariant violated");
                }
                Stmt::LoopDecreases(dec_e) => {
                    let _ = self.eval_expr(dec_e, env, active, None, call_depth)?;
                }
                Stmt::Let { name, ty, init } => {
                    let v = self.eval_expr(init, env, active, *ty, call_depth)?;
                    let bound = if let Some(t) = ty {
                        self.cast_val(&v, *t)?
                    } else {
                        v
                    };
                    env.vars.insert(name.clone(), bound);
                }
                Stmt::IndexAssign { name, index, rhs } => {
                    let prev_arr = env
                        .vars
                        .get(name)
                        .cloned()
                        .ok_or_else(|| format!("unknown array/slice variable '{name}'"))?;
                    let (mut elems, dyn_len_opt) = match prev_arr {
                        SymVal::Array(elems) => (elems, None),
                        SymVal::Slice { elems, len_bv } => (elems, Some(len_bv)),
                        _ => return Err(format!("'{name}' is not an array or slice")),
                    };
                    let idx_v = self.eval_expr(index, env, active, None, call_depth)?;
                    let SymVal::Int {
                        bv: idx_bv,
                        ty: idx_ty,
                    } = idx_v
                    else {
                        return Err(String::from("array/slice index must be an integer"));
                    };
                    let elem_hint = elems.first().map(SymVal::ty);
                    let rhs_v = self.eval_expr(rhs, env, active, elem_hint, call_depth)?;
                    let len_bv = match &dyn_len_opt {
                        Some(lb) => {
                            if lb.width() == idx_bv.width() {
                                lb.clone()
                            } else if lb.width() < idx_bv.width() {
                                self.solver.bv_zero_extend(lb, idx_bv.width() - lb.width())
                            } else {
                                self.solver.bv_extract(lb, idx_bv.width() - 1, 0)
                            }
                        }
                        None => self.solver.bv_const(elems.len() as u128, idx_bv.width()),
                    };
                    let ge_len = if idx_ty.signed {
                        self.solver.bv_sle(&len_bv, &idx_bv)
                    } else {
                        self.solver.bv_ule(&len_bv, &idx_bv)
                    };
                    let oob = if idx_ty.signed {
                        let zero = self.solver.bv_const(0, idx_bv.width());
                        let lt0 = self.solver.bv_slt(&idx_bv, &zero);
                        self.solver.or(lt0, ge_len)
                    } else {
                        ge_len
                    };
                    let bad = self.solver.and(active, oob);
                    self.record_safety_classified(
                        bad,
                        "IndexOutOfBounds",
                        "array/slice index out of bounds",
                    );

                    for (k, elem) in elems.iter_mut().enumerate() {
                        let k_bv = self.solver.bv_const(k as u128, idx_bv.width());
                        let is_k = self.solver.bv_eq(&idx_bv, &k_bv);
                        let write_k = self.solver.and(active, is_k);
                        *elem = self.mux_val(write_k, &rhs_v, elem)?;
                    }
                    let updated = match dyn_len_opt {
                        Some(lb) => SymVal::Slice { elems, len_bv: lb },
                        None => SymVal::Array(elems),
                    };
                    env.vars.insert(name.clone(), updated);
                }
                Stmt::FieldAssign {
                    name,
                    field,
                    op,
                    rhs,
                } => {
                    let prev_struct = env
                        .vars
                        .get(name)
                        .cloned()
                        .ok_or_else(|| format!("unknown struct variable '{name}'"))?;
                    let SymVal::Struct(mut fields) = prev_struct else {
                        return Err(format!("'{name}' is not a struct"));
                    };
                    let prev_field = fields.get(field).cloned();
                    let ty_hint = prev_field.as_ref().map(SymVal::ty);
                    let new_val = if let Some(compound) = op {
                        let bin_op = match *compound {
                            "+=" => "+",
                            "-=" => "-",
                            "*=" => "*",
                            "&=" => "&",
                            "|=" => "|",
                            "^=" => "^",
                            "<<=" => "<<",
                            ">>=" => ">>",
                            other => return Err(format!("unsupported compound assign '{other}'")),
                        };
                        let synth = SExpr::Binary(
                            bin_op,
                            Box::new(SExpr::FieldAccess {
                                base: Box::new(SExpr::Var(name.clone())),
                                field: field.clone(),
                            }),
                            Box::new(rhs.clone()),
                        );
                        self.eval_expr(&synth, env, active, ty_hint, call_depth)?
                    } else {
                        let v = self.eval_expr(rhs, env, active, ty_hint, call_depth)?;
                        if let Some(t) = ty_hint {
                            self.cast_val(&v, t)?
                        } else {
                            v
                        }
                    };
                    let merged = if let Some(old) = prev_field {
                        self.mux_val(active, &new_val, &old)?
                    } else {
                        new_val
                    };
                    fields.insert(field.clone(), merged);
                    env.vars.insert(name.clone(), SymVal::Struct(fields));
                }
                Stmt::Assign { name, op, rhs } => {
                    let prev = env.vars.get(name).cloned();
                    let ty_hint = prev.as_ref().map(SymVal::ty);
                    let new_val = if let Some(compound) = op {
                        let bin_op = match *compound {
                            "+=" => "+",
                            "-=" => "-",
                            "*=" => "*",
                            "&=" => "&",
                            "|=" => "|",
                            "^=" => "^",
                            "<<=" => "<<",
                            ">>=" => ">>",
                            other => return Err(format!("unsupported compound assign '{other}'")),
                        };
                        let synth = SExpr::Binary(
                            bin_op,
                            Box::new(SExpr::Var(name.clone())),
                            Box::new(rhs.clone()),
                        );
                        self.eval_expr(&synth, env, active, ty_hint, call_depth)?
                    } else {
                        let v = self.eval_expr(rhs, env, active, ty_hint, call_depth)?;
                        if let Some(t) = ty_hint {
                            self.cast_val(&v, t)?
                        } else {
                            v
                        }
                    };
                    let merged = if let Some(old) = prev {
                        self.mux_val(active, &new_val, &old)?
                    } else {
                        new_val
                    };
                    env.vars.insert(name.clone(), merged);
                }
                Stmt::Return(e) | Stmt::TailExpr(e) => {
                    let v = self.eval_expr(e, env, active, ret_hint, call_depth)?;
                    let active_after = self.solver.and(active, -env.has_returned);
                    if active_after != LIT_FALSE {
                        let casted = if let Some(rt) = ret_hint {
                            self.cast_val(&v, rt)?
                        } else {
                            v
                        };
                        env.ret_val = match &env.ret_val {
                            Some(prev_r) => Some(self.mux_val(active_after, &casted, prev_r)?),
                            None => Some(casted),
                        };
                        env.has_returned = self.solver.or(env.has_returned, active_after);
                    }
                }
                Stmt::If {
                    cond,
                    then_body,
                    else_body,
                } => {
                    let SymVal::Bool(c) =
                        self.eval_expr(cond, env, active, Some(SymType::BOOL), call_depth)?
                    else {
                        return Err(String::from("if condition must be boolean"));
                    };
                    let p_then = self.solver.and(active, c);
                    let p_else = self.solver.and(active, -c);
                    let mut t_env = env.clone();
                    let mut e_env = env.clone();
                    if p_then != LIT_FALSE {
                        self.exec_stmts(then_body, &mut t_env, p_then, ret_hint, call_depth)?;
                    }
                    if p_else != LIT_FALSE {
                        self.exec_stmts(else_body, &mut e_env, p_else, ret_hint, call_depth)?;
                    }
                    *env = self.merge_envs(c, &t_env, &e_env)?;
                }
                Stmt::While { cond, body } => {
                    // Extract leading loop_invariant(...) / loop_decreases(...) annotations.
                    let mut invariants: Vec<&SExpr> = Vec::new();
                    let mut decreases_opt: Option<&SExpr> = None;
                    let mut body_start = 0usize;
                    while body_start < body.len() {
                        match &body[body_start] {
                            Stmt::LoopInvariant(e) => {
                                invariants.push(e);
                                body_start += 1;
                            }
                            Stmt::LoopDecreases(e) => {
                                if decreases_opt.is_some() {
                                    return Err(String::from(
                                        "duplicate loop_decreases annotation in while loop",
                                    ));
                                }
                                decreases_opt = Some(e);
                                body_start += 1;
                            }
                            Stmt::Line(ln) => {
                                self.cur_line = *ln;
                                body_start += 1;
                            }
                            Stmt::Noop => {
                                body_start += 1;
                            }
                            _ => break,
                        }
                    }

                    if !invariants.is_empty() {
                        let rest_body = &body[body_start..];
                        if stmts_may_return(rest_body) {
                            return Err(String::from(
                                "inductive loop_invariant does not allow early return/break/continue inside while body",
                            ));
                        }
                        let loop_entry = self.active_in(env, path);
                        if loop_entry != LIT_FALSE {
                            // 1. Base case: every loop invariant must hold on loop entry.
                            let mut entry_guard = loop_entry;
                            for inv in &invariants {
                                let SymVal::Bool(c_entry) = self.eval_expr(
                                    inv,
                                    env,
                                    entry_guard,
                                    Some(SymType::BOOL),
                                    call_depth,
                                )?
                                else {
                                    return Err(String::from(
                                        "loop_invariant condition must be boolean",
                                    ));
                                };
                                let bad = self.solver.and(loop_entry, -c_entry);
                                self.record_safety(bad, "loop invariant violated on entry");
                                entry_guard = self.solver.and(entry_guard, c_entry);
                            }

                            // 2. Collect existing outer variables mutated by the loop body.
                            let mut raw_modified = BTreeSet::new();
                            collect_assigned_vars(rest_body, &mut raw_modified);
                            let modified: Vec<String> = raw_modified
                                .into_iter()
                                .filter(|k| env.vars.contains_key(k))
                                .collect();

                            // 3. Inductive step on an independent havoc state (`step_havoc_env`).
                            let mut step_havoc_env = env.clone();
                            for vname in &modified {
                                let template = env.vars[vname].clone();
                                let fresh =
                                    self.havoc_symval_like(&format!("step_{vname}"), &template);
                                step_havoc_env.vars.insert(vname.clone(), fresh);
                            }
                            let mut step_inv_all = LIT_TRUE;
                            let mut step_inv_guard = loop_entry;
                            for inv in &invariants {
                                let SymVal::Bool(ci) = self.eval_expr(
                                    inv,
                                    &mut step_havoc_env,
                                    step_inv_guard,
                                    Some(SymType::BOOL),
                                    call_depth,
                                )?
                                else {
                                    return Err(String::from(
                                        "loop_invariant condition must be boolean",
                                    ));
                                };
                                step_inv_all = self.solver.and(step_inv_all, ci);
                                step_inv_guard = self.solver.and(step_inv_guard, ci);
                            }
                            let step_cond_guard = self.solver.and(loop_entry, step_inv_all);
                            let SymVal::Bool(step_cond) = self.eval_expr(
                                cond,
                                &mut step_havoc_env,
                                step_cond_guard,
                                Some(SymType::BOOL),
                                call_depth,
                            )?
                            else {
                                return Err(String::from("while condition must be boolean"));
                            };
                            let step_path = self.solver.and(step_cond_guard, step_cond);

                            // Total-correctness decreasing measure (before body).
                            let rank_before = self.eval_loop_measure(
                                decreases_opt,
                                cond,
                                &mut step_havoc_env,
                                step_path,
                                call_depth,
                            )?;
                            let zero_m = self.solver.bv_const(0, MEASURE_WIDTH);
                            let ge0 = self.solver.bv_sle(&zero_m, &rank_before);
                            let neg_rank = self.solver.and(step_path, -ge0);
                            self.record_safety(
                                neg_rank,
                                "loop_decreases measure must be non-negative",
                            );

                            // Execute one inductive iteration of `rest_body`.
                            let mut step_after_env = step_havoc_env.clone();
                            self.exec_stmts(
                                rest_body,
                                &mut step_after_env,
                                step_path,
                                ret_hint,
                                call_depth,
                            )?;
                            step_after_env
                                .vars
                                .retain(|k, _| step_havoc_env.vars.contains_key(k));

                            // Check preservation of every invariant after body.
                            let mut after_guard = step_path;
                            for inv in &invariants {
                                let SymVal::Bool(c_after) = self.eval_expr(
                                    inv,
                                    &mut step_after_env,
                                    after_guard,
                                    Some(SymType::BOOL),
                                    call_depth,
                                )?
                                else {
                                    return Err(String::from(
                                        "loop_invariant condition must be boolean",
                                    ));
                                };
                                let not_pres = self.solver.and(step_path, -c_after);
                                self.record_safety(
                                    not_pres,
                                    "loop invariant not preserved by loop body",
                                );
                                after_guard = self.solver.and(after_guard, c_after);
                            }

                            // Check strict decrease of ranking measure after body.
                            let rank_after = self.eval_loop_measure(
                                decreases_opt,
                                cond,
                                &mut step_after_env,
                                step_path,
                                call_depth,
                            )?;
                            let dec_ok = self.solver.bv_slt(&rank_after, &rank_before);
                            let not_dec = self.solver.and(step_path, -dec_ok);
                            self.record_safety(
                                not_dec,
                                "loop_decreases measure did not strictly decrease",
                            );

                            // 4. Independent post-loop exit state (`exit_havoc_env`), guarded by
                            //    `!safety_fail` so a failed inductive/termination check is never
                            //    masked by an unsatisfiable exit condition.
                            let mut exit_havoc_env = env.clone();
                            for vname in &modified {
                                let template = env.vars[vname].clone();
                                let fresh =
                                    self.havoc_symval_like(&format!("exit_{vname}"), &template);
                                exit_havoc_env.vars.insert(vname.clone(), fresh);
                            }
                            let exit_safe_guard = self.solver.and(loop_entry, -self.safety_fail);
                            let mut exit_inv_all = LIT_TRUE;
                            let mut exit_inv_guard = exit_safe_guard;
                            for inv in &invariants {
                                let SymVal::Bool(ci) = self.eval_expr(
                                    inv,
                                    &mut exit_havoc_env,
                                    exit_inv_guard,
                                    Some(SymType::BOOL),
                                    call_depth,
                                )?
                                else {
                                    return Err(String::from(
                                        "loop_invariant condition must be boolean",
                                    ));
                                };
                                exit_inv_all = self.solver.and(exit_inv_all, ci);
                                exit_inv_guard = self.solver.and(exit_inv_guard, ci);
                            }
                            let exit_cond_guard = self.solver.and(exit_safe_guard, exit_inv_all);
                            let SymVal::Bool(exit_cond) = self.eval_expr(
                                cond,
                                &mut exit_havoc_env,
                                exit_cond_guard,
                                Some(SymType::BOOL),
                                call_depth,
                            )?
                            else {
                                return Err(String::from("while condition must be boolean"));
                            };
                            let exit_fact = self.solver.and(exit_inv_all, -exit_cond);
                            let exit_imp = self.solver.implies(exit_safe_guard, exit_fact);
                            self.solver.assert_true(exit_imp);
                            *env = self.merge_envs(loop_entry, &exit_havoc_env, env)?;
                        }
                    } else {
                        let outer_broken = env.has_broken;
                        let outer_cont = env.has_continued;
                        env.has_broken = LIT_FALSE;
                        env.has_continued = LIT_FALSE;
                        for _ in 0..self.unwind {
                            let loop_active = self.active_in(env, path);
                            if loop_active == LIT_FALSE {
                                break;
                            }
                            let SymVal::Bool(c) = self.eval_expr(
                                cond,
                                env,
                                loop_active,
                                Some(SymType::BOOL),
                                call_depth,
                            )?
                            else {
                                return Err(String::from("while condition must be boolean"));
                            };
                            let iter_path = self.solver.and(loop_active, c);
                            if iter_path == LIT_FALSE {
                                break;
                            }
                            let mut body_env = env.clone();
                            self.exec_stmts(body, &mut body_env, iter_path, ret_hint, call_depth)?;
                            body_env.has_continued = LIT_FALSE;
                            *env = self.merge_envs(iter_path, &body_env, env)?;
                        }
                        // Sound CBMC/Kani unwinding assertion after `unwind` iterations
                        let rem_active = self.active_in(env, path);
                        if rem_active != LIT_FALSE {
                            let SymVal::Bool(still_true) = self.eval_expr(
                                cond,
                                env,
                                rem_active,
                                Some(SymType::BOOL),
                                call_depth,
                            )?
                            else {
                                return Err(String::from("while condition must be boolean"));
                            };
                            let unw = self.solver.and(rem_active, still_true);
                            self.unwind_fail = self.solver.or(self.unwind_fail, unw);
                        }
                        env.has_broken = outer_broken;
                        env.has_continued = outer_cont;
                    }
                }
                Stmt::Loop { body } => {
                    let outer_broken = env.has_broken;
                    let outer_cont = env.has_continued;
                    env.has_broken = LIT_FALSE;
                    env.has_continued = LIT_FALSE;
                    for _ in 0..self.unwind {
                        let loop_active = self.active_in(env, path);
                        if loop_active == LIT_FALSE {
                            break;
                        }
                        let mut body_env = env.clone();
                        self.exec_stmts(body, &mut body_env, loop_active, ret_hint, call_depth)?;
                        body_env.has_continued = LIT_FALSE;
                        *env = self.merge_envs(loop_active, &body_env, env)?;
                    }
                    let rem_active = self.active_in(env, path);
                    if rem_active != LIT_FALSE {
                        self.unwind_fail = self.solver.or(self.unwind_fail, rem_active);
                    }
                    env.has_broken = outer_broken;
                    env.has_continued = outer_cont;
                }
                Stmt::ForEach { var, iter, body } => {
                    let iter_val = self.eval_expr(iter, env, active, None, call_depth)?;
                    let len_ty = match self.lang {
                        SourceLang::Python | SourceLang::TypeScript => SymType::MATH_INT,
                        _ => SymType::fixed(64, false),
                    };
                    let (elems, len_bv) = match iter_val {
                        SymVal::Array(elems) => {
                            let lb = self.solver.bv_const(elems.len() as u128, len_ty.width);
                            (elems, lb)
                        }
                        SymVal::Slice { elems, len_bv } => {
                            let lb = if len_bv.width() == len_ty.width {
                                len_bv
                            } else if len_bv.width() < len_ty.width {
                                self.solver
                                    .bv_zero_extend(&len_bv, len_ty.width - len_bv.width())
                            } else {
                                self.solver.bv_extract(&len_bv, len_ty.width - 1, 0)
                            };
                            (elems, lb)
                        }
                        _ => {
                            return Err(String::from(
                                "for-each loop requires a fixed array or bounded slice",
                            ));
                        }
                    };
                    let saved_var = env.vars.get(var).cloned();
                    let outer_broken = env.has_broken;
                    let outer_cont = env.has_continued;
                    env.has_broken = LIT_FALSE;
                    env.has_continued = LIT_FALSE;

                    let steps = elems.len().min(self.unwind);
                    for (idx, elem) in elems.iter().enumerate().take(steps) {
                        let loop_active = self.active_in(env, path);
                        if loop_active == LIT_FALSE {
                            break;
                        }
                        let idx_bv = self.solver.bv_const(idx as u128, len_bv.width());
                        let in_len = if len_ty.signed {
                            self.solver.bv_slt(&idx_bv, &len_bv)
                        } else {
                            self.solver.bv_ult(&idx_bv, &len_bv)
                        };
                        let iter_path = self.solver.and(loop_active, in_len);
                        if iter_path == LIT_FALSE {
                            break;
                        }
                        let mut body_env = env.clone();
                        body_env.vars.insert(var.clone(), elem.clone());
                        self.exec_stmts(body, &mut body_env, iter_path, ret_hint, call_depth)?;
                        body_env.has_continued = LIT_FALSE;
                        if let Some(ref old) = saved_var {
                            body_env.vars.insert(var.clone(), old.clone());
                        } else {
                            body_env.vars.remove(var);
                        }
                        *env = self.merge_envs(iter_path, &body_env, env)?;
                    }
                    if steps < elems.len() {
                        let rem_active = self.active_in(env, path);
                        if rem_active != LIT_FALSE {
                            let steps_bv = self.solver.bv_const(steps as u128, len_bv.width());
                            let still = if len_ty.signed {
                                self.solver.bv_slt(&steps_bv, &len_bv)
                            } else {
                                self.solver.bv_ult(&steps_bv, &len_bv)
                            };
                            let unw = self.solver.and(rem_active, still);
                            self.unwind_fail = self.solver.or(self.unwind_fail, unw);
                        }
                    }
                    env.has_broken = outer_broken;
                    env.has_continued = outer_cont;
                    if let Some(old) = saved_var {
                        env.vars.insert(var.clone(), old);
                    } else {
                        env.vars.remove(var);
                    }
                }
                Stmt::ForRange {
                    var,
                    start,
                    end,
                    inclusive,
                    step,
                    body,
                } => {
                    let s_val = self.eval_expr(start, env, active, None, call_depth)?;
                    let iter_ty = s_val.ty();
                    let e_val = self.eval_expr(end, env, active, Some(iter_ty), call_depth)?;
                    let step_val = if let Some(st) = step {
                        self.eval_expr(st, env, active, Some(iter_ty), call_depth)?
                    } else {
                        SymVal::Int {
                            bv: self.solver.bv_const(1, iter_ty.width),
                            ty: iter_ty,
                        }
                    };
                    let (cur_init, end_bv, ty) =
                        self.unify_int_pair(&s_val, &e_val, Some(iter_ty))?;
                    let (_, step_bv, _) = self.unify_int_pair(&s_val, &step_val, Some(ty))?;
                    let saved_var = env.vars.get(var).cloned();
                    let outer_broken = env.has_broken;
                    let outer_cont = env.has_continued;
                    env.has_broken = LIT_FALSE;
                    env.has_continued = LIT_FALSE;
                    env.vars
                        .insert(var.clone(), SymVal::Int { bv: cur_init, ty });

                    for _ in 0..self.unwind {
                        let loop_active = self.active_in(env, path);
                        if loop_active == LIT_FALSE {
                            break;
                        }
                        let SymVal::Int { bv: cur_bv, .. } = env.vars.get(var).unwrap().clone()
                        else {
                            unreachable!()
                        };
                        let cond_lit = match (*inclusive, ty.signed) {
                            (false, true) => self.solver.bv_slt(&cur_bv, &end_bv),
                            (false, false) => self.solver.bv_ult(&cur_bv, &end_bv),
                            (true, true) => self.solver.bv_sle(&cur_bv, &end_bv),
                            (true, false) => self.solver.bv_ule(&cur_bv, &end_bv),
                        };
                        let iter_path = self.solver.and(loop_active, cond_lit);
                        if iter_path == LIT_FALSE {
                            break;
                        }
                        let mut body_env = env.clone();
                        self.exec_stmts(body, &mut body_env, iter_path, ret_hint, call_depth)?;
                        body_env.has_continued = LIT_FALSE;
                        let next_bv = self.solver.bv_add(&cur_bv, &step_bv);
                        body_env
                            .vars
                            .insert(var.clone(), SymVal::Int { bv: next_bv, ty });
                        *env = self.merge_envs(iter_path, &body_env, env)?;
                    }

                    let rem_active = self.active_in(env, path);
                    if rem_active != LIT_FALSE {
                        if let Some(SymVal::Int { bv: cur_bv, .. }) = env.vars.get(var) {
                            let still = match (*inclusive, ty.signed) {
                                (false, true) => self.solver.bv_slt(cur_bv, &end_bv),
                                (false, false) => self.solver.bv_ult(cur_bv, &end_bv),
                                (true, true) => self.solver.bv_sle(cur_bv, &end_bv),
                                (true, false) => self.solver.bv_ule(cur_bv, &end_bv),
                            };
                            let unw = self.solver.and(rem_active, still);
                            self.unwind_fail = self.solver.or(self.unwind_fail, unw);
                        }
                    }

                    env.has_broken = outer_broken;
                    env.has_continued = outer_cont;
                    if let Some(old) = saved_var {
                        env.vars.insert(var.clone(), old);
                    } else {
                        env.vars.remove(var);
                    }
                }
            }
        }
        Ok(())
    }
}
