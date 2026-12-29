// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Path-sensitive symbolic execution over `BvSolver` for `source_qfbv`.

use super::*;

impl<'a> SymExec<'a> {
    fn record_safety(&mut self, cond: i32, reason: &str) {
        if cond != LIT_FALSE {
            self.safety_fail = self.solver.or(self.safety_fail, cond);
            if self.safety_reason.is_none() {
                self.safety_reason = Some(reason.to_string());
            }
        }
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
        // Require value to fit in signed 66-bit range so 68-bit signed arithmetic never wraps
        let b65 = bv.bits[65];
        let b66 = bv.bits[66];
        let b67 = bv.bits[67];
        let ok1 = self.solver.iff(b65, b66);
        let ok2 = self.solver.iff(b66, b67);
        let ok = self.solver.and(ok1, ok2);
        let bad = self.solver.and(path, -ok);
        self.record_envelope(bad);

        if ty.safe_int53 {
            let max53: i128 = (1i128 << 53) - 1;
            let hi = self.solver.bv_const(max53 as u128, MATH_WIDTH);
            let lo = self.solver.bv_const((-max53) as u128, MATH_WIDTH);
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
        if target.is_bool {
            return match val {
                SymVal::Bool(b) => Ok(SymVal::Bool(*b)),
                SymVal::Int { bv, .. } => {
                    let zero = self.solver.bv_const(0, bv.width());
                    let eq = self.solver.bv_eq(bv, &zero);
                    Ok(SymVal::Bool(-eq))
                }
                SymVal::Array(_) | SymVal::Struct(_) | SymVal::Uninit => unreachable!(),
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
            SymVal::Array(_) | SymVal::Struct(_) | SymVal::Uninit => unreachable!(),
        }
    }

    fn unify_int_pair(
        &mut self,
        a: &SymVal,
        b: &SymVal,
        hint: Option<SymType>,
    ) -> Result<(Bv, Bv, SymType), String> {
        let SymVal::Int { bv: abv, ty: aty } = a else {
            return Err(String::from("expected integer operand"));
        };
        let SymVal::Int { bv: bbv, ty: bty } = b else {
            return Err(String::from("expected integer operand"));
        };
        let target = if aty.math_unbounded || bty.math_unbounded {
            if aty.safe_int53 || bty.safe_int53 {
                SymType::SAFE_INT53
            } else {
                SymType::MATH_INT
            }
        } else if let Some(h) = hint.filter(|t| !t.is_bool) {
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
        let ret_val = match (&then_env.ret_val, &else_env.ret_val) {
            (Some(tr), Some(er)) => Some(self.mux_val(cond, tr, er)?),
            (Some(tr), None) => Some(tr.clone()),
            (None, Some(er)) => Some(er.clone()),
            (None, None) => None,
        };
        Ok(ExecEnv {
            vars,
            has_returned,
            ret_val,
        })
    }

    fn match_single_pat(
        &mut self,
        scr_val: &SymVal,
        pat: &MatchPat,
        bind_out: &mut Option<(String, SymVal)>,
    ) -> Result<i32, String> {
        match (scr_val, pat) {
            (SymVal::Bool(b), MatchPat::Bool(pb)) => Ok(if *pb { *b } else { -*b }),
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
                let v = self.eval_expr(inner, env, path, hint, call_depth)?;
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

                // Infer operand type hint cleanly (e.g. `x + 1` inherits `x`'s type!)
                let lv = self.eval_expr(l, env, path, hint, call_depth)?;
                let live_after_l = self.solver.and(path, -env.has_returned);
                let r_hint = match &lv {
                    SymVal::Int { ty, .. } => Some(*ty),
                    SymVal::Bool(_) => Some(SymType::BOOL),
                    SymVal::Array(_) | SymVal::Struct(_) | SymVal::Uninit => None,
                };
                let rv = self.eval_expr(r, env, live_after_l, r_hint, call_depth)?;
                let path = self.solver.and(live_after_l, -env.has_returned);

                if matches!(*op, "==" | "!=") {
                    if let (SymVal::Bool(a), SymVal::Bool(b)) = (&lv, &rv) {
                        let eq = self.solver.iff(*a, *b);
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
                        let res = self.solver.bv_shl(&a, &b);
                        self.check_math_envelope(path, &res, ty);
                        Ok(SymVal::Int { bv: res, ty })
                    }
                    ">>" => {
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
            SExpr::Index { base, index } => {
                let arr_v = self.eval_expr(base, env, path, hint, call_depth)?;
                let SymVal::Array(elems) = arr_v else {
                    return Err(String::from("indexing requires a fixed-size local array"));
                };
                if elems.is_empty() {
                    self.record_safety(path, "array index out of bounds (empty array)");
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
                let len_bv = self.solver.bv_const(elems.len() as u128, idx_bv.width());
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
                self.record_safety(bad, "array index out of bounds");

                let mut acc = elems[0].clone();
                for (k, elem) in elems.iter().enumerate().skip(1) {
                    let k_bv = self.solver.bv_const(k as u128, idx_bv.width());
                    let is_k = self.solver.bv_eq(&idx_bv, &k_bv);
                    acc = self.mux_val(is_k, elem, &acc)?;
                }
                Ok(acc)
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
                        ("unwrap", 0) => {
                            let bad = self.solver.and(live, -tag);
                            self.record_safety(bad, "unwrap() called on None/Err");
                            Ok(payload)
                        }
                        ("unwrap_or", 1) => {
                            let p_def = self.solver.and(live, -tag);
                            let def_v = self.eval_expr(&args[0], env, p_def, hint, call_depth)?;
                            self.mux_val(tag, &payload, &def_v)
                        }
                        _ => Err(format!(
                            "unsupported Option/Result method '.{method}' with {} arg(s)",
                            args.len()
                        )),
                    };
                }
                if let SymVal::Array(elems) = &rv {
                    if method == "len" && args.is_empty() {
                        let len_ty = match self.lang {
                            SourceLang::Python | SourceLang::TypeScript => SymType::MATH_INT,
                            _ => SymType::fixed(64, false),
                        };
                        return Ok(SymVal::Int {
                            bv: self.solver.bv_const(elems.len() as u128, len_ty.width),
                            ty: len_ty,
                        });
                    }
                    return Err(format!("unsupported array method '.{method}'"));
                }
                let SymVal::Int { bv: a, ty } = rv else {
                    return Err(format!("method '.{method}' requires integer receiver"));
                };
                if args.len() != 1 {
                    return Err(format!(
                        "unsupported method '.{method}' arity {}",
                        args.len()
                    ));
                }
                let av = self.eval_expr(&args[0], env, path, Some(ty), call_depth)?;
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
                        let SymVal::Array(elems) = a else {
                            return Err(String::from("len() requires fixed-size local array"));
                        };
                        let len_ty = match self.lang {
                            SourceLang::Python | SourceLang::TypeScript => SymType::MATH_INT,
                            _ => SymType::fixed(64, false),
                        };
                        return Ok(SymVal::Int {
                            bv: self.solver.bv_const(elems.len() as u128, len_ty.width),
                            ty: len_ty,
                        });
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
                    ret_val: None,
                };
                self.exec_stmts(
                    &helper.body,
                    &mut child_env,
                    path,
                    helper.ret_type.or(hint),
                    call_depth + 1,
                )?;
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
            let active = self.solver.and(path, -env.has_returned);
            if active == LIT_FALSE {
                break;
            }
            match stmt {
                Stmt::Noop => {}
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
                        .ok_or_else(|| format!("unknown array variable '{name}'"))?;
                    let SymVal::Array(mut elems) = prev_arr else {
                        return Err(format!("'{name}' is not an array"));
                    };
                    let idx_v = self.eval_expr(index, env, active, None, call_depth)?;
                    let SymVal::Int {
                        bv: idx_bv,
                        ty: idx_ty,
                    } = idx_v
                    else {
                        return Err(String::from("array index must be an integer"));
                    };
                    let elem_hint = elems.first().map(SymVal::ty);
                    let rhs_v = self.eval_expr(rhs, env, active, elem_hint, call_depth)?;
                    let len_bv = self.solver.bv_const(elems.len() as u128, idx_bv.width());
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
                    self.record_safety(bad, "array index out of bounds");

                    for (k, elem) in elems.iter_mut().enumerate() {
                        let k_bv = self.solver.bv_const(k as u128, idx_bv.width());
                        let is_k = self.solver.bv_eq(&idx_bv, &k_bv);
                        let write_k = self.solver.and(active, is_k);
                        *elem = self.mux_val(write_k, &rhs_v, elem)?;
                    }
                    env.vars.insert(name.clone(), SymVal::Array(elems));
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
                    for _ in 0..self.unwind {
                        let loop_active = self.solver.and(path, -env.has_returned);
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
                        *env = self.merge_envs(c, &body_env, env)?;
                    }
                    // Sound CBMC/Kani unwinding assertion after `unwind` iterations
                    let rem_active = self.solver.and(path, -env.has_returned);
                    if rem_active != LIT_FALSE {
                        let SymVal::Bool(still_true) =
                            self.eval_expr(cond, env, rem_active, Some(SymType::BOOL), call_depth)?
                        else {
                            return Err(String::from("while condition must be boolean"));
                        };
                        let unw = self.solver.and(rem_active, still_true);
                        self.unwind_fail = self.solver.or(self.unwind_fail, unw);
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
                    env.vars
                        .insert(var.clone(), SymVal::Int { bv: cur_init, ty });

                    for _ in 0..self.unwind {
                        let loop_active = self.solver.and(path, -env.has_returned);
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
                        let next_bv = self.solver.bv_add(&cur_bv, &step_bv);
                        body_env
                            .vars
                            .insert(var.clone(), SymVal::Int { bv: next_bv, ty });
                        *env = self.merge_envs(cond_lit, &body_env, env)?;
                    }

                    let rem_active = self.solver.and(path, -env.has_returned);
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
