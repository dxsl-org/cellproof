// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Multi-language recursive-descent parser for `source_qfbv`.

use super::*;

impl<'a> Parser<'a> {
    pub(super) fn new(toks: &'a [Tok], lang: SourceLang) -> Self {
        Self { toks, pos: 0, lang }
    }

    fn peek(&self) -> Option<&'a Tok> {
        self.toks.get(self.pos)
    }

    fn peek_n(&self, n: usize) -> Option<&'a Tok> {
        self.toks.get(self.pos + n)
    }

    fn bump(&mut self) -> Option<&'a Tok> {
        let t = self.toks.get(self.pos)?;
        self.pos += 1;
        Some(t)
    }

    fn eat_sym(&mut self, s: &str) -> bool {
        if matches!(self.peek(), Some(Tok::Sym(x)) if *x == s) {
            self.pos += 1;
            true
        } else {
            false
        }
    }

    fn expect_sym(&mut self, s: &str) -> Result<(), String> {
        if self.eat_sym(s) {
            Ok(())
        } else {
            Err(format!("expected '{s}', found {:?}", self.peek()))
        }
    }

    fn eat_ident(&mut self, kw: &str) -> bool {
        if matches!(self.peek(), Some(Tok::Ident(x)) if x == kw) {
            self.pos += 1;
            true
        } else {
            false
        }
    }

    fn expect_ident_name(&mut self) -> Result<String, String> {
        match self.bump() {
            Some(Tok::Ident(s)) => Ok(s.clone()),
            other => Err(format!("expected identifier, found {other:?}")),
        }
    }

    fn skip_newlines(&mut self) {
        while matches!(self.peek(), Some(Tok::Newline)) {
            self.pos += 1;
        }
    }

    fn skip_balanced(&mut self, open: &str, close: &str) -> Result<(), String> {
        self.expect_sym(open)?;
        let mut depth = 1usize;
        while depth > 0 {
            match self.bump() {
                Some(Tok::Sym(s)) if *s == open => depth += 1,
                Some(Tok::Sym(s)) if *s == close => depth -= 1,
                None => return Err(format!("unterminated '{open}'")),
                _ => {}
            }
        }
        Ok(())
    }

    fn parse_type_tokens(&mut self) -> Option<SymType> {
        let save = self.pos;
        let mut words = Vec::new();
        while let Some(Tok::Ident(w)) = self.peek() {
            if matches!(
                w.as_str(),
                "const"
                    | "unsigned"
                    | "signed"
                    | "long"
                    | "short"
                    | "int"
                    | "char"
                    | "bool"
                    | "boolean"
                    | "bigint"
                    | "SafeInt53"
                    | "u8"
                    | "u16"
                    | "u32"
                    | "u64"
                    | "usize"
                    | "i8"
                    | "i16"
                    | "i32"
                    | "i64"
                    | "isize"
                    | "uint8_t"
                    | "uint16_t"
                    | "uint32_t"
                    | "uint64_t"
                    | "int8_t"
                    | "int16_t"
                    | "int32_t"
                    | "int64_t"
                    | "size_t"
                    | "ssize_t"
                    | "_Bool"
            ) {
                words.push(w.as_str());
                self.pos += 1;
            } else {
                break;
            }
        }
        if words.is_empty() {
            self.pos = save;
            return None;
        }
        let joined = words.join(" ");
        if let Some(ty) = SymType::parse(&joined, self.lang) {
            Some(ty)
        } else {
            self.pos = save;
            None
        }
    }

    pub(super) fn parse_module_functions(
        &mut self,
    ) -> Result<BTreeMap<String, SourceFnDef>, String> {
        let mut fns = BTreeMap::new();
        while self.pos < self.toks.len() {
            match self.lang {
                SourceLang::Python => {
                    self.skip_newlines();
                    if self.pos >= self.toks.len() {
                        break;
                    }
                    if self.eat_sym("@") {
                        while !matches!(self.peek(), None | Some(Tok::Newline)) {
                            self.pos += 1;
                        }
                        continue;
                    }
                    if self.eat_ident("def") {
                        let def = self.parse_python_fn()?;
                        fns.insert(def.name.clone(), def);
                    } else {
                        // Skip top-level non-def line (e.g. `from typing import ...`)
                        while !matches!(self.peek(), None | Some(Tok::Newline)) {
                            self.pos += 1;
                        }
                    }
                }
                SourceLang::Rust => {
                    if self.eat_sym("#") {
                        if matches!(self.peek(), Some(Tok::Sym("["))) {
                            let _ = self.skip_balanced("[", "]");
                        }
                        continue;
                    }
                    if self.eat_ident("fn") {
                        if let Ok(def) = self.parse_rust_or_zig_fn() {
                            fns.insert(def.name.clone(), def);
                        }
                    } else if matches!(self.peek(), Some(Tok::Sym("{"))) {
                        let _ = self.skip_balanced("{", "}");
                    } else {
                        self.pos += 1;
                    }
                }
                SourceLang::Zig => {
                    if self.eat_ident("fn") {
                        if let Ok(def) = self.parse_rust_or_zig_fn() {
                            fns.insert(def.name.clone(), def);
                        }
                    } else if matches!(self.peek(), Some(Tok::Sym("{"))) {
                        let _ = self.skip_balanced("{", "}");
                    } else {
                        self.pos += 1;
                    }
                }
                SourceLang::TypeScript => {
                    if self.eat_ident("function") {
                        if let Ok(def) = self.parse_ts_fn() {
                            fns.insert(def.name.clone(), def);
                        }
                    } else if matches!(self.peek(), Some(Tok::Sym("{"))) {
                        let _ = self.skip_balanced("{", "}");
                    } else {
                        self.pos += 1;
                    }
                }
                SourceLang::C | SourceLang::Cpp => {
                    let save = self.pos;
                    if let Ok(def) = self.parse_c_fn() {
                        fns.insert(def.name.clone(), def);
                    } else {
                        self.pos = save;
                        if matches!(self.peek(), Some(Tok::Sym("{"))) {
                            let _ = self.skip_balanced("{", "}");
                        } else {
                            self.pos += 1;
                        }
                    }
                }
            }
        }
        Ok(fns)
    }

    fn parse_python_fn(&mut self) -> Result<SourceFnDef, String> {
        let name = self.expect_ident_name()?;
        self.expect_sym("(")?;
        let mut params = Vec::new();
        while !self.eat_sym(")") {
            let pname = self.expect_ident_name()?;
            let ty = if self.eat_sym(":") {
                self.parse_type_tokens()
            } else {
                None
            };
            // Skip any remaining complex type tokens before `,` or `)`
            while !matches!(self.peek(), None | Some(Tok::Sym("," | ")"))) {
                self.pos += 1;
            }
            params.push((pname, ty));
            let _ = self.eat_sym(",");
        }
        let mut ret_type = None;
        if self.eat_sym("->") {
            ret_type = self.parse_type_tokens();
            while !matches!(self.peek(), None | Some(Tok::Sym(":"))) {
                self.pos += 1;
            }
        }
        self.expect_sym(":")?;
        self.skip_newlines();
        let body = self.parse_python_block()?;
        Ok(SourceFnDef {
            name,
            params,
            ret_type,
            body,
        })
    }

    fn parse_rust_or_zig_fn(&mut self) -> Result<SourceFnDef, String> {
        let name = self.expect_ident_name()?;
        if matches!(self.peek(), Some(Tok::Sym("<"))) {
            return Err(String::from("generic functions are not modeled"));
        }
        self.expect_sym("(")?;
        let mut params = Vec::new();
        while !self.eat_sym(")") {
            let _ = self.eat_ident("mut");
            let pname = self.expect_ident_name()?;
            self.expect_sym(":")?;
            let ty = self.parse_type_tokens();
            while !matches!(self.peek(), None | Some(Tok::Sym("," | ")"))) {
                self.pos += 1;
            }
            params.push((pname, ty));
            let _ = self.eat_sym(",");
        }
        let mut ret_type = None;
        if self.lang == SourceLang::Rust {
            if self.eat_sym("->") {
                ret_type = self.parse_type_tokens();
            }
        } else {
            // Zig return type appears directly before `{` (skipping `callconv(...)` if present)
            if self.eat_ident("callconv") && matches!(self.peek(), Some(Tok::Sym("("))) {
                self.skip_balanced("(", ")")?;
            }
            ret_type = self.parse_type_tokens();
        }
        while !matches!(self.peek(), None | Some(Tok::Sym("{" | ";"))) {
            self.pos += 1;
        }
        if self.eat_sym(";") {
            return Err(String::from("function declaration without body"));
        }
        let body = self.parse_brace_block()?;
        Ok(SourceFnDef {
            name,
            params,
            ret_type,
            body,
        })
    }

    fn parse_ts_fn(&mut self) -> Result<SourceFnDef, String> {
        let name = self.expect_ident_name()?;
        self.expect_sym("(")?;
        let mut params = Vec::new();
        while !self.eat_sym(")") {
            let pname = self.expect_ident_name()?;
            let ty = if self.eat_sym(":") {
                self.parse_type_tokens()
            } else {
                None
            };
            while !matches!(self.peek(), None | Some(Tok::Sym("," | ")"))) {
                self.pos += 1;
            }
            params.push((pname, ty));
            let _ = self.eat_sym(",");
        }
        let ret_type = if self.eat_sym(":") {
            self.parse_type_tokens()
        } else {
            None
        };
        while !matches!(self.peek(), None | Some(Tok::Sym("{"))) {
            self.pos += 1;
        }
        let body = self.parse_brace_block()?;
        Ok(SourceFnDef {
            name,
            params,
            ret_type,
            body,
        })
    }

    fn parse_c_fn(&mut self) -> Result<SourceFnDef, String> {
        while matches!(
            self.peek(),
            Some(Tok::Ident(w)) if matches!(w.as_str(), "static" | "inline" | "__inline__" | "extern" | "constexpr")
        ) {
            self.pos += 1;
        }
        let ret_type = if let Some(ty) = self.parse_type_tokens() {
            Some(ty)
        } else {
            let _ = self.eat_ident("struct");
            let _ = self.expect_ident_name()?;
            None
        };
        let name = self.expect_ident_name()?;
        if !self.eat_sym("(") {
            return Err(String::from("not a C function signature"));
        }
        let mut params = Vec::new();
        if self.eat_ident("void") {
            self.expect_sym(")")?;
        } else {
            while !self.eat_sym(")") {
                let _ = self.eat_ident("const");
                let ty = if let Some(t) = self.parse_type_tokens() {
                    Some(t)
                } else {
                    let _ = self.eat_ident("struct");
                    let _ = self.expect_ident_name()?;
                    None
                };
                let is_ptr = self.eat_sym("*");
                let pname = self.expect_ident_name()?;
                let mut is_arr = false;
                if self.eat_sym("[") {
                    is_arr = true;
                    while !self.eat_sym("]") {
                        if self.pos >= self.toks.len() {
                            return Err(String::from("unterminated C array parameter"));
                        }
                        self.pos += 1;
                    }
                }
                let final_ty = if is_ptr || is_arr { None } else { ty };
                params.push((pname, final_ty));
                if !self.eat_sym(",") {
                    self.expect_sym(")")?;
                    break;
                }
            }
        }
        if !matches!(self.peek(), Some(Tok::Sym("{"))) {
            return Err(String::from("prototype only"));
        }
        let body = self.parse_brace_block()?;
        Ok(SourceFnDef {
            name,
            params,
            ret_type,
            body,
        })
    }

    fn parse_python_block(&mut self) -> Result<Vec<Stmt>, String> {
        if !matches!(self.bump(), Some(Tok::Indent)) {
            return Err(String::from("expected indented Python block"));
        }
        let mut stmts = Vec::new();
        loop {
            self.skip_newlines();
            if matches!(self.peek(), Some(Tok::Dedent) | None) {
                if matches!(self.peek(), Some(Tok::Dedent)) {
                    self.pos += 1;
                }
                break;
            }
            stmts.push(self.parse_python_stmt()?);
        }
        Ok(stmts)
    }

    fn parse_python_stmt(&mut self) -> Result<Stmt, String> {
        if self.eat_ident("pass") {
            self.skip_newlines();
            return Ok(Stmt::Noop);
        }
        if self.eat_ident("return") {
            let e = self.parse_expr()?;
            self.skip_newlines();
            return Ok(Stmt::Return(e));
        }
        if self.eat_ident("assert") {
            let c = self.parse_expr()?;
            if self.eat_sym(",") {
                while !matches!(self.peek(), None | Some(Tok::Newline)) {
                    self.pos += 1;
                }
            }
            self.skip_newlines();
            return Ok(Stmt::Assert(c));
        }
        if self.eat_ident("if") {
            return self.parse_python_if_tail();
        }
        if self.eat_ident("match") {
            return self.parse_python_match();
        }
        if self.eat_ident("while") {
            let cond = self.parse_expr()?;
            self.expect_sym(":")?;
            self.skip_newlines();
            let body = self.parse_python_block()?;
            return Ok(Stmt::While { cond, body });
        }
        if self.eat_ident("for") {
            let var = self.expect_ident_name()?;
            if !self.eat_ident("in") {
                return Err(String::from("expected 'in' in Python for-loop"));
            }
            if !self.eat_ident("range") {
                return Err(String::from("only `for x in range(...)` is modeled"));
            }
            self.expect_sym("(")?;
            let mut rargs = Vec::new();
            while !self.eat_sym(")") {
                rargs.push(self.parse_expr()?);
                let _ = self.eat_sym(",");
            }
            let (start, end, step) = match rargs.len() {
                1 => (SExpr::Int(0, None), rargs.remove(0), None),
                2 => {
                    let s = rargs.remove(0);
                    let e = rargs.remove(0);
                    (s, e, None)
                }
                3 => {
                    let s = rargs.remove(0);
                    let e = rargs.remove(0);
                    let st = rargs.remove(0);
                    (s, e, Some(st))
                }
                _ => return Err(String::from("invalid range() argument count")),
            };
            self.expect_sym(":")?;
            self.skip_newlines();
            let body = self.parse_python_block()?;
            return Ok(Stmt::ForRange {
                var,
                start,
                end,
                inclusive: false,
                step,
                body,
            });
        }

        // Assignment, index assignment `arr[idx] = expr`, or annotated assignment `x [: int] = expr`
        if let Some(Tok::Ident(name)) = self.peek().cloned() {
            if matches!(self.peek_n(1), Some(Tok::Sym("["))) {
                let save = self.pos;
                self.pos += 2;
                if let Ok(index) = self.parse_expr() {
                    if self.eat_sym("]") && self.eat_sym("=") {
                        let rhs = self.parse_expr()?;
                        self.skip_newlines();
                        return Ok(Stmt::IndexAssign { name, index, rhs });
                    }
                }
                self.pos = save;
            }
            if matches!(self.peek_n(1), Some(Tok::Sym(":"))) {
                self.pos += 2;
                let ty = self.parse_type_tokens();
                self.expect_sym("=")?;
                let init = self.parse_expr()?;
                self.skip_newlines();
                return Ok(Stmt::Let { name, ty, init });
            }
            if let Some(Tok::Sym(op)) = self.peek_n(1) {
                let op = *op;
                if op == "=" {
                    self.pos += 2;
                    let rhs = self.parse_expr()?;
                    self.skip_newlines();
                    return Ok(Stmt::Assign {
                        name,
                        op: None,
                        rhs,
                    });
                }
                if matches!(op, "+=" | "-=" | "*=" | "&=" | "|=" | "^=" | "<<=" | ">>=") {
                    self.pos += 2;
                    let rhs = self.parse_expr()?;
                    self.skip_newlines();
                    return Ok(Stmt::Assign {
                        name,
                        op: Some(op),
                        rhs,
                    });
                }
            }
        }
        Err(format!(
            "unsupported Python statement near {:?}",
            self.peek()
        ))
    }

    fn parse_python_if_tail(&mut self) -> Result<Stmt, String> {
        let cond = self.parse_expr()?;
        self.expect_sym(":")?;
        self.skip_newlines();
        let then_body = self.parse_python_block()?;
        self.skip_newlines();
        let else_body = if self.eat_ident("elif") {
            vec![self.parse_python_if_tail()?]
        } else if self.eat_ident("else") {
            self.expect_sym(":")?;
            self.skip_newlines();
            self.parse_python_block()?
        } else {
            Vec::new()
        };
        Ok(Stmt::If {
            cond,
            then_body,
            else_body,
        })
    }

    fn parse_pat_int(&mut self) -> Result<i128, String> {
        let neg = self.eat_sym("-");
        let Some(&Tok::Int(v, _)) = self.peek() else {
            return Err(format!("expected integer pattern, found {:?}", self.peek()));
        };
        self.pos += 1;
        let signed_v = i128::try_from(v).map_err(|_| String::from("pattern int overflow"))?;
        Ok(if neg { -signed_v } else { signed_v })
    }

    fn parse_match_pattern(&mut self) -> Result<Option<MatchPat>, String> {
        if self.eat_ident("_") || self.eat_ident("else") {
            return Ok(None);
        }
        if let Some(&Tok::Bool(b)) = self.peek() {
            self.pos += 1;
            return Ok(Some(MatchPat::Bool(b)));
        }
        let lo = self.parse_pat_int()?;
        if self.eat_sym("..=") || self.eat_sym("...") {
            let hi = self.parse_pat_int()?;
            return Ok(Some(MatchPat::Range(lo, hi)));
        }
        Ok(Some(MatchPat::Int(lo)))
    }

    pub(super) fn pat_cond_expr(scrutinee: &SExpr, pats: &[MatchPat]) -> SExpr {
        let mut iter = pats.iter().map(|p| match *p {
            MatchPat::Bool(b) => {
                SExpr::Binary("==", Box::new(scrutinee.clone()), Box::new(SExpr::Bool(b)))
            }
            MatchPat::Int(v) => {
                let lit = if v < 0 {
                    SExpr::Unary("-", Box::new(SExpr::Int(v.unsigned_abs(), None)))
                } else {
                    SExpr::Int(v as u128, None)
                };
                SExpr::Binary("==", Box::new(scrutinee.clone()), Box::new(lit))
            }
            MatchPat::Range(lo, hi) => {
                let lo_e = if lo < 0 {
                    SExpr::Unary("-", Box::new(SExpr::Int(lo.unsigned_abs(), None)))
                } else {
                    SExpr::Int(lo as u128, None)
                };
                let hi_e = if hi < 0 {
                    SExpr::Unary("-", Box::new(SExpr::Int(hi.unsigned_abs(), None)))
                } else {
                    SExpr::Int(hi as u128, None)
                };
                SExpr::Binary(
                    "&&",
                    Box::new(SExpr::Binary(
                        ">=",
                        Box::new(scrutinee.clone()),
                        Box::new(lo_e),
                    )),
                    Box::new(SExpr::Binary(
                        "<=",
                        Box::new(scrutinee.clone()),
                        Box::new(hi_e),
                    )),
                )
            }
        });
        let first = iter.next().unwrap_or(SExpr::Bool(false));
        iter.fold(first, |acc, e| {
            SExpr::Binary("||", Box::new(acc), Box::new(e))
        })
    }

    fn parse_python_match(&mut self) -> Result<Stmt, String> {
        let scrutinee = self.parse_expr()?;
        self.expect_sym(":")?;
        self.skip_newlines();
        if !matches!(self.bump(), Some(Tok::Indent)) {
            return Err(String::from("expected indented Python match block"));
        }
        let mut arms: Vec<(Vec<MatchPat>, Vec<Stmt>)> = Vec::new();
        let mut default_body: Option<Vec<Stmt>> = None;
        loop {
            self.skip_newlines();
            if matches!(self.peek(), Some(Tok::Dedent) | None) {
                if matches!(self.peek(), Some(Tok::Dedent)) {
                    self.pos += 1;
                }
                break;
            }
            if !self.eat_ident("case") {
                return Err(format!(
                    "expected 'case' in Python match, found {:?}",
                    self.peek()
                ));
            }
            let mut pats = Vec::new();
            let mut is_wild = false;
            loop {
                match self.parse_match_pattern()? {
                    Some(p) => pats.push(p),
                    None => is_wild = true,
                }
                if !self.eat_sym("|") {
                    break;
                }
            }
            self.expect_sym(":")?;
            self.skip_newlines();
            let body = self.parse_python_block()?;
            if is_wild {
                default_body = Some(body);
            } else {
                arms.push((pats, body));
            }
        }
        let mut cur_else = default_body.unwrap_or_else(|| vec![Stmt::Assert(SExpr::Bool(false))]);
        for (pats, body) in arms.into_iter().rev() {
            cur_else = vec![Stmt::If {
                cond: Self::pat_cond_expr(&scrutinee, &pats),
                then_body: body,
                else_body: cur_else,
            }];
        }
        Ok(cur_else.into_iter().next().unwrap_or(Stmt::Noop))
    }

    fn parse_c_switch(&mut self) -> Result<Stmt, String> {
        self.expect_sym("(")?;
        let scrutinee = self.parse_expr()?;
        self.expect_sym(")")?;
        self.expect_sym("{")?;
        let mut arms: Vec<(Vec<MatchPat>, Vec<Stmt>)> = Vec::new();
        let mut default_body: Option<Vec<Stmt>> = None;
        while !self.eat_sym("}") {
            if self.pos >= self.toks.len() {
                return Err(String::from("unterminated switch block"));
            }
            let mut pats = Vec::new();
            let mut is_default = false;
            loop {
                if self.eat_ident("case") {
                    if let Some(p) = self.parse_match_pattern()? {
                        pats.push(p);
                    }
                    self.expect_sym(":")?;
                } else if self.eat_ident("default") {
                    is_default = true;
                    self.expect_sym(":")?;
                } else {
                    break;
                }
            }
            if pats.is_empty() && !is_default {
                return Err(format!(
                    "expected 'case' or 'default' in switch, found {:?}",
                    self.peek()
                ));
            }
            let mut body = Vec::new();
            let mut terminated = false;
            while !matches!(self.peek(), None | Some(Tok::Sym("}")))
                && !matches!(self.peek(), Some(Tok::Ident(w)) if w == "case" || w == "default")
            {
                if self.eat_ident("break") {
                    let _ = self.eat_sym(";");
                    terminated = true;
                    break;
                }
                let st = self.parse_brace_stmt()?;
                if matches!(st, Stmt::Return(_)) {
                    terminated = true;
                }
                body.push(st);
            }
            if !terminated && !is_default && !matches!(self.peek(), Some(Tok::Sym("}"))) {
                return Err(String::from(
                    "non-empty switch fallthrough without break/return is not modeled",
                ));
            }
            if is_default {
                default_body = Some(body);
            } else {
                arms.push((pats, body));
            }
        }
        let mut cur_else = default_body.unwrap_or_else(|| vec![Stmt::Assert(SExpr::Bool(false))]);
        for (pats, body) in arms.into_iter().rev() {
            cur_else = vec![Stmt::If {
                cond: Self::pat_cond_expr(&scrutinee, &pats),
                then_body: body,
                else_body: cur_else,
            }];
        }
        Ok(cur_else.into_iter().next().unwrap_or(Stmt::Noop))
    }

    fn parse_brace_block(&mut self) -> Result<Vec<Stmt>, String> {
        self.expect_sym("{")?;
        let mut stmts = Vec::new();
        while !self.eat_sym("}") {
            if self.pos >= self.toks.len() {
                return Err(String::from("unterminated '{' block"));
            }
            if self.eat_sym(";") {
                continue;
            }
            stmts.push(self.parse_brace_stmt()?);
        }
        Ok(stmts)
    }

    fn parse_brace_stmt(&mut self) -> Result<Stmt, String> {
        if self.eat_ident("return") {
            let e = self.parse_expr()?;
            let _ = self.eat_sym(";");
            return Ok(Stmt::Return(e));
        }
        if self.eat_ident("if") {
            return self.parse_brace_if();
        }
        if matches!(
            self.lang,
            SourceLang::C | SourceLang::Cpp | SourceLang::TypeScript
        ) && self.eat_ident("switch")
        {
            return self.parse_c_switch();
        }
        if self.eat_ident("while") {
            let cond = if self.lang != SourceLang::Rust {
                self.expect_sym("(")?;
                let c = self.parse_expr()?;
                self.expect_sym(")")?;
                c
            } else {
                self.parse_expr()?
            };
            let body = self.parse_brace_block()?;
            return Ok(Stmt::While { cond, body });
        }
        if self.eat_ident("for") {
            return self.parse_brace_for();
        }
        if self.eat_ident("assert") {
            let _ = self.eat_sym("!");
            self.expect_sym("(")?;
            let c = self.parse_expr()?;
            while self.eat_sym(",") {
                // Skip optional message args in assert!
                let _ = self.parse_expr();
            }
            self.expect_sym(")")?;
            let _ = self.eat_sym(";");
            return Ok(Stmt::Assert(c));
        }

        // Local declarations: `let [mut] x [: T | [T; N]] = e;`, `const/var x [: T] = e;`
        if matches!(
            self.peek(),
            Some(Tok::Ident(kw)) if matches!(kw.as_str(), "let" | "var" | "const")
        ) {
            self.pos += 1;
            let _ = self.eat_ident("mut");
            let name = self.expect_ident_name()?;
            let ty = if self.eat_sym(":") {
                if matches!(self.peek(), Some(Tok::Sym("["))) {
                    self.pos += 1;
                    let elem_ty = self.parse_type_tokens();
                    while !matches!(self.peek(), None | Some(Tok::Sym("]"))) {
                        self.pos += 1;
                    }
                    let _ = self.eat_sym("]");
                    elem_ty
                } else {
                    self.parse_type_tokens()
                }
            } else {
                None
            };
            self.expect_sym("=")?;
            let init = self.parse_expr()?;
            let _ = self.eat_sym(";");
            return Ok(Stmt::Let { name, ty, init });
        }

        // C/C++ typed local declaration: `uint64_t acc = 0;` or `uint64_t arr[4] = {1, 2, 3, 4};`
        if self.lang.is_c_like() {
            let save = self.pos;
            if let Some(ty) = self.parse_type_tokens() {
                if let Some(Tok::Ident(name)) = self.peek().cloned() {
                    self.pos += 1;
                    if self.eat_sym("[") {
                        while !matches!(self.peek(), None | Some(Tok::Sym("]"))) {
                            self.pos += 1;
                        }
                        if self.eat_sym("]") && self.eat_sym("=") && self.eat_sym("{") {
                            let mut elems = Vec::new();
                            while !self.eat_sym("}") {
                                elems.push(self.parse_expr()?);
                                let _ = self.eat_sym(",");
                            }
                            let _ = self.eat_sym(";");
                            return Ok(Stmt::Let {
                                name,
                                ty: Some(ty),
                                init: SExpr::ArrayLit(elems),
                            });
                        }
                    } else if self.eat_sym("=") {
                        let init = self.parse_expr()?;
                        let _ = self.eat_sym(";");
                        return Ok(Stmt::Let {
                            name,
                            ty: Some(ty),
                            init,
                        });
                    }
                }
            }
            self.pos = save;
        }

        // Deref assignment `*p = rhs;` / `*p += rhs;` (Rust `&mut T` / C `T *p` mutable scalar params)
        if matches!(self.peek(), Some(Tok::Sym("*"))) {
            if let Some(Tok::Ident(name)) = self.peek_n(1).cloned() {
                if let Some(Tok::Sym(op)) = self.peek_n(2) {
                    let op = *op;
                    if op == "=" {
                        self.pos += 3;
                        let rhs = self.parse_expr()?;
                        let _ = self.eat_sym(";");
                        return Ok(Stmt::Assign {
                            name,
                            op: None,
                            rhs,
                        });
                    }
                    if matches!(op, "+=" | "-=" | "*=" | "&=" | "|=" | "^=" | "<<=" | ">>=") {
                        self.pos += 3;
                        let rhs = self.parse_expr()?;
                        let _ = self.eat_sym(";");
                        return Ok(Stmt::Assign {
                            name,
                            op: Some(op),
                            rhs,
                        });
                    }
                }
            }
        }

        // Field assignment `s.field = rhs;` / `s->field = rhs;`, Index assignment `arr[idx] = rhs;`,
        // or scalar assignment `x = e;` / `x += e;` / `x++`
        if let Some(Tok::Ident(name)) = self.peek().cloned() {
            if matches!(self.peek_n(1), Some(Tok::Sym("." | "->"))) {
                if let Some(Tok::Ident(field)) = self.peek_n(2).cloned() {
                    if let Some(Tok::Sym(op)) = self.peek_n(3) {
                        let op = *op;
                        if op == "=" {
                            self.pos += 4;
                            let rhs = self.parse_expr()?;
                            let _ = self.eat_sym(";");
                            return Ok(Stmt::FieldAssign {
                                name,
                                field,
                                op: None,
                                rhs,
                            });
                        }
                        if matches!(op, "+=" | "-=" | "*=" | "&=" | "|=" | "^=" | "<<=" | ">>=") {
                            self.pos += 4;
                            let rhs = self.parse_expr()?;
                            let _ = self.eat_sym(";");
                            return Ok(Stmt::FieldAssign {
                                name,
                                field,
                                op: Some(op),
                                rhs,
                            });
                        }
                    }
                }
            }
            if matches!(self.peek_n(1), Some(Tok::Sym("["))) {
                let save = self.pos;
                self.pos += 2;
                if let Ok(index) = self.parse_expr() {
                    if self.eat_sym("]") && self.eat_sym("=") {
                        let rhs = self.parse_expr()?;
                        let _ = self.eat_sym(";");
                        return Ok(Stmt::IndexAssign { name, index, rhs });
                    }
                }
                self.pos = save;
            }
            if let Some(Tok::Sym(op)) = self.peek_n(1) {
                let op = *op;
                if op == "=" {
                    self.pos += 2;
                    let rhs = self.parse_expr()?;
                    let _ = self.eat_sym(";");
                    return Ok(Stmt::Assign {
                        name,
                        op: None,
                        rhs,
                    });
                }
                if matches!(op, "+=" | "-=" | "*=" | "&=" | "|=" | "^=" | "<<=" | ">>=") {
                    self.pos += 2;
                    let rhs = self.parse_expr()?;
                    let _ = self.eat_sym(";");
                    return Ok(Stmt::Assign {
                        name,
                        op: Some(op),
                        rhs,
                    });
                }
                if op == "+" && matches!(self.peek_n(2), Some(Tok::Sym("+"))) {
                    self.pos += 3;
                    let _ = self.eat_sym(";");
                    return Ok(Stmt::Assign {
                        name,
                        op: Some("+="),
                        rhs: SExpr::Int(1, None),
                    });
                }
                if op == "-" && matches!(self.peek_n(2), Some(Tok::Sym("-"))) {
                    self.pos += 3;
                    let _ = self.eat_sym(";");
                    return Ok(Stmt::Assign {
                        name,
                        op: Some("-="),
                        rhs: SExpr::Int(1, None),
                    });
                }
            }
        }

        // Tail expression (Rust implicit return without `;`, or expression statement)
        let expr = self.parse_expr()?;
        if self.eat_sym(";") {
            Ok(Stmt::Noop)
        } else {
            Ok(Stmt::TailExpr(expr))
        }
    }

    fn parse_brace_if(&mut self) -> Result<Stmt, String> {
        let cond = if self.lang != SourceLang::Rust {
            self.expect_sym("(")?;
            let c = self.parse_expr()?;
            self.expect_sym(")")?;
            c
        } else {
            self.parse_expr()?
        };
        let then_body = if matches!(self.peek(), Some(Tok::Sym("{"))) {
            self.parse_brace_block()?
        } else {
            vec![self.parse_brace_stmt()?]
        };
        let else_body = if self.eat_ident("else") {
            if self.eat_ident("if") {
                vec![self.parse_brace_if()?]
            } else if matches!(self.peek(), Some(Tok::Sym("{"))) {
                self.parse_brace_block()?
            } else {
                vec![self.parse_brace_stmt()?]
            }
        } else {
            Vec::new()
        };
        Ok(Stmt::If {
            cond,
            then_body,
            else_body,
        })
    }

    fn parse_brace_for(&mut self) -> Result<Stmt, String> {
        if self.lang == SourceLang::Rust {
            let var = self.expect_ident_name()?;
            if !self.eat_ident("in") {
                return Err(String::from("expected 'in' in Rust for-loop"));
            }
            let start = self.parse_expr()?;
            let inclusive = if self.eat_sym("..=") {
                true
            } else if self.eat_sym("..") {
                false
            } else {
                return Err(String::from("only `for i in a..b` / `a..=b` is modeled"));
            };
            let end = self.parse_expr()?;
            let body = self.parse_brace_block()?;
            return Ok(Stmt::ForRange {
                var,
                start,
                end,
                inclusive,
                step: None,
                body,
            });
        }
        // C/C++/TS `for (init; cond; step) { body }` -> desugar into `{ init; while (cond) { body; step; } }`
        self.expect_sym("(")?;
        let init_stmt = if self.eat_sym(";") {
            Stmt::Noop
        } else {
            self.parse_brace_stmt()?
        };
        let cond = if self.eat_sym(";") {
            SExpr::Bool(true)
        } else {
            let c = self.parse_expr()?;
            self.expect_sym(";")?;
            c
        };
        let step_stmt = if self.eat_sym(")") {
            Stmt::Noop
        } else {
            let st = self.parse_brace_stmt()?;
            self.expect_sym(")")?;
            st
        };
        let mut body = self.parse_brace_block()?;
        body.push(step_stmt);
        Ok(Stmt::If {
            cond: SExpr::Bool(true),
            then_body: vec![init_stmt, Stmt::While { cond, body }],
            else_body: Vec::new(),
        })
    }

    // Precedence climbing expression parser
    fn parse_expr(&mut self) -> Result<SExpr, String> {
        self.parse_ternary()
    }

    fn parse_ternary(&mut self) -> Result<SExpr, String> {
        let e = self.parse_or()?;
        // C/TS `cond ? then_e : else_e`
        if self.eat_sym("?") {
            let then_e = self.parse_expr()?;
            self.expect_sym(":")?;
            let else_e = self.parse_expr()?;
            return Ok(SExpr::Ternary {
                cond: Box::new(e),
                then_e: Box::new(then_e),
                else_e: Box::new(else_e),
            });
        }
        // Python `then_e if cond else else_e`
        if self.lang == SourceLang::Python && self.eat_ident("if") {
            let cond = self.parse_or()?;
            if !self.eat_ident("else") {
                return Err(String::from("expected 'else' in Python ternary expression"));
            }
            let else_e = self.parse_expr()?;
            return Ok(SExpr::Ternary {
                cond: Box::new(cond),
                then_e: Box::new(e),
                else_e: Box::new(else_e),
            });
        }
        Ok(e)
    }

    fn parse_or(&mut self) -> Result<SExpr, String> {
        let mut lhs = self.parse_and()?;
        while self.eat_sym("||") || (self.lang == SourceLang::Python && self.eat_ident("or")) {
            let rhs = self.parse_and()?;
            lhs = SExpr::Binary("||", Box::new(lhs), Box::new(rhs));
        }
        Ok(lhs)
    }

    fn parse_and(&mut self) -> Result<SExpr, String> {
        let mut lhs = self.parse_bitor()?;
        while self.eat_sym("&&") || (self.lang == SourceLang::Python && self.eat_ident("and")) {
            let rhs = self.parse_bitor()?;
            lhs = SExpr::Binary("&&", Box::new(lhs), Box::new(rhs));
        }
        Ok(lhs)
    }

    fn parse_bitor(&mut self) -> Result<SExpr, String> {
        let mut lhs = self.parse_bitxor()?;
        while self.eat_sym("|") {
            let rhs = self.parse_bitxor()?;
            lhs = SExpr::Binary("|", Box::new(lhs), Box::new(rhs));
        }
        Ok(lhs)
    }

    fn parse_bitxor(&mut self) -> Result<SExpr, String> {
        let mut lhs = self.parse_bitand()?;
        while self.eat_sym("^") {
            let rhs = self.parse_bitand()?;
            lhs = SExpr::Binary("^", Box::new(lhs), Box::new(rhs));
        }
        Ok(lhs)
    }

    fn parse_bitand(&mut self) -> Result<SExpr, String> {
        let mut lhs = self.parse_eq()?;
        while self.eat_sym("&") {
            let rhs = self.parse_eq()?;
            lhs = SExpr::Binary("&", Box::new(lhs), Box::new(rhs));
        }
        Ok(lhs)
    }

    fn parse_eq(&mut self) -> Result<SExpr, String> {
        let mut lhs = self.parse_cmp()?;
        loop {
            let op = if self.eat_sym("===") || self.eat_sym("==") {
                "=="
            } else if self.eat_sym("!==") || self.eat_sym("!=") {
                "!="
            } else {
                break;
            };
            let rhs = self.parse_cmp()?;
            lhs = SExpr::Binary(op, Box::new(lhs), Box::new(rhs));
        }
        Ok(lhs)
    }

    fn parse_cmp(&mut self) -> Result<SExpr, String> {
        let mut lhs = self.parse_shift()?;
        loop {
            let op = if self.eat_sym("<=") {
                "<="
            } else if self.eat_sym(">=") {
                ">="
            } else if self.eat_sym("<") {
                "<"
            } else if self.eat_sym(">") {
                ">"
            } else {
                break;
            };
            let rhs = self.parse_shift()?;
            lhs = SExpr::Binary(op, Box::new(lhs), Box::new(rhs));
        }
        Ok(lhs)
    }

    fn parse_shift(&mut self) -> Result<SExpr, String> {
        let mut lhs = self.parse_add()?;
        loop {
            let op = if self.eat_sym("<<") {
                "<<"
            } else if self.eat_sym(">>") {
                ">>"
            } else {
                break;
            };
            let rhs = self.parse_add()?;
            lhs = SExpr::Binary(op, Box::new(lhs), Box::new(rhs));
        }
        Ok(lhs)
    }

    fn parse_add(&mut self) -> Result<SExpr, String> {
        let mut lhs = self.parse_mul()?;
        loop {
            let op = if self.eat_sym("+%") {
                "+%"
            } else if self.eat_sym("-%") {
                "-%"
            } else if self.eat_sym("+") {
                "+"
            } else if self.eat_sym("-") {
                "-"
            } else {
                break;
            };
            let rhs = self.parse_mul()?;
            lhs = SExpr::Binary(op, Box::new(lhs), Box::new(rhs));
        }
        Ok(lhs)
    }

    fn parse_mul(&mut self) -> Result<SExpr, String> {
        let mut lhs = self.parse_cast()?;
        loop {
            let op = if self.eat_sym("*%") {
                "*%"
            } else if self.eat_sym("//") {
                "//"
            } else if self.eat_sym("*") {
                "*"
            } else if self.eat_sym("/") {
                "/"
            } else if self.eat_sym("%") {
                "%"
            } else {
                break;
            };
            let rhs = self.parse_cast()?;
            lhs = SExpr::Binary(op, Box::new(lhs), Box::new(rhs));
        }
        Ok(lhs)
    }

    fn parse_cast(&mut self) -> Result<SExpr, String> {
        let mut expr = self.parse_unary()?;
        while self.lang == SourceLang::Rust && self.eat_ident("as") {
            let ty = self
                .parse_type_tokens()
                .ok_or_else(|| String::from("unsupported Rust `as` cast target type"))?;
            expr = SExpr::Cast(Box::new(expr), ty);
        }
        Ok(expr)
    }

    fn parse_unary(&mut self) -> Result<SExpr, String> {
        if self.eat_sym("-") {
            return Ok(SExpr::Unary("-", Box::new(self.parse_unary()?)));
        }
        if self.eat_sym("!") || (self.lang == SourceLang::Python && self.eat_ident("not")) {
            return Ok(SExpr::Unary("!", Box::new(self.parse_unary()?)));
        }
        if self.eat_sym("~") {
            return Ok(SExpr::Unary("~", Box::new(self.parse_unary()?)));
        }
        // Dereference `*p` for mutable scalar ref/pointer params (`&mut T` / `T *p`)
        if matches!(
            self.lang,
            SourceLang::Rust | SourceLang::C | SourceLang::Cpp
        ) && self.eat_sym("*")
        {
            return self.parse_unary();
        }
        // C/C++ prefix cast `(uint64_t)x`
        if self.lang.is_c_like() && matches!(self.peek(), Some(Tok::Sym("("))) {
            let save = self.pos;
            self.pos += 1;
            if let Some(ty) = self.parse_type_tokens() {
                if self.eat_sym(")") {
                    let inner = self.parse_unary()?;
                    return Ok(SExpr::Cast(Box::new(inner), ty));
                }
            }
            self.pos = save;
        }
        self.parse_postfix()
    }

    fn parse_postfix(&mut self) -> Result<SExpr, String> {
        let mut expr = self.parse_primary()?;
        loop {
            if self.eat_sym(".") || (self.lang.is_c_like() && self.eat_sym("->")) {
                if let Some(&Tok::Int(tidx, _)) = self.peek() {
                    self.pos += 1;
                    expr = SExpr::FieldAccess {
                        base: Box::new(expr),
                        field: tidx.to_string(),
                    };
                    continue;
                }
                let method = self.expect_ident_name()?;
                if !self.eat_sym("(") {
                    if method == "length" && self.lang == SourceLang::TypeScript {
                        expr = SExpr::MethodCall {
                            recv: Box::new(expr),
                            method: String::from("len"),
                            args: Vec::new(),
                        };
                        continue;
                    }
                    expr = SExpr::FieldAccess {
                        base: Box::new(expr),
                        field: method,
                    };
                    continue;
                }
                let mut args = Vec::new();
                while !self.eat_sym(")") {
                    args.push(self.parse_expr()?);
                    let _ = self.eat_sym(",");
                }
                expr = SExpr::MethodCall {
                    recv: Box::new(expr),
                    method,
                    args,
                };
            } else if self.eat_sym("[") {
                let idx = self.parse_expr()?;
                self.expect_sym("]")?;
                expr = SExpr::Index {
                    base: Box::new(expr),
                    index: Box::new(idx),
                };
            } else {
                break;
            }
        }
        Ok(expr)
    }

    fn parse_rust_zig_match_expr(&mut self, is_zig: bool) -> Result<SExpr, String> {
        let scrutinee = if is_zig {
            self.expect_sym("(")?;
            let s = self.parse_expr()?;
            self.expect_sym(")")?;
            s
        } else {
            self.parse_expr()?
        };
        self.expect_sym("{")?;
        let mut arms = Vec::new();
        let mut default_arm = None;
        while !self.eat_sym("}") {
            if self.pos >= self.toks.len() {
                return Err(String::from("unterminated match/switch expression"));
            }
            let mut pats = Vec::new();
            let mut is_wild = false;
            loop {
                match self.parse_match_pattern()? {
                    Some(p) => pats.push(p),
                    None => is_wild = true,
                }
                let more = if is_zig {
                    self.eat_sym(",")
                } else {
                    self.eat_sym("|")
                };
                if !more {
                    break;
                }
            }
            self.expect_sym("=>")?;
            let arm_expr = if matches!(self.peek(), Some(Tok::Sym("{"))) {
                self.parse_block_expr()?
            } else {
                self.parse_expr()?
            };
            let _ = self.eat_sym(",");
            if is_wild {
                default_arm = Some(Box::new(arm_expr));
            } else {
                arms.push((pats, arm_expr));
            }
        }
        Ok(SExpr::Match {
            scrutinee: Box::new(scrutinee),
            arms,
            default_arm,
        })
    }

    fn parse_primary(&mut self) -> Result<SExpr, String> {
        if let Some(&Tok::Int(v, hint)) = self.peek() {
            self.pos += 1;
            return Ok(SExpr::Int(v, hint));
        }
        if let Some(&Tok::Bool(b)) = self.peek() {
            self.pos += 1;
            return Ok(SExpr::Bool(b));
        }
        if self.eat_sym("(") {
            let first = self.parse_expr()?;
            if self.eat_sym(",") {
                let mut elems = vec![first];
                while !self.eat_sym(")") {
                    elems.push(self.parse_expr()?);
                    let _ = self.eat_sym(",");
                }
                return Ok(SExpr::TupleLit(elems));
            }
            self.expect_sym(")")?;
            return Ok(first);
        }
        // Zig anonymous struct literal `.{ .field = val, ... }`
        if self.lang == SourceLang::Zig
            && matches!(self.peek(), Some(Tok::Sym(".")))
            && matches!(self.peek_n(1), Some(Tok::Sym("{")))
        {
            self.pos += 2;
            let mut fields = Vec::new();
            while !self.eat_sym("}") {
                let _ = self.eat_sym(".");
                let fname = self.expect_ident_name()?;
                self.expect_sym("=")?;
                let fval = self.parse_expr()?;
                fields.push((fname, fval));
                let _ = self.eat_sym(",");
            }
            return Ok(SExpr::StructLit(fields));
        }
        // Array literal `[e0, e1, ...]` or Rust repeat `[init; N]`
        if self.eat_sym("[") {
            if self.eat_sym("]") {
                return Ok(SExpr::ArrayLit(Vec::new()));
            }
            let first = self.parse_expr()?;
            if self.eat_sym(";") {
                let Some(&Tok::Int(cnt, _)) = self.peek() else {
                    return Err(String::from(
                        "array repeat length must be an integer constant",
                    ));
                };
                self.pos += 1;
                self.expect_sym("]")?;
                let len = usize::try_from(cnt)
                    .ok()
                    .filter(|&n| n <= MAX_ARRAY_LEN)
                    .ok_or_else(|| {
                        format!("array length {cnt} exceeds MAX_ARRAY_LEN ({MAX_ARRAY_LEN})")
                    })?;
                return Ok(SExpr::ArrayRepeat(Box::new(first), len));
            }
            let mut elems = vec![first];
            while self.eat_sym(",") {
                if matches!(self.peek(), Some(Tok::Sym("]"))) {
                    break;
                }
                elems.push(self.parse_expr()?);
            }
            self.expect_sym("]")?;
            if elems.len() > MAX_ARRAY_LEN {
                return Err(format!(
                    "array literal length exceeds MAX_ARRAY_LEN ({MAX_ARRAY_LEN})"
                ));
            }
            return Ok(SExpr::ArrayLit(elems));
        }
        // Rust `match` / Zig `switch` expression
        if self.lang == SourceLang::Rust && self.eat_ident("match") {
            return self.parse_rust_zig_match_expr(false);
        }
        if self.lang == SourceLang::Zig && self.eat_ident("switch") {
            return self.parse_rust_zig_match_expr(true);
        }
        // Zig built-in `@as(T, expr)` / `@intCast(expr)`
        if self.lang == SourceLang::Zig && self.eat_sym("@") {
            let builtin = self.expect_ident_name()?;
            self.expect_sym("(")?;
            if builtin == "as" {
                let ty = self
                    .parse_type_tokens()
                    .ok_or_else(|| String::from("unsupported Zig @as target type"))?;
                self.expect_sym(",")?;
                let inner = self.parse_expr()?;
                self.expect_sym(")")?;
                return Ok(SExpr::Cast(Box::new(inner), ty));
            }
            return Err(format!("unsupported Zig builtin '@{builtin}'"));
        }
        // Rust / Zig `if cond { ... } else { ... }` expression
        if matches!(self.lang, SourceLang::Rust | SourceLang::Zig) && self.eat_ident("if") {
            let cond = if self.lang == SourceLang::Zig {
                self.expect_sym("(")?;
                let c = self.parse_expr()?;
                self.expect_sym(")")?;
                c
            } else {
                self.parse_expr()?
            };
            let then_e = self.parse_block_expr()?;
            if !self.eat_ident("else") {
                return Err(String::from("if-expression requires an else branch"));
            }
            let else_e = if matches!(self.peek(), Some(Tok::Ident(w)) if w == "if") {
                self.parse_primary()?
            } else {
                self.parse_block_expr()?
            };
            return Ok(SExpr::Ternary {
                cond: Box::new(cond),
                then_e: Box::new(then_e),
                else_e: Box::new(else_e),
            });
        }
        // Rust / Zig block expression `{ ... }`
        if matches!(self.lang, SourceLang::Rust | SourceLang::Zig)
            && matches!(self.peek(), Some(Tok::Sym("{")))
        {
            return self.parse_block_expr();
        }
        if let Some(Tok::Ident(name)) = self.peek().cloned() {
            self.pos += 1;
            // Handle Rust `u64::MAX`/`MIN` OR cross-module `helper::fn_name(...)` calls
            if matches!(self.lang, SourceLang::Rust | SourceLang::Cpp) && self.eat_sym("::") {
                let member = self.expect_ident_name()?;
                if self.lang == SourceLang::Rust {
                    if let Some(ty) = SymType::parse(&name, self.lang) {
                        if let Some((lo, hi)) = type_bounds(&name.to_ascii_lowercase()) {
                            match member.as_str() {
                                "MAX" => return Ok(SExpr::Int(hi as u128, Some(ty))),
                                "MIN" if lo >= 0 => return Ok(SExpr::Int(lo as u128, Some(ty))),
                                "MIN" => {
                                    return Ok(SExpr::Unary(
                                        "-",
                                        Box::new(SExpr::Int(lo.unsigned_abs(), Some(ty))),
                                    ));
                                }
                                _ => {}
                            }
                        }
                    }
                }
                if self.eat_sym("(") {
                    let mut args = Vec::new();
                    while !self.eat_sym(")") {
                        args.push(self.parse_expr()?);
                        let _ = self.eat_sym(",");
                    }
                    return Ok(SExpr::Call {
                        name: format!("{name}::{member}"),
                        args,
                    });
                }
                return Err(format!("unsupported path '{name}::{member}'"));
            }
            if self.eat_sym("(") {
                let mut args = Vec::new();
                while !self.eat_sym(")") {
                    args.push(self.parse_expr()?);
                    let _ = self.eat_sym(",");
                }
                return Ok(SExpr::Call { name, args });
            }
            // Rust/Zig struct literal `CapRights { rights: r, badge: b }` (distinguished by `{ ident :`)
            if matches!(self.lang, SourceLang::Rust | SourceLang::Zig)
                && matches!(self.peek(), Some(Tok::Sym("{")))
                && matches!(self.peek_n(1), Some(Tok::Ident(_)))
                && matches!(self.peek_n(2), Some(Tok::Sym(":")))
            {
                self.pos += 1;
                let mut fields = Vec::new();
                while !self.eat_sym("}") {
                    let fname = self.expect_ident_name()?;
                    let fval = if self.eat_sym(":") {
                        self.parse_expr()?
                    } else {
                        SExpr::Var(fname.clone())
                    };
                    fields.push((fname, fval));
                    let _ = self.eat_sym(",");
                }
                return Ok(SExpr::StructLit(fields));
            }
            return Ok(SExpr::Var(name));
        }
        Err(format!("unexpected expression token {:?}", self.peek()))
    }

    fn parse_block_expr(&mut self) -> Result<SExpr, String> {
        let mut stmts = self.parse_brace_block()?;
        let tail = match stmts.pop() {
            Some(Stmt::TailExpr(e)) => Some(Box::new(e)),
            Some(other) => {
                stmts.push(other);
                None
            }
            None => None,
        };
        Ok(SExpr::Block { stmts, tail })
    }
}
