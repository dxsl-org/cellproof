// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Pure-Rust (`no_std + alloc`) predicate AST, deterministic boundary non-vacuity search
//! (`witness_sat`), and `WeakSpec` preflight warning detector.

use alloc::boxed::Box;
use alloc::collections::BTreeMap;
use alloc::collections::BTreeSet;
use alloc::format;
use alloc::string::String;
use alloc::vec;
use alloc::vec::Vec;

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ContractSpec {
    pub function: String,
    pub params: BTreeMap<String, String>,
    pub requires_expr: String,
    pub ensures_expr: String,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Val {
    Int(i128),
    Bool(bool),
    Str(String),
}

impl Val {
    pub fn display_value(&self) -> String {
        match self {
            Self::Int(v) => format!("{v}"),
            Self::Bool(b) => String::from(if *b { "true" } else { "false" }),
            Self::Str(s) => format!("{s:?}"),
        }
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct VacuityResult {
    pub function: String,
    pub satisfiable: bool,
    pub witness: Option<BTreeMap<String, Val>>,
    pub engine: String,
    pub reason: String,
    pub weak_spec_warning: Option<String>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Expr {
    Int(i128),
    Bool(bool),
    Str(String),
    Var(String),
    Unary(UnaryOp, Box<Expr>),
    Binary(BinaryOp, Box<Expr>, Box<Expr>),
    Call(String, Vec<Expr>),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum UnaryOp {
    Not,
    Neg,
    BitNot,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum BinaryOp {
    Implies,
    Or,
    And,
    Eq,
    Ne,
    Lt,
    Le,
    Gt,
    Ge,
    BitOr,
    BitXor,
    BitAnd,
    Shl,
    Shr,
    Add,
    Sub,
    Mul,
    Div,
    Mod,
}

#[derive(Clone, Debug, PartialEq, Eq)]
enum Tok {
    Int(i128),
    Str(String),
    Ident(String),
    LParen,
    RParen,
    LBracket,
    RBracket,
    Dot,
    Comma,
    Implies,
    Or,
    And,
    Not,
    Eq,
    Ne,
    Lt,
    Le,
    Gt,
    Ge,
    BitOr,
    BitXor,
    BitAnd,
    BitNot,
    Shl,
    Shr,
    Plus,
    Minus,
    Star,
    Slash,
    Percent,
}

fn tokenize(input: &str) -> Result<Vec<Tok>, String> {
    let bytes = input.as_bytes();
    let n = bytes.len();
    let mut i = 0usize;
    let mut out = Vec::new();

    while i < n {
        let b = bytes[i];
        if b.is_ascii_whitespace() {
            i += 1;
            continue;
        }
        if b == b'(' {
            out.push(Tok::LParen);
            i += 1;
        } else if b == b')' {
            out.push(Tok::RParen);
            i += 1;
        } else if b == b'[' {
            out.push(Tok::LBracket);
            i += 1;
        } else if b == b']' {
            out.push(Tok::RBracket);
            i += 1;
        } else if b == b'.' {
            out.push(Tok::Dot);
            i += 1;
        } else if b == b',' {
            out.push(Tok::Comma);
            i += 1;
        } else if b == b'+' {
            out.push(Tok::Plus);
            i += 1;
        } else if b == b'-' {
            out.push(Tok::Minus);
            i += 1;
        } else if b == b'*' {
            out.push(Tok::Star);
            i += 1;
        } else if b == b'/' {
            if i + 1 < n && bytes[i + 1] == b'/' {
                i += 2;
            } else {
                i += 1;
            }
            out.push(Tok::Slash);
        } else if b == b'%' {
            out.push(Tok::Percent);
            i += 1;
        } else if b == b'~' {
            out.push(Tok::BitNot);
            i += 1;
        } else if b == b'^' {
            out.push(Tok::BitXor);
            i += 1;
        } else if b == b'&' {
            if i + 1 < n && bytes[i + 1] == b'&' {
                out.push(Tok::And);
                i += 2;
            } else {
                out.push(Tok::BitAnd);
                i += 1;
            }
        } else if b == b'|' {
            if i + 1 < n && bytes[i + 1] == b'|' {
                out.push(Tok::Or);
                i += 2;
            } else {
                out.push(Tok::BitOr);
                i += 1;
            }
        } else if b == b'=' {
            if i + 2 < n && bytes[i + 1] == b'=' && bytes[i + 2] == b'>' {
                out.push(Tok::Implies);
                i += 3;
            } else if i + 1 < n && bytes[i + 1] == b'=' {
                out.push(Tok::Eq);
                i += 2;
            } else {
                return Err(String::from("unexpected '=' in contract predicate"));
            }
        } else if b == b'!' {
            if i + 1 < n && bytes[i + 1] == b'=' {
                out.push(Tok::Ne);
                i += 2;
            } else {
                out.push(Tok::Not);
                i += 1;
            }
        } else if b == b'<' {
            if i + 1 < n && bytes[i + 1] == b'=' {
                out.push(Tok::Le);
                i += 2;
            } else if i + 1 < n && bytes[i + 1] == b'<' {
                out.push(Tok::Shl);
                i += 2;
            } else {
                out.push(Tok::Lt);
                i += 1;
            }
        } else if b == b'>' {
            if i + 1 < n && bytes[i + 1] == b'=' {
                out.push(Tok::Ge);
                i += 2;
            } else if i + 1 < n && bytes[i + 1] == b'>' {
                out.push(Tok::Shr);
                i += 2;
            } else {
                out.push(Tok::Gt);
                i += 1;
            }
        } else if b == b'"' || b == b'\'' {
            let q = b;
            i += 1;
            let mut s = String::new();
            while i < n && bytes[i] != q {
                if bytes[i] == b'\\' && i + 1 < n {
                    i += 1;
                    match bytes[i] {
                        b'n' => s.push('\n'),
                        b't' => s.push('\t'),
                        b'r' => s.push('\r'),
                        other => s.push(other as char),
                    }
                    i += 1;
                } else {
                    let ch = input[i..].chars().next().unwrap();
                    s.push(ch);
                    i += ch.len_utf8();
                }
            }
            if i >= n {
                return Err(String::from("unterminated string literal in predicate"));
            }
            i += 1;
            out.push(Tok::Str(s));
        } else if b.is_ascii_digit() {
            let start = i;
            if b == b'0' && i + 1 < n && matches!(bytes[i + 1], b'x' | b'X') {
                i += 2;
                let hex_start = i;
                while i < n && (bytes[i].is_ascii_hexdigit() || bytes[i] == b'_') {
                    i += 1;
                }
                let cleaned: String = input[hex_start..i].chars().filter(|&c| c != '_').collect();
                let v = i128::from_str_radix(&cleaned, 16)
                    .map_err(|_| String::from("invalid hex integer in predicate"))?;
                out.push(Tok::Int(v));
            } else {
                while i < n && (bytes[i].is_ascii_digit() || bytes[i] == b'_') {
                    i += 1;
                }
                let cleaned: String = input[start..i].chars().filter(|&c| c != '_').collect();
                let v = cleaned
                    .parse::<i128>()
                    .map_err(|_| String::from("invalid integer in predicate"))?;
                // Skip optional BigInt suffix `n`
                if i < n && bytes[i] == b'n' {
                    i += 1;
                }
                out.push(Tok::Int(v));
            }
        } else if b.is_ascii_alphabetic() || b == b'_' {
            let start = i;
            while i < n && (bytes[i].is_ascii_alphanumeric() || bytes[i] == b'_') {
                i += 1;
            }
            let ident = &input[start..i];
            match ident {
                "and" => out.push(Tok::And),
                "or" => out.push(Tok::Or),
                "not" => out.push(Tok::Not),
                _ => out.push(Tok::Ident(String::from(ident))),
            }
        } else {
            return Err(format!("unexpected character '{}' in predicate", b as char));
        }
    }
    Ok(out)
}

struct Parser {
    toks: Vec<Tok>,
    pos: usize,
}

impl Parser {
    fn peek(&self) -> Option<&Tok> {
        self.toks.get(self.pos)
    }

    fn next(&mut self) -> Option<Tok> {
        let t = self.toks.get(self.pos).cloned();
        if t.is_some() {
            self.pos += 1;
        }
        t
    }

    fn parse_implies(&mut self) -> Result<Expr, String> {
        let lhs = self.parse_or()?;
        if matches!(self.peek(), Some(Tok::Implies)) {
            self.next();
            let rhs = self.parse_implies()?;
            return Ok(Expr::Binary(
                BinaryOp::Implies,
                Box::new(lhs),
                Box::new(rhs),
            ));
        }
        Ok(lhs)
    }

    fn parse_or(&mut self) -> Result<Expr, String> {
        let mut lhs = self.parse_and()?;
        while matches!(self.peek(), Some(Tok::Or)) {
            self.next();
            let rhs = self.parse_and()?;
            lhs = Expr::Binary(BinaryOp::Or, Box::new(lhs), Box::new(rhs));
        }
        Ok(lhs)
    }

    fn parse_and(&mut self) -> Result<Expr, String> {
        let mut lhs = self.parse_not()?;
        while matches!(self.peek(), Some(Tok::And)) {
            self.next();
            let rhs = self.parse_not()?;
            lhs = Expr::Binary(BinaryOp::And, Box::new(lhs), Box::new(rhs));
        }
        Ok(lhs)
    }

    fn parse_not(&mut self) -> Result<Expr, String> {
        if matches!(self.peek(), Some(Tok::Not)) {
            self.next();
            let inner = self.parse_not()?;
            return Ok(Expr::Unary(UnaryOp::Not, Box::new(inner)));
        }
        self.parse_cmp()
    }

    fn parse_cmp(&mut self) -> Result<Expr, String> {
        let mut cur = self.parse_bitor()?;
        let mut conjuncts = Vec::new();
        while let Some(op) = match self.peek() {
            Some(Tok::Eq) => Some(BinaryOp::Eq),
            Some(Tok::Ne) => Some(BinaryOp::Ne),
            Some(Tok::Lt) => Some(BinaryOp::Lt),
            Some(Tok::Le) => Some(BinaryOp::Le),
            Some(Tok::Gt) => Some(BinaryOp::Gt),
            Some(Tok::Ge) => Some(BinaryOp::Ge),
            _ => None,
        } {
            self.next();
            let rhs = self.parse_bitor()?;
            let cmp = if matches!(op, BinaryOp::Eq | BinaryOp::Ne) {
                desugar_adt_cmp(op, cur.clone(), rhs.clone())?
            } else {
                Expr::Binary(op, Box::new(cur.clone()), Box::new(rhs.clone()))
            };
            conjuncts.push(cmp);
            cur = rhs;
        }
        if conjuncts.is_empty() {
            Ok(cur)
        } else {
            let mut iter = conjuncts.into_iter();
            let mut acc = iter.next().unwrap();
            for c in iter {
                acc = Expr::Binary(BinaryOp::And, Box::new(acc), Box::new(c));
            }
            Ok(acc)
        }
    }

    fn parse_bitor(&mut self) -> Result<Expr, String> {
        let mut lhs = self.parse_bitxor()?;
        while matches!(self.peek(), Some(Tok::BitOr)) {
            self.next();
            let rhs = self.parse_bitxor()?;
            lhs = Expr::Binary(BinaryOp::BitOr, Box::new(lhs), Box::new(rhs));
        }
        Ok(lhs)
    }

    fn parse_bitxor(&mut self) -> Result<Expr, String> {
        let mut lhs = self.parse_bitand()?;
        while matches!(self.peek(), Some(Tok::BitXor)) {
            self.next();
            let rhs = self.parse_bitand()?;
            lhs = Expr::Binary(BinaryOp::BitXor, Box::new(lhs), Box::new(rhs));
        }
        Ok(lhs)
    }

    fn parse_bitand(&mut self) -> Result<Expr, String> {
        let mut lhs = self.parse_shift()?;
        while matches!(self.peek(), Some(Tok::BitAnd)) {
            self.next();
            let rhs = self.parse_shift()?;
            lhs = Expr::Binary(BinaryOp::BitAnd, Box::new(lhs), Box::new(rhs));
        }
        Ok(lhs)
    }

    fn parse_shift(&mut self) -> Result<Expr, String> {
        let mut lhs = self.parse_add()?;
        while let Some(op) = match self.peek() {
            Some(Tok::Shl) => Some(BinaryOp::Shl),
            Some(Tok::Shr) => Some(BinaryOp::Shr),
            _ => None,
        } {
            self.next();
            let rhs = self.parse_add()?;
            lhs = Expr::Binary(op, Box::new(lhs), Box::new(rhs));
        }
        Ok(lhs)
    }

    fn parse_add(&mut self) -> Result<Expr, String> {
        let mut lhs = self.parse_mul()?;
        while let Some(op) = match self.peek() {
            Some(Tok::Plus) => Some(BinaryOp::Add),
            Some(Tok::Minus) => Some(BinaryOp::Sub),
            _ => None,
        } {
            self.next();
            let rhs = self.parse_mul()?;
            lhs = Expr::Binary(op, Box::new(lhs), Box::new(rhs));
        }
        Ok(lhs)
    }

    fn parse_mul(&mut self) -> Result<Expr, String> {
        let mut lhs = self.parse_unary()?;
        while let Some(op) = match self.peek() {
            Some(Tok::Star) => Some(BinaryOp::Mul),
            Some(Tok::Slash) => Some(BinaryOp::Div),
            Some(Tok::Percent) => Some(BinaryOp::Mod),
            _ => None,
        } {
            self.next();
            let rhs = self.parse_unary()?;
            lhs = Expr::Binary(op, Box::new(lhs), Box::new(rhs));
        }
        Ok(lhs)
    }

    fn parse_unary(&mut self) -> Result<Expr, String> {
        match self.peek() {
            Some(Tok::Plus) => {
                self.next();
                self.parse_unary()
            }
            Some(Tok::Minus) => {
                self.next();
                Ok(Expr::Unary(UnaryOp::Neg, Box::new(self.parse_unary()?)))
            }
            Some(Tok::BitNot) => {
                self.next();
                Ok(Expr::Unary(UnaryOp::BitNot, Box::new(self.parse_unary()?)))
            }
            _ => self.parse_postfix(),
        }
    }

    fn parse_postfix(&mut self) -> Result<Expr, String> {
        let mut expr = self.parse_primary()?;
        loop {
            match self.peek() {
                Some(Tok::Dot) => {
                    self.next();
                    let field = match self.next() {
                        Some(Tok::Ident(f)) => f,
                        Some(Tok::Int(idx)) if idx >= 0 => format!("{idx}"),
                        other => {
                            return Err(format!(
                                "expected field or tuple index after '.', got {other:?}"
                            ));
                        }
                    };
                    if matches!(
                        field.as_str(),
                        "len" | "is_some" | "is_none" | "is_ok" | "is_err" | "unwrap"
                    ) && matches!(self.peek(), Some(Tok::LParen))
                    {
                        self.next();
                        if !matches!(self.next(), Some(Tok::RParen)) {
                            return Err(format!("expected ')' after '.{field}('"));
                        }
                    }
                    expr = match field.as_str() {
                        "len" => Expr::Call(String::from("len"), vec![expr]),
                        "is_none" => Expr::Unary(
                            UnaryOp::Not,
                            Box::new(project_field_expr(expr, "is_some")?),
                        ),
                        "is_err" => {
                            Expr::Unary(UnaryOp::Not, Box::new(project_field_expr(expr, "is_ok")?))
                        }
                        "unwrap" | "ok" => project_field_expr(expr, "value")?,
                        _ => project_field_expr(expr, &field)?,
                    };
                }
                Some(Tok::LBracket) => {
                    self.next();
                    let idx_expr = self.parse_implies()?;
                    if !matches!(self.next(), Some(Tok::RBracket)) {
                        return Err(String::from("expected ']' after index expression"));
                    }
                    expr = make_index_expr(expr, idx_expr);
                }
                _ => break,
            }
        }
        Ok(expr)
    }

    fn parse_primary(&mut self) -> Result<Expr, String> {
        match self.next() {
            Some(Tok::Int(v)) => Ok(Expr::Int(v)),
            Some(Tok::Str(s)) => Ok(Expr::Str(s)),
            Some(Tok::Ident(name)) => {
                if name == "true" || name == "True" {
                    return Ok(Expr::Bool(true));
                }
                if name == "false" || name == "False" {
                    return Ok(Expr::Bool(false));
                }
                if (name == "None" || name == "null") && !matches!(self.peek(), Some(Tok::LParen)) {
                    return Ok(Expr::Call(String::from("None"), Vec::new()));
                }
                if matches!(self.peek(), Some(Tok::LParen)) {
                    if !matches!(
                        name.as_str(),
                        "len"
                            | "abs"
                            | "min"
                            | "max"
                            | "old"
                            | "index"
                            | "forall"
                            | "exists"
                            | "Some"
                            | "Ok"
                            | "Err"
                            | "wrap64"
                            | "wrapping_add"
                            | "wrapping_sub"
                            | "wrapping_mul"
                            | "floor_div"
                            | "floor_mod"
                    ) {
                        return Err(format!("disallowed call in contract predicate: {name}"));
                    }
                    self.next();
                    let mut args = Vec::new();
                    if !matches!(self.peek(), Some(Tok::RParen)) {
                        loop {
                            args.push(self.parse_implies()?);
                            if matches!(self.peek(), Some(Tok::Comma)) {
                                self.next();
                            } else {
                                break;
                            }
                        }
                    }
                    if !matches!(self.next(), Some(Tok::RParen)) {
                        return Err(String::from("expected ')' after call arguments"));
                    }
                    if name == "forall" || name == "exists" {
                        return unroll_bounded_quantifier(&name, args);
                    }
                    if name == "index" && args.len() == 2 {
                        let mut it = args.into_iter();
                        let base = it.next().unwrap();
                        let idx = it.next().unwrap();
                        return Ok(make_index_expr(base, idx));
                    }
                    if matches!(name.as_str(), "old" | "Some" | "Ok" | "Err" | "wrap64")
                        && args.len() != 1
                    {
                        return Err(format!("{name}() requires exactly 1 argument"));
                    }
                    if matches!(
                        name.as_str(),
                        "wrapping_add"
                            | "wrapping_sub"
                            | "wrapping_mul"
                            | "floor_div"
                            | "floor_mod"
                    ) && args.len() != 2
                    {
                        return Err(format!("{name}() requires exactly 2 arguments"));
                    }
                    Ok(Expr::Call(name, args))
                } else {
                    Ok(Expr::Var(name))
                }
            }
            Some(Tok::LParen) => {
                let inner = self.parse_implies()?;
                if !matches!(self.next(), Some(Tok::RParen)) {
                    return Err(String::from("expected closing ')' in predicate"));
                }
                Ok(inner)
            }
            other => Err(format!("unexpected token in predicate: {other:?}")),
        }
    }
}

fn eval_const_int(expr: &Expr) -> Option<i128> {
    match expr {
        Expr::Int(v) => Some(*v),
        Expr::Unary(UnaryOp::Neg, inner) => eval_const_int(inner).map(|v| -v),
        Expr::Binary(BinaryOp::Add, l, r) => eval_const_int(l)?.checked_add(eval_const_int(r)?),
        Expr::Binary(BinaryOp::Sub, l, r) => eval_const_int(l)?.checked_sub(eval_const_int(r)?),
        Expr::Binary(BinaryOp::Mul, l, r) => eval_const_int(l)?.checked_mul(eval_const_int(r)?),
        _ => None,
    }
}

fn desugar_adt_cmp(op: BinaryOp, lhs: Expr, rhs: Expr) -> Result<Expr, String> {
    let is_ctor = |e: &Expr| {
        matches!(
            e,
            Expr::Call(name, _) if matches!(name.as_str(), "None" | "Some" | "Ok" | "Err")
        )
    };
    let (base, ctor, args) = if is_ctor(&rhs) {
        let Expr::Call(c, a) = rhs else {
            unreachable!()
        };
        (lhs, c, a)
    } else if is_ctor(&lhs) {
        let Expr::Call(c, a) = lhs else {
            unreachable!()
        };
        (rhs, c, a)
    } else {
        return Ok(Expr::Binary(op, Box::new(lhs), Box::new(rhs)));
    };

    let eq_expr = match ctor.as_str() {
        "None" => {
            let is_some = project_field_expr(base, "is_some")?;
            Expr::Unary(UnaryOp::Not, Box::new(is_some))
        }
        "Some" => {
            let val_arg = args
                .into_iter()
                .next()
                .ok_or_else(|| String::from("Some() requires 1 argument"))?;
            let is_some = project_field_expr(base.clone(), "is_some")?;
            let val_field = project_field_expr(base, "value")?;
            Expr::Binary(
                BinaryOp::And,
                Box::new(is_some),
                Box::new(Expr::Binary(
                    BinaryOp::Eq,
                    Box::new(val_field),
                    Box::new(val_arg),
                )),
            )
        }
        "Ok" => {
            let val_arg = args
                .into_iter()
                .next()
                .ok_or_else(|| String::from("Ok() requires 1 argument"))?;
            let is_ok = project_field_expr(base.clone(), "is_ok")?;
            let val_field = project_field_expr(base, "value")?;
            Expr::Binary(
                BinaryOp::And,
                Box::new(is_ok),
                Box::new(Expr::Binary(
                    BinaryOp::Eq,
                    Box::new(val_field),
                    Box::new(val_arg),
                )),
            )
        }
        "Err" => {
            let err_arg = args
                .into_iter()
                .next()
                .ok_or_else(|| String::from("Err() requires 1 argument"))?;
            let is_ok = project_field_expr(base.clone(), "is_ok")?;
            let is_err = Expr::Unary(UnaryOp::Not, Box::new(is_ok));
            let err_field = project_field_expr(base, "err")?;
            Expr::Binary(
                BinaryOp::And,
                Box::new(is_err),
                Box::new(Expr::Binary(
                    BinaryOp::Eq,
                    Box::new(err_field),
                    Box::new(err_arg),
                )),
            )
        }
        _ => unreachable!(),
    };
    if op == BinaryOp::Ne {
        Ok(Expr::Unary(UnaryOp::Not, Box::new(eq_expr)))
    } else {
        Ok(eq_expr)
    }
}

fn project_field_expr(base: Expr, field: &str) -> Result<Expr, String> {
    match base {
        Expr::Var(v) => Ok(Expr::Var(format!("{v}.{field}"))),
        Expr::Call(ref name, ref args) if name == "old" && args.len() == 1 => {
            let inner = project_field_expr(args[0].clone(), field)?;
            Ok(Expr::Call(String::from("old"), vec![inner]))
        }
        other => Err(format!(
            "cannot project field '.{field}' on non-variable expression {other:?}"
        )),
    }
}

fn make_index_expr(base: Expr, idx: Expr) -> Expr {
    if let Some(k) = eval_const_int(&idx) {
        if k >= 0 {
            match base {
                Expr::Var(v) => return Expr::Var(format!("{v}[{k}]")),
                Expr::Call(ref name, ref args) if name == "old" && args.len() == 1 => {
                    let inner = make_index_expr(args[0].clone(), Expr::Int(k));
                    return Expr::Call(String::from("old"), vec![inner]);
                }
                other => return Expr::Call(String::from("index"), vec![other, Expr::Int(k)]),
            }
        }
    }
    match base {
        Expr::Call(ref name, ref args) if name == "old" && args.len() == 1 => {
            let inner = make_index_expr(args[0].clone(), idx);
            Expr::Call(String::from("old"), vec![inner])
        }
        other => Expr::Call(String::from("index"), vec![other, idx]),
    }
}

fn subst_expr_var(expr: &Expr, var: &str, val: i128) -> Expr {
    match expr {
        Expr::Var(n) if n == var => Expr::Int(val),
        Expr::Var(_) | Expr::Int(_) | Expr::Bool(_) | Expr::Str(_) => expr.clone(),
        Expr::Unary(op, inner) => {
            let s = subst_expr_var(inner, var, val);
            if matches!(op, UnaryOp::Neg) {
                if let Expr::Int(v) = s {
                    return Expr::Int(-v);
                }
            }
            Expr::Unary(*op, Box::new(s))
        }
        Expr::Binary(op, l, r) => {
            let sl = subst_expr_var(l, var, val);
            let sr = subst_expr_var(r, var, val);
            let node = Expr::Binary(*op, Box::new(sl), Box::new(sr));
            if matches!(op, BinaryOp::Add | BinaryOp::Sub | BinaryOp::Mul) {
                if let Some(c) = eval_const_int(&node) {
                    return Expr::Int(c);
                }
            }
            node
        }
        Expr::Call(name, args) => {
            let sargs: Vec<Expr> = args.iter().map(|a| subst_expr_var(a, var, val)).collect();
            if name == "index" && sargs.len() == 2 {
                let mut it = sargs.into_iter();
                let base = it.next().unwrap();
                let idx = it.next().unwrap();
                return make_index_expr(base, idx);
            }
            Expr::Call(name.clone(), sargs)
        }
    }
}

fn unroll_bounded_quantifier(kind: &str, args: Vec<Expr>) -> Result<Expr, String> {
    if args.len() != 4 {
        return Err(format!(
            "{kind}(var, lo, hi, body) requires exactly 4 arguments"
        ));
    }
    let Expr::Var(var_name) = &args[0] else {
        return Err(format!("{kind}: first argument must be an identifier"));
    };
    let lo = eval_const_int(&args[1])
        .ok_or_else(|| format!("{kind}: lower bound must be a constant integer"))?;
    let hi = eval_const_int(&args[2])
        .ok_or_else(|| format!("{kind}: upper bound must be a constant integer"))?;
    let span = hi.saturating_sub(lo);
    if span > 64 {
        return Err(format!(
            "{kind}: bounded quantifier range ({lo}..{hi}) exceeds limit of 64"
        ));
    }
    if lo >= hi {
        return Ok(Expr::Bool(kind == "forall"));
    }
    let body = &args[3];
    let op = if kind == "forall" {
        BinaryOp::And
    } else {
        BinaryOp::Or
    };
    let mut acc = subst_expr_var(body, var_name, lo);
    for k in (lo + 1)..hi {
        let inst = subst_expr_var(body, var_name, k);
        acc = Expr::Binary(op, Box::new(acc), Box::new(inst));
    }
    Ok(acc)
}

/// Parse a contract predicate into a safe `Expr` AST.
pub fn parse_predicate(expr: &str) -> Result<Expr, String> {
    let trimmed = expr.trim();
    if trimmed.is_empty() {
        return Ok(Expr::Bool(true));
    }
    let toks = tokenize(trimmed)?;
    let mut parser = Parser { toks, pos: 0 };
    let ast = parser.parse_implies()?;
    if parser.pos != parser.toks.len() {
        return Err(String::from("trailing tokens in contract predicate"));
    }
    Ok(ast)
}

pub fn eval_expr(expr: &Expr, env: &BTreeMap<String, Val>) -> Result<Val, String> {
    match expr {
        Expr::Int(v) => Ok(Val::Int(*v)),
        Expr::Bool(b) => Ok(Val::Bool(*b)),
        Expr::Str(s) => Ok(Val::Str(s.clone())),
        Expr::Var(name) => env
            .get(name)
            .cloned()
            .ok_or_else(|| format!("unknown variable '{name}'")),
        Expr::Unary(op, inner) => {
            let v = eval_expr(inner, env)?;
            match (op, v) {
                (UnaryOp::Not, Val::Bool(b)) => Ok(Val::Bool(!b)),
                (UnaryOp::Neg, Val::Int(i)) => Ok(Val::Int(i.wrapping_neg())),
                (UnaryOp::BitNot, Val::Int(i)) => Ok(Val::Int(!i)),
                _ => Err(String::from("type mismatch in unary operation")),
            }
        }
        Expr::Binary(op, l, r) => match op {
            BinaryOp::Implies => {
                let Val::Bool(lv) = eval_expr(l, env)? else {
                    return Err(String::from("implies lhs must be bool"));
                };
                if !lv {
                    return Ok(Val::Bool(true));
                }
                let Val::Bool(rv) = eval_expr(r, env)? else {
                    return Err(String::from("implies rhs must be bool"));
                };
                Ok(Val::Bool(rv))
            }
            BinaryOp::And => {
                let Val::Bool(lv) = eval_expr(l, env)? else {
                    return Err(String::from("and lhs must be bool"));
                };
                if !lv {
                    return Ok(Val::Bool(false));
                }
                let Val::Bool(rv) = eval_expr(r, env)? else {
                    return Err(String::from("and rhs must be bool"));
                };
                Ok(Val::Bool(rv))
            }
            BinaryOp::Or => {
                let Val::Bool(lv) = eval_expr(l, env)? else {
                    return Err(String::from("or lhs must be bool"));
                };
                if lv {
                    return Ok(Val::Bool(true));
                }
                let Val::Bool(rv) = eval_expr(r, env)? else {
                    return Err(String::from("or rhs must be bool"));
                };
                Ok(Val::Bool(rv))
            }
            BinaryOp::Eq => Ok(Val::Bool(eval_expr(l, env)? == eval_expr(r, env)?)),
            BinaryOp::Ne => Ok(Val::Bool(eval_expr(l, env)? != eval_expr(r, env)?)),
            _ => {
                let (Val::Int(a), Val::Int(b)) = (eval_expr(l, env)?, eval_expr(r, env)?) else {
                    return Err(String::from("integer operands required"));
                };
                match op {
                    BinaryOp::Lt => Ok(Val::Bool(a < b)),
                    BinaryOp::Le => Ok(Val::Bool(a <= b)),
                    BinaryOp::Gt => Ok(Val::Bool(a > b)),
                    BinaryOp::Ge => Ok(Val::Bool(a >= b)),
                    BinaryOp::Add => Ok(Val::Int(a.saturating_add(b))),
                    BinaryOp::Sub => Ok(Val::Int(a.saturating_sub(b))),
                    BinaryOp::Mul => Ok(Val::Int(a.saturating_mul(b))),
                    BinaryOp::Div => {
                        if b == 0 {
                            Err(String::from("division by zero"))
                        } else {
                            Ok(Val::Int(a / b))
                        }
                    }
                    BinaryOp::Mod => {
                        if b == 0 {
                            Err(String::from("modulo by zero"))
                        } else {
                            Ok(Val::Int(a % b))
                        }
                    }
                    BinaryOp::BitAnd => Ok(Val::Int(a & b)),
                    BinaryOp::BitOr => Ok(Val::Int(a | b)),
                    BinaryOp::BitXor => Ok(Val::Int(a ^ b)),
                    BinaryOp::Shl => {
                        let sh = u32::try_from(b).map_err(|_| String::from("bad shift"))?;
                        if sh >= 128 {
                            Err(String::from("shift overflow"))
                        } else {
                            Ok(Val::Int(a.wrapping_shl(sh)))
                        }
                    }
                    BinaryOp::Shr => {
                        let sh = u32::try_from(b).map_err(|_| String::from("bad shift"))?;
                        if sh >= 128 {
                            Err(String::from("shift overflow"))
                        } else {
                            Ok(Val::Int(a.wrapping_shr(sh)))
                        }
                    }
                    _ => unreachable!(),
                }
            }
        },
        Expr::Call(name, args) => match name.as_str() {
            "old" if args.len() == 1 => eval_expr_with_old(&args[0], env),
            "index" if args.len() == 2 => {
                let Val::Int(k) = eval_expr(&args[1], env)? else {
                    return Err(String::from("index() subscript must be integer"));
                };
                if k < 0 {
                    return Err(String::from("negative array index"));
                }
                let Expr::Var(base) = &args[0] else {
                    return Err(String::from("index() base must be array variable"));
                };
                let key = format!("{base}[{k}]");
                env.get(&key)
                    .cloned()
                    .ok_or_else(|| format!("array index out of bounds: '{key}'"))
            }
            "len" if args.len() == 1 => {
                if let Expr::Var(base) = &args[0] {
                    if let Some(Val::Int(n)) = env.get(&format!("{base}.len")) {
                        return Ok(Val::Int(*n));
                    }
                    let prefix = format!("{base}[");
                    let count = env.keys().filter(|k| k.starts_with(&prefix)).count();
                    if count > 0 {
                        return Ok(Val::Int(count as i128));
                    }
                }
                match eval_expr(&args[0], env)? {
                    Val::Str(s) => Ok(Val::Int(s.len() as i128)),
                    _ => Err(String::from("len() requires string or fixed array")),
                }
            }
            "abs" if args.len() == 1 => match eval_expr(&args[0], env)? {
                Val::Int(i) => Ok(Val::Int(i.abs())),
                _ => Err(String::from("abs() requires integer")),
            },
            "min" if args.len() == 2 => {
                match (eval_expr(&args[0], env)?, eval_expr(&args[1], env)?) {
                    (Val::Int(a), Val::Int(b)) => Ok(Val::Int(a.min(b))),
                    _ => Err(String::from("min() requires two integers")),
                }
            }
            "max" if args.len() == 2 => {
                match (eval_expr(&args[0], env)?, eval_expr(&args[1], env)?) {
                    (Val::Int(a), Val::Int(b)) => Ok(Val::Int(a.max(b))),
                    _ => Err(String::from("max() requires two integers")),
                }
            }
            "wrap64" if args.len() == 1 => match eval_expr(&args[0], env)? {
                Val::Int(a) => Ok(Val::Int((a as u64) as i128)),
                _ => Err(String::from("wrap64() requires integer")),
            },
            "wrapping_add" if args.len() == 2 => {
                match (eval_expr(&args[0], env)?, eval_expr(&args[1], env)?) {
                    (Val::Int(a), Val::Int(b)) => {
                        Ok(Val::Int((a as u64).wrapping_add(b as u64) as i128))
                    }
                    _ => Err(String::from("wrapping_add() requires two integers")),
                }
            }
            "wrapping_sub" if args.len() == 2 => {
                match (eval_expr(&args[0], env)?, eval_expr(&args[1], env)?) {
                    (Val::Int(a), Val::Int(b)) => {
                        Ok(Val::Int((a as u64).wrapping_sub(b as u64) as i128))
                    }
                    _ => Err(String::from("wrapping_sub() requires two integers")),
                }
            }
            "wrapping_mul" if args.len() == 2 => {
                match (eval_expr(&args[0], env)?, eval_expr(&args[1], env)?) {
                    (Val::Int(a), Val::Int(b)) => {
                        Ok(Val::Int((a as u64).wrapping_mul(b as u64) as i128))
                    }
                    _ => Err(String::from("wrapping_mul() requires two integers")),
                }
            }
            "floor_div" if args.len() == 2 => {
                match (eval_expr(&args[0], env)?, eval_expr(&args[1], env)?) {
                    (Val::Int(a), Val::Int(b)) => {
                        if b == 0 {
                            Err(String::from("floor_div division by zero"))
                        } else {
                            let mut q = a / b;
                            let r = a % b;
                            if r != 0 && (a < 0) != (b < 0) {
                                q = q.saturating_sub(1);
                            }
                            Ok(Val::Int(q))
                        }
                    }
                    _ => Err(String::from("floor_div() requires two integers")),
                }
            }
            "floor_mod" if args.len() == 2 => {
                match (eval_expr(&args[0], env)?, eval_expr(&args[1], env)?) {
                    (Val::Int(a), Val::Int(b)) => {
                        if b == 0 {
                            Err(String::from("floor_mod modulo by zero"))
                        } else {
                            let mut r = a % b;
                            if r != 0 && (a < 0) != (b < 0) {
                                r = r.saturating_add(b);
                            }
                            Ok(Val::Int(r))
                        }
                    }
                    _ => Err(String::from("floor_mod() requires two integers")),
                }
            }
            _ => Err(format!("invalid builtin call: {name}")),
        },
    }
}

fn eval_expr_with_old(expr: &Expr, env: &BTreeMap<String, Val>) -> Result<Val, String> {
    let mut old_env = env.clone();
    for (k, v) in env {
        if let Some(stripped) = k.strip_prefix("old::") {
            old_env.insert(String::from(stripped), v.clone());
        }
    }
    eval_expr(expr, &old_env)
}

/// Maximum number of elements expanded for a fixed-size array or bounded slice parameter in `.spec.toml`.
pub const MAX_SPEC_ARRAY_LEN: usize = 32;

/// Default symbolic length ceiling for unsized bounded slice parameters (`&[T]`, `[]const T`, `list[T]`, `T[]`).
pub const DEFAULT_SPEC_SLICE_MAX_LEN: usize = 8;

/// Parsed composite or mutating specification parameter/return type.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum CompositeType {
    MutScalar(String),
    FixedArray {
        elem: String,
        len: usize,
        mutable: bool,
    },
    BoundedSlice {
        elem: String,
        max_len: usize,
        mutable: bool,
    },
    Struct {
        fields: Vec<(String, String)>,
        mutable: bool,
    },
    Tuple(Vec<String>),
    Option(String),
    Result {
        ok: String,
        err: String,
    },
}

fn split_top_level_type_pair(body: &str) -> Option<(&str, &str)> {
    let mut depth = 0usize;
    for (idx, ch) in body.char_indices() {
        match ch {
            '<' | '(' | '[' | '{' => depth += 1,
            '>' | ')' | ']' | '}' => depth = depth.saturating_sub(1),
            ',' if depth == 0 => {
                let left = body[..idx].trim();
                let right = body[idx + 1..].trim();
                if !left.is_empty() && !right.is_empty() {
                    return Some((left, right));
                }
                return None;
            }
            _ => {}
        }
    }
    None
}

/// Returns `true` if a `.spec.toml` type annotation designates a mutable reference or pointer
/// (`&mut T`, `*mut T`, `mut T`).
pub fn is_mutable_param_type(type_name: &str) -> bool {
    let t = type_name.trim();
    t.starts_with("&mut ") || t.starts_with("*mut ") || t.starts_with("mut ")
}

fn strip_ptr_or_ref_prefix(raw: &str) -> (&str, bool) {
    let t = raw.trim();
    if let Some(r) = t.strip_prefix("&mut ") {
        (r.trim(), true)
    } else if let Some(r) = t.strip_prefix("*mut ") {
        (r.trim(), true)
    } else if let Some(r) = t.strip_prefix("mut ") {
        (r.trim(), true)
    } else if let Some(r) = t.strip_prefix("*const ") {
        (r.trim(), false)
    } else if let Some(r) = t.strip_prefix('&') {
        (r.trim(), false)
    } else if let Some(r) = t.strip_prefix('*') {
        (r.trim(), true)
    } else {
        (t, false)
    }
}

/// Parse composite `.spec.toml` types: `&mut u64`, `*mut i32`, `[u64; 4]`, `&mut [u64; 4]`,
/// `{ rights: u64, badge: u64 }`, and `(u64, u64)`.
pub fn parse_composite_type(type_name: &str) -> Option<CompositeType> {
    let raw = type_name.trim();
    let (inner, mutable) = strip_ptr_or_ref_prefix(raw);

    if !mutable {
        if let Some(opt_inner) = inner.strip_prefix('?') {
            let t = opt_inner.trim();
            if !t.is_empty() {
                return Some(CompositeType::Option(String::from(t)));
            }
            return None;
        }
        let lower = inner.to_ascii_lowercase();
        if lower.starts_with("option<") && inner.ends_with('>') {
            let t = inner[7..inner.len() - 1].trim();
            if !t.is_empty() {
                return Some(CompositeType::Option(String::from(t)));
            }
            return None;
        }
        if lower.starts_with("result<") && inner.ends_with('>') {
            let body = &inner[7..inner.len() - 1];
            let (ok, err) = split_top_level_type_pair(body)?;
            return Some(CompositeType::Result {
                ok: String::from(ok),
                err: String::from(err),
            });
        }
    }

    // Zig slices: `[]const T` (immutable) or `[]T` (mutable)
    if let Some(rest) = inner.strip_prefix("[]") {
        let rest_t = rest.trim();
        let (elem, slice_mut) = if let Some(c) = rest_t.strip_prefix("const ") {
            (c.trim(), false)
        } else {
            (rest_t, true)
        };
        if !elem.is_empty() {
            return Some(CompositeType::BoundedSlice {
                elem: String::from(elem),
                max_len: DEFAULT_SPEC_SLICE_MAX_LEN,
                mutable: mutable || slice_mut,
            });
        }
        return None;
    }

    // Python `list[T]` / `List[T]`
    if !mutable {
        let lower = inner.to_ascii_lowercase();
        if (lower.starts_with("list[") || lower.starts_with("sequence[")) && inner.ends_with(']') {
            let open = inner.find('[')?;
            let elem = inner[open + 1..inner.len() - 1].trim();
            if !elem.is_empty() {
                return Some(CompositeType::BoundedSlice {
                    elem: String::from(elem),
                    max_len: DEFAULT_SPEC_SLICE_MAX_LEN,
                    mutable: false,
                });
            }
            return None;
        }
        // TypeScript `readonly T[]` / `T[]`
        let ts_body = inner
            .strip_prefix("readonly ")
            .map(str::trim)
            .unwrap_or(inner);
        if let Some(elem) = ts_body.strip_suffix("[]") {
            let elem = elem.trim();
            if !elem.is_empty() && !elem.contains('[') {
                return Some(CompositeType::BoundedSlice {
                    elem: String::from(elem),
                    max_len: DEFAULT_SPEC_SLICE_MAX_LEN,
                    mutable: !inner.starts_with("readonly "),
                });
            }
        }
    }

    if inner.starts_with('[') && inner.ends_with(']') {
        let body = inner[1..inner.len() - 1].trim();
        if let Some((elem_part, len_part)) = body.rsplit_once(';') {
            let elem = elem_part.trim();
            let len_s = len_part.trim();
            if let Some(cap_s) = len_s.strip_prefix("<=") {
                let max_len: usize = cap_s.trim().parse().ok()?;
                if (1..=MAX_SPEC_ARRAY_LEN).contains(&max_len) && !elem.is_empty() {
                    return Some(CompositeType::BoundedSlice {
                        elem: String::from(elem),
                        max_len,
                        mutable,
                    });
                }
                return None;
            }
            let len: usize = len_s.parse().ok()?;
            if (1..=MAX_SPEC_ARRAY_LEN).contains(&len) && !elem.is_empty() {
                return Some(CompositeType::FixedArray {
                    elem: String::from(elem),
                    len,
                    mutable,
                });
            }
            return None;
        }
        // Rust slice `&[T]` / `&mut [T]` or `[T]`
        if !body.is_empty() {
            return Some(CompositeType::BoundedSlice {
                elem: String::from(body),
                max_len: DEFAULT_SPEC_SLICE_MAX_LEN,
                mutable,
            });
        }
        return None;
    }

    if inner.starts_with('{') && inner.ends_with('}') {
        let body = inner[1..inner.len() - 1].trim();
        if body.is_empty() {
            return None;
        }
        let mut fields = Vec::new();
        for part in body.split(',') {
            let p = part.trim();
            if p.is_empty() {
                continue;
            }
            let (fname, fty) = p.split_once(':')?;
            let fname = fname.trim();
            let fty = fty.trim();
            if fname.is_empty() || fty.is_empty() {
                return None;
            }
            fields.push((String::from(fname), String::from(fty)));
        }
        if !fields.is_empty() {
            return Some(CompositeType::Struct { fields, mutable });
        }
        return None;
    }

    if inner.starts_with('(') && inner.ends_with(')') {
        let body = inner[1..inner.len() - 1].trim();
        if body.is_empty() {
            return None;
        }
        let elems: Vec<String> = body
            .split(',')
            .map(str::trim)
            .filter(|s| !s.is_empty())
            .map(String::from)
            .collect();
        if elems.len() >= 2 {
            return Some(CompositeType::Tuple(elems));
        }
        return None;
    }

    if inner != raw
        && (type_bounds(inner).is_some()
            || matches!(inner.to_ascii_lowercase().as_str(), "bool" | "boolean"))
    {
        return Some(CompositeType::MutScalar(String::from(inner)));
    }
    None
}

/// Expand a single named parameter or return binding (e.g. `arr: [u64; 4]` or
/// `cap: { rights: u64, badge: u64 }`) into flat scalar variables (`arr[0]..arr[3]`, `cap.rights`).
pub fn expand_named_type(prefix: &str, type_name: &str, out: &mut BTreeMap<String, String>) {
    match parse_composite_type(type_name) {
        Some(CompositeType::MutScalar(scalar)) => {
            out.insert(String::from(prefix), scalar);
        }
        Some(CompositeType::FixedArray { elem, len, .. }) => {
            for idx in 0..len {
                expand_named_type(&format!("{prefix}[{idx}]"), &elem, out);
            }
        }
        Some(CompositeType::BoundedSlice { elem, max_len, .. }) => {
            out.insert(format!("{prefix}.len"), String::from("usize"));
            for idx in 0..max_len {
                expand_named_type(&format!("{prefix}[{idx}]"), &elem, out);
            }
        }
        Some(CompositeType::Struct { fields, .. }) => {
            for (fname, fty) in fields {
                expand_named_type(&format!("{prefix}.{fname}"), &fty, out);
            }
        }
        Some(CompositeType::Tuple(elems)) => {
            for (idx, ety) in elems.into_iter().enumerate() {
                expand_named_type(&format!("{prefix}.{idx}"), &ety, out);
            }
        }
        Some(CompositeType::Option(inner_ty)) => {
            out.insert(format!("{prefix}.is_some"), String::from("bool"));
            expand_named_type(&format!("{prefix}.value"), &inner_ty, out);
        }
        Some(CompositeType::Result { ok, err }) => {
            out.insert(format!("{prefix}.is_ok"), String::from("bool"));
            expand_named_type(&format!("{prefix}.value"), &ok, out);
            expand_named_type(&format!("{prefix}.err"), &err, out);
        }
        None => {
            out.insert(String::from(prefix), String::from(type_name.trim()));
        }
    }
}

/// Expand all composite/mutating parameters in `[params]` into flat scalar bindings suitable for
/// non-vacuity search, SMT-LIB2, and `cellproof-qfbv-cdcl`.
pub fn expand_composite_params(params: &BTreeMap<String, String>) -> BTreeMap<String, String> {
    let mut out = BTreeMap::new();
    for (name, ty) in params {
        expand_named_type(name, ty, &mut out);
    }
    out
}

pub fn type_bounds(type_name: &str) -> Option<(i128, i128)> {
    match type_name.trim().to_ascii_lowercase().as_str() {
        "u8" => Some((0, u8::MAX as i128)),
        "u16" => Some((0, u16::MAX as i128)),
        "u32" => Some((0, u32::MAX as i128)),
        "u64" | "usize" | "nat" => Some((0, u64::MAX as i128)),
        "i8" => Some((i8::MIN as i128, i8::MAX as i128)),
        "i16" => Some((i16::MIN as i128, i16::MAX as i128)),
        "i32" => Some((i32::MIN as i128, i32::MAX as i128)),
        "i64" | "isize" | "int" | "bigint" => Some((i64::MIN as i128, i64::MAX as i128)),
        "safeint53" => Some((-(1i128 << 53) + 1, (1i128 << 53) - 1)),
        _ => None,
    }
}

fn collect_int_consts(expr: &Expr, set: &mut BTreeSet<i128>) {
    match expr {
        Expr::Int(v) => {
            set.insert(v.saturating_sub(1));
            set.insert(*v);
            set.insert(v.saturating_add(1));
        }
        Expr::Unary(UnaryOp::Neg, inner) => {
            if let Expr::Int(v) = inner.as_ref() {
                let neg = -*v;
                set.insert(neg.saturating_sub(1));
                set.insert(neg);
                set.insert(neg.saturating_add(1));
            } else {
                collect_int_consts(inner, set);
            }
        }
        Expr::Unary(_, inner) => collect_int_consts(inner, set),
        Expr::Binary(_, l, r) => {
            collect_int_consts(l, set);
            collect_int_consts(r, set);
        }
        Expr::Call(_, args) => {
            for a in args {
                collect_int_consts(a, set);
            }
        }
        _ => {}
    }
}

fn candidate_domain(type_name: &str, consts: &BTreeSet<i128>) -> Result<Vec<Val>, String> {
    let t = type_name.trim().to_ascii_lowercase();
    if t == "bool" || t == "boolean" {
        return Ok(vec![Val::Bool(false), Val::Bool(true)]);
    }
    if matches!(t.as_str(), "str" | "&str" | "string") {
        return Ok(vec![
            Val::Str(String::new()),
            Val::Str(String::from("a")),
            Val::Str(String::from("/data/hypha")),
            Val::Str(String::from("/data/hypha/src/main.rs")),
            Val::Str(String::from("/bin/cellbox")),
        ]);
    }
    if let Some((lo, hi)) = type_bounds(&t) {
        let mut set = consts.clone();
        if lo < 0 {
            for extra in [-10, -2, -1] {
                set.insert(extra);
            }
        }
        let mut vals: Vec<Val> = set
            .into_iter()
            .filter(|&v| v >= lo && v <= hi)
            .take(28)
            .map(Val::Int)
            .collect();
        if vals.is_empty() {
            vals.push(Val::Int(lo.max(0)));
        }
        return Ok(vals);
    }
    Err(format!(
        "unsupported parameter type in contract: {type_name}"
    ))
}

/// Check for trivial postconditions (`ensures true`, or a constant return satisfying `ensures`
/// across sampled satisfying inputs).
pub fn check_weak_spec_ast(
    ensures_expr: &str,
    witnesses: &[BTreeMap<String, Val>],
) -> Option<String> {
    let trimmed = ensures_expr.trim();
    if trimmed.is_empty() || matches!(trimmed, "true" | "True") {
        return Some(String::from(
            "WeakSpecWarning: ensures clause is trivially true",
        ));
    }
    let Ok(ast) = parse_predicate(trimmed) else {
        return None;
    };
    if witnesses.is_empty() {
        return None;
    }
    let trivial_consts = [
        Val::Int(0),
        Val::Int(1),
        Val::Int(-1),
        Val::Bool(false),
        Val::Bool(true),
    ];
    for c in &trivial_consts {
        let mut all_sat = true;
        let mut evaluated = 0usize;
        for w in witnesses {
            let mut env = w.clone();
            env.insert(String::from("result"), c.clone());
            match eval_expr(&ast, &env) {
                Ok(Val::Bool(true)) => evaluated += 1,
                _ => {
                    all_sat = false;
                    break;
                }
            }
        }
        if all_sat && evaluated > 0 {
            return Some(format!(
                "WeakSpecWarning: trivial constant result={} satisfies ensures across all {} sampled inputs",
                c.display_value(),
                evaluated
            ));
        }
    }
    None
}

/// Verify `exists params, spec.requires_expr(params) == true` via deterministic boundary search
/// (up to 50,000 combinations) and run `WeakSpec` preflight checks on `spec.ensures_expr`.
pub fn check_contract_non_vacuous(spec: &ContractSpec) -> Result<VacuityResult, String> {
    let req_ast = parse_predicate(&spec.requires_expr)?;
    let mut consts = BTreeSet::new();
    for base in [0, 1, 2, 8, 16, 32, 64, 192, 255, 256, 4096] {
        consts.insert(base);
    }
    collect_int_consts(&req_ast, &mut consts);

    let expanded_params = expand_composite_params(&spec.params);
    if expanded_params.is_empty() {
        let empty = BTreeMap::new();
        let ok = matches!(eval_expr(&req_ast, &empty), Ok(Val::Bool(true)));
        let weak = if ok {
            check_weak_spec_ast(&spec.ensures_expr, core::slice::from_ref(&empty))
        } else {
            None
        };
        return Ok(VacuityResult {
            function: spec.function.clone(),
            satisfiable: ok,
            witness: if ok { Some(empty) } else { None },
            engine: String::from("ast-boundary-search"),
            reason: String::from(if ok {
                "constant precondition True"
            } else {
                "constant precondition False (vacuous)"
            }),
            weak_spec_warning: weak,
        });
    }

    let param_names: Vec<String> = expanded_params.keys().cloned().collect();
    let per_dim_cap = if param_names.len() <= 3 {
        28usize
    } else if param_names.len() <= 5 {
        8usize
    } else {
        5usize
    };
    let mut req_consts = BTreeSet::new();
    collect_int_consts(&req_ast, &mut req_consts);

    let mut domains = Vec::with_capacity(param_names.len());
    // Track bounded slice length caps so `<slice>.len` witnesses stay within `0..=max_len`.
    let mut slice_len_caps: BTreeMap<String, i128> = BTreeMap::new();
    for (pname, pty) in &spec.params {
        if let Some(CompositeType::BoundedSlice { max_len, .. }) = parse_composite_type(pty) {
            slice_len_caps.insert(format!("{pname}.len"), max_len as i128);
        }
    }
    for name in &param_names {
        let mut dom = candidate_domain(&expanded_params[name], &consts)?;
        if let Some(&cap) = slice_len_caps.get(name) {
            dom.retain(|v| matches!(v, Val::Int(i) if *i >= 0 && *i <= cap));
            if dom.is_empty() {
                dom.push(Val::Int(0));
            }
        }
        if dom.len() > per_dim_cap {
            // Prioritize 0, 1, and constants explicitly mentioned in `requires`
            dom.sort_by_key(|v| match v {
                Val::Int(i) if req_consts.contains(i) => (0u8, *i),
                Val::Int(0 | 1) => (1u8, 0),
                Val::Int(i) => (2u8, *i),
                _ => (0u8, 0),
            });
            dom.truncate(per_dim_cap);
        }
        domains.push(dom);
    }

    let mut indices = vec![0usize; domains.len()];
    let mut checked = 0usize;
    let max_combinations = 50_000usize;
    let mut witnesses: Vec<BTreeMap<String, Val>> = Vec::new();

    // Fast diagonal probe first (catches multi-variable bounded contracts in O(|D|))
    let max_diag = domains.iter().map(Vec::len).max().unwrap_or(0);
    for d in 0..max_diag {
        checked += 1;
        let mut env = BTreeMap::new();
        for (idx, name) in param_names.iter().enumerate() {
            let pick = d.min(domains[idx].len() - 1);
            env.insert(name.clone(), domains[idx][pick].clone());
        }
        if matches!(eval_expr(&req_ast, &env), Ok(Val::Bool(true))) {
            witnesses.push(env);
            if witnesses.len() >= 8 {
                break;
            }
        }
    }

    while witnesses.len() < 8 {
        checked += 1;
        if checked > max_combinations {
            break;
        }
        let mut env = BTreeMap::new();
        for (idx, name) in param_names.iter().enumerate() {
            env.insert(name.clone(), domains[idx][indices[idx]].clone());
        }
        if matches!(eval_expr(&req_ast, &env), Ok(Val::Bool(true))) && !witnesses.contains(&env) {
            witnesses.push(env);
            if witnesses.len() >= 8 {
                break;
            }
        }
        // Advance odometer
        let mut carry = true;
        for pos in (0..domains.len()).rev() {
            indices[pos] += 1;
            if indices[pos] < domains[pos].len() {
                carry = false;
                break;
            }
            indices[pos] = 0;
        }
        if carry {
            break;
        }
    }

    if let Some(first) = witnesses.first().cloned() {
        let weak = check_weak_spec_ast(&spec.ensures_expr, &witnesses);
        Ok(VacuityResult {
            function: spec.function.clone(),
            satisfiable: true,
            witness: Some(first),
            engine: String::from("ast-boundary-search"),
            reason: format!("SAT witness found after {checked} boundary evaluations"),
            weak_spec_warning: weak,
        })
    } else {
        Ok(VacuityResult {
            function: spec.function.clone(),
            satisfiable: false,
            witness: None,
            engine: String::from("ast-boundary-search"),
            reason: format!(
                "no satisfying input found across {checked} boundary combinations (vacuous)"
            ),
            weak_spec_warning: None,
        })
    }
}

/// Emit a parsed contract predicate `Expr` as a C/C++ (`is_rust = false`) or Rust (`is_rust = true`)
/// boolean/arithmetic expression suitable for synthesized ESBMC/Kani/Verus contract harnesses.
pub fn expr_to_c_or_rust(expr: &Expr, is_rust: bool) -> Result<String, String> {
    match expr {
        Expr::Int(v) => Ok(format!("{v}")),
        Expr::Bool(b) => Ok(String::from(if *b { "true" } else { "false" })),
        Expr::Str(s) => Ok(format!("{s:?}")),
        Expr::Var(name) => Ok(name.clone()),
        Expr::Unary(op, inner) => {
            let e = expr_to_c_or_rust(inner, is_rust)?;
            match op {
                UnaryOp::Not => Ok(format!("(!({e}))")),
                UnaryOp::Neg => Ok(format!("(-({e}))")),
                UnaryOp::BitNot => {
                    if is_rust {
                        Ok(format!("(!({e}))"))
                    } else {
                        Ok(format!("(~({e}))"))
                    }
                }
            }
        }
        Expr::Binary(op, l, r) => {
            let ls = expr_to_c_or_rust(l, is_rust)?;
            let rs = expr_to_c_or_rust(r, is_rust)?;
            match op {
                BinaryOp::Implies => Ok(format!("(!({ls}) || ({rs}))")),
                BinaryOp::Or => Ok(format!("({ls} || {rs})")),
                BinaryOp::And => Ok(format!("({ls} && {rs})")),
                BinaryOp::Eq => Ok(format!("({ls} == {rs})")),
                BinaryOp::Ne => Ok(format!("({ls} != {rs})")),
                BinaryOp::Lt => Ok(format!("({ls} < {rs})")),
                BinaryOp::Le => Ok(format!("({ls} <= {rs})")),
                BinaryOp::Gt => Ok(format!("({ls} > {rs})")),
                BinaryOp::Ge => Ok(format!("({ls} >= {rs})")),
                BinaryOp::BitOr => Ok(format!("({ls} | {rs})")),
                BinaryOp::BitXor => Ok(format!("({ls} ^ {rs})")),
                BinaryOp::BitAnd => Ok(format!("({ls} & {rs})")),
                BinaryOp::Shl => Ok(format!("({ls} << {rs})")),
                BinaryOp::Shr => Ok(format!("({ls} >> {rs})")),
                BinaryOp::Add => Ok(format!("({ls} + {rs})")),
                BinaryOp::Sub => Ok(format!("({ls} - {rs})")),
                BinaryOp::Mul => Ok(format!("({ls} * {rs})")),
                BinaryOp::Div => Ok(format!("({ls} / {rs})")),
                BinaryOp::Mod => Ok(format!("({ls} % {rs})")),
            }
        }
        Expr::Call(name, args) => match name.as_str() {
            "min" if args.len() == 2 => {
                let a = expr_to_c_or_rust(&args[0], is_rust)?;
                let b = expr_to_c_or_rust(&args[1], is_rust)?;
                if is_rust {
                    Ok(format!("(if ({a}) < ({b}) {{ ({a}) }} else {{ ({b}) }})"))
                } else {
                    Ok(format!("(({a}) < ({b}) ? ({a}) : ({b}))"))
                }
            }
            "max" if args.len() == 2 => {
                let a = expr_to_c_or_rust(&args[0], is_rust)?;
                let b = expr_to_c_or_rust(&args[1], is_rust)?;
                if is_rust {
                    Ok(format!("(if ({a}) > ({b}) {{ ({a}) }} else {{ ({b}) }})"))
                } else {
                    Ok(format!("(({a}) > ({b}) ? ({a}) : ({b}))"))
                }
            }
            "abs" if args.len() == 1 => {
                let a = expr_to_c_or_rust(&args[0], is_rust)?;
                if is_rust {
                    Ok(format!("(if ({a}) < 0 {{ -({a}) }} else {{ ({a}) }})"))
                } else {
                    Ok(format!("(({a}) < 0 ? -({a}) : ({a}))"))
                }
            }
            "len" if args.len() == 1 && is_rust => {
                let a = expr_to_c_or_rust(&args[0], is_rust)?;
                Ok(format!("(({a}).len())"))
            }
            "index" if args.len() == 2 => {
                let a = expr_to_c_or_rust(&args[0], is_rust)?;
                let i = expr_to_c_or_rust(&args[1], is_rust)?;
                Ok(format!("(({a})[{i}])"))
            }
            "old" if args.len() == 1 => {
                let a = expr_to_c_or_rust(&args[0], is_rust)?;
                Ok(format!("(__old_{a})"))
            }
            "floor_div" if args.len() == 2 => {
                let a = expr_to_c_or_rust(&args[0], is_rust)?;
                let b = expr_to_c_or_rust(&args[1], is_rust)?;
                if is_rust {
                    Ok(format!(
                        "(({a}) / ({b}) - (if (({a}) % ({b})) != 0 && ((({a}) < 0) != (({b}) < 0)) {{ 1 }} else {{ 0 }}))"
                    ))
                } else {
                    Ok(format!(
                        "(({a}) / ({b}) - (((({a}) % ({b})) != 0 && ((({a}) < 0) != (({b}) < 0))) ? 1 : 0))"
                    ))
                }
            }
            "floor_mod" if args.len() == 2 => {
                let a = expr_to_c_or_rust(&args[0], is_rust)?;
                let b = expr_to_c_or_rust(&args[1], is_rust)?;
                if is_rust {
                    Ok(format!(
                        "(({a}) % ({b}) + (if (({a}) % ({b})) != 0 && ((({a}) < 0) != (({b}) < 0)) {{ ({b}) }} else {{ 0 }}))"
                    ))
                } else {
                    Ok(format!(
                        "(({a}) % ({b}) + (((({a}) % ({b})) != 0 && ((({a}) < 0) != (({b}) < 0))) ? ({b}) : 0))"
                    ))
                }
            }
            _ => Err(format!(
                "unsupported call '{name}' in C/Rust predicate emitter"
            )),
        },
    }
}

/// Emit a parsed contract predicate `Expr` as a Python expression suitable for synthesized
/// CrossHair / icontract harnesses.
pub fn expr_to_python(expr: &Expr) -> Result<String, String> {
    match expr {
        Expr::Int(v) => Ok(format!("{v}")),
        Expr::Bool(b) => Ok(String::from(if *b { "True" } else { "False" })),
        Expr::Str(s) => Ok(format!("{s:?}")),
        Expr::Var(name) => Ok(name.clone()),
        Expr::Unary(op, inner) => {
            let e = expr_to_python(inner)?;
            match op {
                UnaryOp::Not => Ok(format!("(not ({e}))")),
                UnaryOp::Neg => Ok(format!("(-({e}))")),
                UnaryOp::BitNot => Ok(format!("(~({e}))")),
            }
        }
        Expr::Binary(op, l, r) => {
            let ls = expr_to_python(l)?;
            let rs = expr_to_python(r)?;
            match op {
                BinaryOp::Implies => Ok(format!("((not ({ls})) or ({rs}))")),
                BinaryOp::Or => Ok(format!("({ls} or {rs})")),
                BinaryOp::And => Ok(format!("({ls} and {rs})")),
                BinaryOp::Eq => Ok(format!("({ls} == {rs})")),
                BinaryOp::Ne => Ok(format!("({ls} != {rs})")),
                BinaryOp::Lt => Ok(format!("({ls} < {rs})")),
                BinaryOp::Le => Ok(format!("({ls} <= {rs})")),
                BinaryOp::Gt => Ok(format!("({ls} > {rs})")),
                BinaryOp::Ge => Ok(format!("({ls} >= {rs})")),
                BinaryOp::BitOr => Ok(format!("({ls} | {rs})")),
                BinaryOp::BitXor => Ok(format!("({ls} ^ {rs})")),
                BinaryOp::BitAnd => Ok(format!("({ls} & {rs})")),
                BinaryOp::Shl => Ok(format!("({ls} << {rs})")),
                BinaryOp::Shr => Ok(format!("({ls} >> {rs})")),
                BinaryOp::Add => Ok(format!("({ls} + {rs})")),
                BinaryOp::Sub => Ok(format!("({ls} - {rs})")),
                BinaryOp::Mul => Ok(format!("({ls} * {rs})")),
                BinaryOp::Div => Ok(format!("({ls} // {rs})")),
                BinaryOp::Mod => Ok(format!("({ls} % {rs})")),
            }
        }
        Expr::Call(name, args) => match name.as_str() {
            "min" | "max" if args.len() == 2 => {
                let a = expr_to_python(&args[0])?;
                let b = expr_to_python(&args[1])?;
                Ok(format!("{name}({a}, {b})"))
            }
            "abs" | "len" if args.len() == 1 => {
                let a = expr_to_python(&args[0])?;
                Ok(format!("{name}({a})"))
            }
            "index" if args.len() == 2 => {
                let a = expr_to_python(&args[0])?;
                let i = expr_to_python(&args[1])?;
                Ok(format!("({a})[{i}]"))
            }
            "old" if args.len() == 1 => {
                let a = expr_to_python(&args[0])?;
                Ok(format!("(__old_{a})"))
            }
            "floor_div" if args.len() == 2 => {
                let a = expr_to_python(&args[0])?;
                let b = expr_to_python(&args[1])?;
                Ok(format!("(({a}) // ({b}))"))
            }
            "floor_mod" if args.len() == 2 => {
                let a = expr_to_python(&args[0])?;
                let b = expr_to_python(&args[1])?;
                Ok(format!("(({a}) % ({b}))"))
            }
            _ => Err(format!(
                "unsupported call '{name}' in Python predicate emitter"
            )),
        },
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn non_vacuity_distinguishes_sat_unsat_and_weak_spec() {
        let mut params = BTreeMap::new();
        params.insert(String::from("a"), String::from("u64"));
        params.insert(String::from("b"), String::from("u64"));

        let sat = ContractSpec {
            function: String::from("add_ok"),
            params: params.clone(),
            requires_expr: String::from("a <= 100 && b <= 100"),
            ensures_expr: String::from("result == a + b"),
        };
        let r = check_contract_non_vacuous(&sat).unwrap();
        assert!(r.satisfiable);
        assert!(r.weak_spec_warning.is_none());

        let weak = ContractSpec {
            function: String::from("weak_fn"),
            params: params.clone(),
            requires_expr: String::from("a <= 100 && b <= 100"),
            ensures_expr: String::from("result >= 0"),
        };
        let rw = check_contract_non_vacuous(&weak).unwrap();
        assert!(rw.satisfiable);
        assert!(rw.weak_spec_warning.is_some());

        let unsat = ContractSpec {
            function: String::from("vacuous_fn"),
            params,
            requires_expr: String::from("a > 10 && a < 5"),
            ensures_expr: String::from("result == 0"),
        };
        let ru = check_contract_non_vacuous(&unsat).unwrap();
        assert!(!ru.satisfiable);
    }

    #[test]
    fn expr_emitters_lower_implies_min_and_bitnot() {
        let ast = parse_predicate("x > 0 ==> result == min(x, cap)").unwrap();
        let c_out = expr_to_c_or_rust(&ast, false).unwrap();
        assert_eq!(
            c_out,
            "(!((x > 0)) || ((result == ((x) < (cap) ? (x) : (cap)))))"
        );
        let rust_out = expr_to_c_or_rust(&ast, true).unwrap();
        assert_eq!(
            rust_out,
            "(!((x > 0)) || ((result == (if (x) < (cap) { (x) } else { (cap) }))))"
        );
        let py_out = expr_to_python(&ast).unwrap();
        assert_eq!(py_out, "((not ((x > 0))) or ((result == min(x, cap))))");

        let bitnot = parse_predicate("~x == 0").unwrap();
        assert_eq!(expr_to_c_or_rust(&bitnot, false).unwrap(), "((~(x)) == 0)");
        assert_eq!(expr_to_c_or_rust(&bitnot, true).unwrap(), "((!(x)) == 0)");
        assert_eq!(expr_to_python(&bitnot).unwrap(), "((~(x)) == 0)");
    }

    #[test]
    fn spec_v2_parses_structs_arrays_old_and_bounded_quantifiers() {
        let mut params = BTreeMap::new();
        params.insert(
            String::from("cap"),
            String::from("{ rights: u64, badge: u64 }"),
        );
        params.insert(String::from("buf"), String::from("&mut [u64; 3]"));
        params.insert(String::from("bal"), String::from("&mut u64"));

        let expanded = expand_composite_params(&params);
        assert_eq!(expanded.get("cap.rights").map(String::as_str), Some("u64"));
        assert_eq!(expanded.get("cap.badge").map(String::as_str), Some("u64"));
        assert_eq!(expanded.get("buf[0]").map(String::as_str), Some("u64"));
        assert_eq!(expanded.get("buf[2]").map(String::as_str), Some("u64"));
        assert_eq!(expanded.get("bal").map(String::as_str), Some("u64"));

        let spec = ContractSpec {
            function: String::from("sys_check"),
            params,
            requires_expr: String::from(
                "cap.rights <= 15 && forall(i, 0, 3, buf[i] <= 10) && bal >= 5",
            ),
            ensures_expr: String::from(
                "result.0 == cap.rights && bal == old(bal) - 1 && exists(i, 0, 3, buf[i] == old(buf[i]))",
            ),
        };
        let vac = check_contract_non_vacuous(&spec).unwrap();
        assert!(vac.satisfiable, "expected SAT: {}", vac.reason);

        // Verify symbolic index + old() evaluation
        let ast = parse_predicate("buf[idx] == old(bal) + 1 && buf.len == 3").unwrap();
        let mut env = BTreeMap::new();
        env.insert(String::from("buf[0]"), Val::Int(1));
        env.insert(String::from("buf[1]"), Val::Int(11));
        env.insert(String::from("buf[2]"), Val::Int(2));
        env.insert(String::from("idx"), Val::Int(1));
        env.insert(String::from("old::bal"), Val::Int(10));
        env.insert(String::from("bal"), Val::Int(99));
        assert_eq!(eval_expr(&ast, &env).unwrap(), Val::Bool(true));

        // Option<T> / Zig ?T / Result<T, E> ADT expansion and predicate desugaring
        assert_eq!(
            parse_composite_type("Option<u64>"),
            Some(CompositeType::Option(String::from("u64")))
        );
        assert_eq!(
            parse_composite_type("?u64"),
            Some(CompositeType::Option(String::from("u64")))
        );
        assert_eq!(
            parse_composite_type("Result<u64, u32>"),
            Some(CompositeType::Result {
                ok: String::from("u64"),
                err: String::from("u32"),
            })
        );
        let mut adt_exp = BTreeMap::new();
        expand_named_type("opt", "Option<u64>", &mut adt_exp);
        expand_named_type("res", "Result<u64, u32>", &mut adt_exp);
        assert_eq!(adt_exp.get("opt.is_some").map(String::as_str), Some("bool"));
        assert_eq!(adt_exp.get("opt.value").map(String::as_str), Some("u64"));
        assert_eq!(adt_exp.get("res.is_ok").map(String::as_str), Some("bool"));
        assert_eq!(adt_exp.get("res.value").map(String::as_str), Some("u64"));
        assert_eq!(adt_exp.get("res.err").map(String::as_str), Some("u32"));

        let opt_ast = parse_predicate(
            "opt == Some(42) && opt.is_some() && !opt.is_none() && opt.unwrap() == 42",
        )
        .unwrap();
        let mut opt_env = BTreeMap::new();
        opt_env.insert(String::from("opt.is_some"), Val::Bool(true));
        opt_env.insert(String::from("opt.value"), Val::Int(42));
        assert_eq!(eval_expr(&opt_ast, &opt_env).unwrap(), Val::Bool(true));

        let res_ast =
            parse_predicate("res == Err(7) && res.is_err() && res != Ok(7) && res.err == 7")
                .unwrap();
        let mut res_env = BTreeMap::new();
        res_env.insert(String::from("res.is_ok"), Val::Bool(false));
        res_env.insert(String::from("res.value"), Val::Int(0));
        res_env.insert(String::from("res.err"), Val::Int(7));
        assert_eq!(eval_expr(&res_ast, &res_env).unwrap(), Val::Bool(true));
    }

    #[test]
    fn floor_div_and_floor_mod_match_python_negative_semantics() {
        let mut env = BTreeMap::new();
        env.insert(String::from("a"), Val::Int(-7));
        env.insert(String::from("b"), Val::Int(2));
        env.insert(String::from("c"), Val::Int(-2));
        assert_eq!(
            eval_expr(&parse_predicate("floor_div(a, b)").unwrap(), &env).unwrap(),
            Val::Int(-4)
        );
        assert_eq!(
            eval_expr(&parse_predicate("floor_mod(a, b)").unwrap(), &env).unwrap(),
            Val::Int(1)
        );
        assert_eq!(
            eval_expr(&parse_predicate("floor_div(7, c)").unwrap(), &env).unwrap(),
            Val::Int(-4)
        );
        assert_eq!(
            eval_expr(&parse_predicate("floor_mod(7, c)").unwrap(), &env).unwrap(),
            Val::Int(-1)
        );
        // Truncated division `/` and `%` differ from floor_div/floor_mod on negative dividends
        assert_eq!(
            eval_expr(&parse_predicate("a / b").unwrap(), &env).unwrap(),
            Val::Int(-3)
        );
        assert_eq!(
            eval_expr(&parse_predicate("a % b").unwrap(), &env).unwrap(),
            Val::Int(-1)
        );
    }

    #[test]
    fn bounded_slice_types_parse_expand_and_check_non_vacuous() {
        assert_eq!(
            parse_composite_type("&[u8]"),
            Some(CompositeType::BoundedSlice {
                elem: String::from("u8"),
                max_len: DEFAULT_SPEC_SLICE_MAX_LEN,
                mutable: false,
            })
        );
        assert_eq!(
            parse_composite_type("&mut [u64; <= 12]"),
            Some(CompositeType::BoundedSlice {
                elem: String::from("u64"),
                max_len: 12,
                mutable: true,
            })
        );
        assert_eq!(
            parse_composite_type("[]const u32"),
            Some(CompositeType::BoundedSlice {
                elem: String::from("u32"),
                max_len: DEFAULT_SPEC_SLICE_MAX_LEN,
                mutable: false,
            })
        );
        assert_eq!(
            parse_composite_type("list[int]"),
            Some(CompositeType::BoundedSlice {
                elem: String::from("int"),
                max_len: DEFAULT_SPEC_SLICE_MAX_LEN,
                mutable: false,
            })
        );
        assert_eq!(
            parse_composite_type("bigint[]"),
            Some(CompositeType::BoundedSlice {
                elem: String::from("bigint"),
                max_len: DEFAULT_SPEC_SLICE_MAX_LEN,
                mutable: true,
            })
        );

        let mut exp = BTreeMap::new();
        expand_named_type("s", "&[u8; <= 3]", &mut exp);
        assert_eq!(exp.get("s.len").map(String::as_str), Some("usize"));
        assert_eq!(exp.get("s[0]").map(String::as_str), Some("u8"));
        assert_eq!(exp.get("s[2]").map(String::as_str), Some("u8"));
        assert!(!exp.contains_key("s[3]"));

        let spec = ContractSpec {
            function: String::from("first_byte"),
            params: BTreeMap::from([(String::from("s"), String::from("&[u8; <= 4]"))]),
            requires_expr: String::from("s.len >= 1 && s.len <= 4"),
            ensures_expr: String::from("result == s[0]"),
        };
        let vac = check_contract_non_vacuous(&spec).unwrap();
        assert!(
            vac.satisfiable,
            "bounded slice vacuity failed: {}",
            vac.reason
        );
    }
}
