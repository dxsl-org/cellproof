// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Built-in Pure Safe-Rust (`#![forbid(unsafe_code)]`, 0 external deps) Multi-Language
//! Source Symbolic Verifier (`cellproof-source-qfbv`, `V2`).
//!
//! Powered directly by `cellproof-qfbv-cdcl` (`qfbv_solver::BvSolver`), this module
//! verifies pure source functions across **Python (Monty)**, **TypeScript (`ts_pure`)**,
//! **Rust**, **Zig**, **C**, and **C++** completely offline when external provers
//! (`verus`, `kani`, `esbmc`, `crosshair`, `z3`, `lean`) are not installed.
//!
//! Fails closed (`Err(...)`) on any unsupported syntax or unmodeled language construct.

use std::collections::BTreeMap;
use std::time::Instant;

use cellproof_core::lexer::{
    strip_c_zig_noncode, strip_python_noncode, strip_rust_noncode, strip_ts_noncode,
};
use cellproof_core::receipt::ObligationRecord;
use cellproof_core::vacuity_ast::{
    parse_predicate, type_bounds, BinaryOp, Expr as SpecExpr, UnaryOp as SpecUnaryOp, VacuityResult,
};

use crate::adapters::{
    resolve_ordered_params, AdapterStatus, AdapterVerifyResult, CounterexampleRecord,
    VerifyRequestContext,
};
use crate::qfbv_solver::{Bv, BvSolver, SatOutcome, DEFAULT_MAX_CONFLICTS, LIT_FALSE, LIT_TRUE};

const MATH_WIDTH: usize = 68;
const MAX_SOURCE_CALL_DEPTH: usize = 4;
const MAX_SOURCE_UNROLL: usize = 32;
const MAX_ARRAY_LEN: usize = 64;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SourceLang {
    Rust,
    Zig,
    C,
    Cpp,
    Python,
    TypeScript,
}

impl SourceLang {
    pub fn parse(lang: &str) -> Option<Self> {
        match lang.trim().to_ascii_lowercase().as_str() {
            "rust" | "rs" | "rust-kani" | "kani" => Some(Self::Rust),
            "zig" => Some(Self::Zig),
            "c" => Some(Self::C),
            "cpp" | "c++" => Some(Self::Cpp),
            "python" | "py" => Some(Self::Python),
            "typescript" | "ts" => Some(Self::TypeScript),
            _ => None,
        }
    }

    fn is_c_like(self) -> bool {
        matches!(self, Self::C | Self::Cpp)
    }

    fn checks_default_overflow(self, signed: bool, math_unbounded: bool) -> bool {
        if math_unbounded {
            return false;
        }
        match self {
            Self::Rust | Self::Zig => true,
            Self::C | Self::Cpp => signed,
            Self::Python | Self::TypeScript => false,
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct SymType {
    is_bool: bool,
    width: usize,
    signed: bool,
    math_unbounded: bool,
    safe_int53: bool,
}

impl SymType {
    const BOOL: Self = Self {
        is_bool: true,
        width: 1,
        signed: false,
        math_unbounded: false,
        safe_int53: false,
    };

    const MATH_INT: Self = Self {
        is_bool: false,
        width: MATH_WIDTH,
        signed: true,
        math_unbounded: true,
        safe_int53: false,
    };

    const SAFE_INT53: Self = Self {
        is_bool: false,
        width: MATH_WIDTH,
        signed: true,
        math_unbounded: true,
        safe_int53: true,
    };

    fn fixed(width: usize, signed: bool) -> Self {
        Self {
            is_bool: false,
            width,
            signed,
            math_unbounded: false,
            safe_int53: false,
        }
    }

    fn parse(raw: &str, lang: SourceLang) -> Option<Self> {
        let norm = raw.trim().replace("const ", "").replace("mut ", "");
        let lower = norm.trim().to_ascii_lowercase();
        match lower.as_str() {
            "bool" | "boolean" | "_bool" => Some(Self::BOOL),
            "u8" | "uint8_t" | "unsigned char" => Some(Self::fixed(8, false)),
            "u16" | "uint16_t" | "unsigned short" => Some(Self::fixed(16, false)),
            "u32" | "uint32_t" | "unsigned int" | "unsigned" => Some(Self::fixed(32, false)),
            "u64" | "usize" | "uint64_t" | "size_t" | "unsigned long" | "unsigned long long"
            | "nat" => Some(Self::fixed(64, false)),
            "i8" | "int8_t" | "signed char" => Some(Self::fixed(8, true)),
            "i16" | "int16_t" | "short" | "signed short" => Some(Self::fixed(16, true)),
            "i32" | "int32_t" | "signed" | "signed int" => Some(Self::fixed(32, true)),
            "i64" | "isize" | "int64_t" | "ssize_t" | "long" | "long long" | "signed long"
            | "signed long long" => Some(Self::fixed(64, true)),
            "safeint53" => Some(Self::SAFE_INT53),
            "bigint" => match lang {
                SourceLang::Python | SourceLang::TypeScript => Some(Self::MATH_INT),
                _ => Some(Self::fixed(64, true)),
            },
            "int" => match lang {
                SourceLang::Python | SourceLang::TypeScript => Some(Self::MATH_INT),
                SourceLang::C | SourceLang::Cpp => Some(Self::fixed(32, true)),
                SourceLang::Rust | SourceLang::Zig => Some(Self::fixed(64, true)),
            },
            _ => None,
        }
    }
    fn to_spec_str(self) -> &'static str {
        if self.is_bool {
            return "bool";
        }
        if self.safe_int53 {
            return "SafeInt53";
        }
        if self.math_unbounded {
            return "int";
        }
        match (self.signed, self.width) {
            (false, 8) => "u8",
            (false, 16) => "u16",
            (false, 32) => "u32",
            (false, _) => "u64",
            (true, 8) => "i8",
            (true, 16) => "i16",
            (true, 32) => "i32",
            (true, _) => "i64",
        }
    }
}

#[derive(Clone, Debug)]
enum SymVal {
    Bool(i32),
    Int { bv: Bv, ty: SymType },
    Array(Vec<SymVal>),
}

impl SymVal {
    fn ty(&self) -> SymType {
        match self {
            Self::Bool(_) => SymType::BOOL,
            Self::Int { ty, .. } => *ty,
            Self::Array(elems) => elems
                .first()
                .map(Self::ty)
                .unwrap_or_else(|| SymType::fixed(64, false)),
        }
    }
}

// ---------------------------------------------------------------------------
// Part 1: Lightweight Multi-Language Lexer (Brace + Python Indentation)
// ---------------------------------------------------------------------------

#[derive(Clone, Debug, PartialEq, Eq)]
enum Tok {
    Ident(String),
    Int(u128, Option<SymType>),
    Bool(bool),
    Sym(&'static str),
    Newline,
    Indent,
    Dedent,
}

fn parse_int_literal(raw: &str, lang: SourceLang) -> Result<(u128, Option<SymType>), String> {
    let mut s = raw.replace('_', "");
    let mut ty_hint = None;

    if lang == SourceLang::TypeScript && s.ends_with('n') {
        s.pop();
        ty_hint = Some(SymType::MATH_INT);
    } else if lang == SourceLang::Rust {
        for (suf, ty) in [
            ("u128", None),
            ("i128", None),
            ("usize", Some(SymType::fixed(64, false))),
            ("isize", Some(SymType::fixed(64, true))),
            ("u64", Some(SymType::fixed(64, false))),
            ("i64", Some(SymType::fixed(64, true))),
            ("u32", Some(SymType::fixed(32, false))),
            ("i32", Some(SymType::fixed(32, true))),
            ("u16", Some(SymType::fixed(16, false))),
            ("i16", Some(SymType::fixed(16, true))),
            ("u8", Some(SymType::fixed(8, false))),
            ("i8", Some(SymType::fixed(8, true))),
        ] {
            if let Some(stem) = s.strip_suffix(suf) {
                if !stem.is_empty() {
                    let t = ty.ok_or_else(|| format!("128-bit literal '{raw}' not modeled"))?;
                    s = stem.to_string();
                    ty_hint = Some(t);
                    break;
                }
            }
        }
    } else if lang.is_c_like() {
        let lower = s.to_ascii_lowercase();
        for (suf, ty) in [
            ("ull", SymType::fixed(64, false)),
            ("llu", SymType::fixed(64, false)),
            ("ll", SymType::fixed(64, true)),
            ("ul", SymType::fixed(64, false)),
            ("lu", SymType::fixed(64, false)),
            ("u", SymType::fixed(32, false)),
            ("l", SymType::fixed(64, true)),
        ] {
            if let Some(stem) = lower.strip_suffix(suf) {
                if !stem.is_empty() {
                    s = s[..stem.len()].to_string();
                    ty_hint = Some(ty);
                    break;
                }
            }
        }
    }

    let val = if let Some(hex) = s.strip_prefix("0x").or_else(|| s.strip_prefix("0X")) {
        u128::from_str_radix(hex, 16).map_err(|_| format!("invalid hex literal '{raw}'"))?
    } else if let Some(bin) = s.strip_prefix("0b").or_else(|| s.strip_prefix("0B")) {
        u128::from_str_radix(bin, 2).map_err(|_| format!("invalid binary literal '{raw}'"))?
    } else if let Some(oct) = s.strip_prefix("0o").or_else(|| s.strip_prefix("0O")) {
        u128::from_str_radix(oct, 8).map_err(|_| format!("invalid octal literal '{raw}'"))?
    } else {
        s.parse::<u128>()
            .map_err(|_| format!("invalid integer literal '{raw}'"))?
    };
    Ok((val, ty_hint))
}

fn lex_code(stripped: &str, lang: SourceLang) -> Result<Vec<Tok>, String> {
    let mut out = Vec::new();
    let bytes = stripped.as_bytes();
    let n = bytes.len();
    let mut i = 0usize;
    let mut indent_stack: Vec<usize> = vec![0];
    let mut at_line_start = true;
    let mut paren_depth = 0usize;

    while i < n {
        // Skip C/C++ preprocessor directives (`#include`, `#define`, etc.)
        if lang.is_c_like() && at_line_start {
            let mut k = i;
            while k < n && matches!(bytes[k], b' ' | b'\t') {
                k += 1;
            }
            if k < n && bytes[k] == b'#' {
                while k < n && bytes[k] != b'\n' {
                    k += 1;
                }
                i = (k + 1).min(n);
                continue;
            }
        }

        if lang == SourceLang::Python && at_line_start && paren_depth == 0 {
            let mut col = 0usize;
            let mut k = i;
            while k < n && matches!(bytes[k], b' ' | b'\t') {
                col += if bytes[k] == b'\t' { 4 } else { 1 };
                k += 1;
            }
            if k >= n {
                break;
            }
            if bytes[k] == b'\n' || bytes[k] == b'\r' {
                i = k + 1;
                continue;
            }
            i = k;
            at_line_start = false;
            let top = *indent_stack.last().unwrap_or(&0);
            if col > top {
                indent_stack.push(col);
                out.push(Tok::Indent);
            } else {
                while col < *indent_stack.last().unwrap_or(&0) {
                    indent_stack.pop();
                    out.push(Tok::Dedent);
                }
                if col != *indent_stack.last().unwrap_or(&0) {
                    return Err(String::from("inconsistent Python indentation"));
                }
            }
        }

        let b = bytes[i];
        if b == b' ' || b == b'\t' || b == b'\r' {
            i += 1;
            continue;
        }
        if b == b'\n' {
            i += 1;
            if lang == SourceLang::Python && paren_depth == 0 {
                if !matches!(
                    out.last(),
                    None | Some(Tok::Newline | Tok::Indent | Tok::Dedent)
                ) {
                    out.push(Tok::Newline);
                }
                at_line_start = true;
            } else if lang.is_c_like() {
                at_line_start = true;
            }
            continue;
        }
        at_line_start = false;

        // Number literal (reject float literals with `.` followed by digit)
        if b.is_ascii_digit() {
            let start = i;
            while i < n && (bytes[i].is_ascii_alphanumeric() || bytes[i] == b'_') {
                i += 1;
            }
            if i + 1 < n && bytes[i] == b'.' && bytes[i + 1].is_ascii_digit() {
                return Err(String::from(
                    "floating-point literals are not supported in source_qfbv",
                ));
            }
            let (val, hint) = parse_int_literal(&stripped[start..i], lang)?;
            out.push(Tok::Int(val, hint));
            continue;
        }

        // Identifier / keyword
        if b.is_ascii_alphabetic() || b == b'_' {
            let start = i;
            while i < n && (bytes[i].is_ascii_alphanumeric() || bytes[i] == b'_') {
                i += 1;
            }
            let word = &stripped[start..i];
            match (lang, word) {
                (SourceLang::Python, "True") => out.push(Tok::Bool(true)),
                (SourceLang::Python, "False") => out.push(Tok::Bool(false)),
                (_, "true") if lang != SourceLang::Python => out.push(Tok::Bool(true)),
                (_, "false") if lang != SourceLang::Python => out.push(Tok::Bool(false)),
                _ => out.push(Tok::Ident(word.to_string())),
            }
            continue;
        }

        // Multi-character operators (longest match first)
        let rem = &stripped[i..];
        let mut matched: Option<&'static str> = None;
        for sym in [
            "===", "!==", "<<=", ">>=", "...", "..=", "+=", "-=", "*=", "&=", "|=", "^=", "==",
            "!=", "<=", ">=", "&&", "||", "<<", ">>", "+%", "-%", "*%", "//", "->", "=>", "::",
            "..",
        ] {
            if rem.starts_with(sym) {
                matched = Some(sym);
                break;
            }
        }
        if let Some(sym) = matched {
            out.push(Tok::Sym(sym));
            i += sym.len();
            continue;
        }

        let single: Option<&'static str> = match b {
            b'+' => Some("+"),
            b'-' => Some("-"),
            b'*' => Some("*"),
            b'/' => Some("/"),
            b'%' => Some("%"),
            b'&' => Some("&"),
            b'|' => Some("|"),
            b'^' => Some("^"),
            b'!' => Some("!"),
            b'~' => Some("~"),
            b'=' => Some("="),
            b'<' => Some("<"),
            b'>' => Some(">"),
            b'(' => {
                paren_depth += 1;
                Some("(")
            }
            b')' => {
                paren_depth = paren_depth.saturating_sub(1);
                Some(")")
            }
            b'{' => Some("{"),
            b'}' => Some("}"),
            b'[' => {
                paren_depth += 1;
                Some("[")
            }
            b']' => {
                paren_depth = paren_depth.saturating_sub(1);
                Some("]")
            }
            b',' => Some(","),
            b';' => Some(";"),
            b':' => Some(":"),
            b'?' => Some("?"),
            b'.' => Some("."),
            b'@' => Some("@"),
            b'#' => Some("#"),
            _ => None,
        };
        if let Some(s) = single {
            out.push(Tok::Sym(s));
            i += 1;
            continue;
        }
        return Err(format!("unsupported token character '{}'", b as char));
    }

    if lang == SourceLang::Python {
        if !matches!(
            out.last(),
            None | Some(Tok::Newline | Tok::Indent | Tok::Dedent)
        ) {
            out.push(Tok::Newline);
        }
        while indent_stack.len() > 1 {
            indent_stack.pop();
            out.push(Tok::Dedent);
        }
    }
    Ok(out)
}

// ---------------------------------------------------------------------------
// Part 2: Pure Source AST & Multi-Language Parser
// ---------------------------------------------------------------------------

#[derive(Clone, Debug)]
struct SourceFnDef {
    name: String,
    params: Vec<(String, Option<SymType>)>,
    ret_type: Option<SymType>,
    body: Vec<Stmt>,
}

#[derive(Clone, Debug)]
enum Stmt {
    Let {
        name: String,
        ty: Option<SymType>,
        init: SExpr,
    },
    Assign {
        name: String,
        op: Option<&'static str>,
        rhs: SExpr,
    },
    IndexAssign {
        name: String,
        index: SExpr,
        rhs: SExpr,
    },
    If {
        cond: SExpr,
        then_body: Vec<Stmt>,
        else_body: Vec<Stmt>,
    },
    While {
        cond: SExpr,
        body: Vec<Stmt>,
    },
    ForRange {
        var: String,
        start: SExpr,
        end: SExpr,
        inclusive: bool,
        step: Option<SExpr>,
        body: Vec<Stmt>,
    },
    Assert(SExpr),
    Return(SExpr),
    TailExpr(SExpr),
    Noop,
}

#[derive(Clone, Debug)]
enum MatchPat {
    Int(i128),
    Bool(bool),
    Range(i128, i128),
}

#[derive(Clone, Debug)]
enum SExpr {
    Int(u128, Option<SymType>),
    Bool(bool),
    Var(String),
    Unary(&'static str, Box<SExpr>),
    Binary(&'static str, Box<SExpr>, Box<SExpr>),
    Ternary {
        cond: Box<SExpr>,
        then_e: Box<SExpr>,
        else_e: Box<SExpr>,
    },
    Block {
        stmts: Vec<Stmt>,
        tail: Option<Box<SExpr>>,
    },
    Cast(Box<SExpr>, SymType),
    Call {
        name: String,
        args: Vec<SExpr>,
    },
    MethodCall {
        recv: Box<SExpr>,
        method: String,
        args: Vec<SExpr>,
    },
    ArrayLit(Vec<SExpr>),
    ArrayRepeat(Box<SExpr>, usize),
    Index {
        base: Box<SExpr>,
        index: Box<SExpr>,
    },
    Match {
        scrutinee: Box<SExpr>,
        arms: Vec<(Vec<MatchPat>, SExpr)>,
        default_arm: Option<Box<SExpr>>,
    },
}

struct Parser<'a> {
    toks: &'a [Tok],
    pos: usize,
    lang: SourceLang,
}

impl<'a> Parser<'a> {
    fn new(toks: &'a [Tok], lang: SourceLang) -> Self {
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

    fn parse_module_functions(&mut self) -> Result<BTreeMap<String, SourceFnDef>, String> {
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
        let ret_type = self
            .parse_type_tokens()
            .ok_or_else(|| String::from("not a C function return type"))?;
        let name = self.expect_ident_name()?;
        if !self.eat_sym("(") {
            return Err(String::from("not a C function signature"));
        }
        let mut params = Vec::new();
        if self.eat_ident("void") {
            self.expect_sym(")")?;
        } else {
            while !self.eat_sym(")") {
                let ty = self
                    .parse_type_tokens()
                    .ok_or_else(|| String::from("unsupported C parameter type"))?;
                if matches!(self.peek(), Some(Tok::Sym("*"))) {
                    return Err(String::from("pointer parameter not modeled in source_qfbv"));
                }
                let pname = self.expect_ident_name()?;
                params.push((pname, Some(ty)));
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
            ret_type: Some(ret_type),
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

    fn pat_cond_expr(scrutinee: &SExpr, pats: &[MatchPat]) -> SExpr {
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

        // Index assignment `arr[idx] = rhs;` or scalar assignment `x = e;` / `x += e;` / `x++`
        if let Some(Tok::Ident(name)) = self.peek().cloned() {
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
            if self.eat_sym(".") {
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
                    return Err(format!(
                        "field access '.{method}' is not modeled in source_qfbv"
                    ));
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
            let e = self.parse_expr()?;
            self.expect_sym(")")?;
            return Ok(e);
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

// ---------------------------------------------------------------------------
// Part 3: Symbolic Execution Engine over `BvSolver`
// ---------------------------------------------------------------------------

struct SymExec<'a> {
    solver: &'a mut BvSolver,
    lang: SourceLang,
    fns: &'a BTreeMap<String, SourceFnDef>,
    unwind: usize,
    safety_fail: i32,
    safety_reason: Option<String>,
    unwind_fail: i32,
    envelope_overflow: i32,
}

#[derive(Clone)]
struct ExecEnv {
    vars: BTreeMap<String, SymVal>,
    has_returned: i32,
    ret_val: Option<SymVal>,
}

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
                SymVal::Array(_) => unreachable!(),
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
            SymVal::Array(_) => unreachable!(),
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

    fn eval_expr(
        &mut self,
        expr: &SExpr,
        env: &mut ExecEnv,
        path: i32,
        hint: Option<SymType>,
        call_depth: usize,
    ) -> Result<SymVal, String> {
        match expr {
            SExpr::Bool(b) => Ok(SymVal::Bool(if *b { LIT_TRUE } else { LIT_FALSE })),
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
                let r_hint = match &lv {
                    SymVal::Int { ty, .. } => Some(*ty),
                    SymVal::Bool(_) => Some(SymType::BOOL),
                    SymVal::Array(_) => None,
                };
                let rv = self.eval_expr(r, env, path, r_hint, call_depth)?;

                if matches!(*op, "==" | "!=") {
                    if let (SymVal::Bool(a), SymVal::Bool(b)) = (&lv, &rv) {
                        let eq = self.solver.iff(*a, *b);
                        return Ok(SymVal::Bool(if *op == "==" { eq } else { -eq }));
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
                let mut matched_so_far = LIT_FALSE;
                let mut arm_results: Vec<(i32, SymVal, ExecEnv)> = Vec::new();
                for (pats, arm_expr) in arms {
                    let mut arm_match = LIT_FALSE;
                    for pat in pats {
                        let p_lit = match (&scr_val, pat) {
                            (SymVal::Bool(b), MatchPat::Bool(pb)) => {
                                if *pb {
                                    *b
                                } else {
                                    -*b
                                }
                            }
                            (SymVal::Int { bv, ty }, MatchPat::Int(v)) => {
                                let mask = if ty.width >= 128 {
                                    u128::MAX
                                } else {
                                    (1u128 << ty.width) - 1
                                };
                                let c = self.solver.bv_const((*v as u128) & mask, ty.width);
                                self.solver.bv_eq(bv, &c)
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
                                self.solver.and(ge, le)
                            }
                            _ => return Err(String::from("match pattern type mismatch")),
                        };
                        arm_match = self.solver.or(arm_match, p_lit);
                    }
                    let arm_cond = self.solver.and(-matched_so_far, arm_match);
                    let arm_path = self.solver.and(path, arm_cond);
                    let mut a_env = env.clone();
                    let val = self.eval_expr(arm_expr, &mut a_env, arm_path, hint, call_depth)?;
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

    fn exec_stmts(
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
                    let casted = if let Some(rt) = ret_hint {
                        self.cast_val(&v, rt)?
                    } else {
                        v
                    };
                    env.ret_val = match &env.ret_val {
                        Some(prev_r) => Some(self.mux_val(active, &casted, prev_r)?),
                        None => Some(casted),
                    };
                    env.has_returned = self.solver.or(env.has_returned, active);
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

// ---------------------------------------------------------------------------
// Part 4: Contract Predicate Lowering & Top-Level Verification Entrypoint
// ---------------------------------------------------------------------------

enum ContractTerm {
    Int {
        bv: Bv,
        orig_width: usize,
        orig_signed: bool,
    },
    Bool(i32),
}

fn to_contract_term(solver: &BvSolver, val: &SymVal) -> Result<ContractTerm, String> {
    match val {
        SymVal::Bool(b) => Ok(ContractTerm::Bool(*b)),
        SymVal::Int { bv, ty } => {
            let widened = if bv.width() == MATH_WIDTH {
                bv.clone()
            } else if bv.width() < MATH_WIDTH {
                let extra = MATH_WIDTH - bv.width();
                if ty.signed {
                    solver.bv_sign_extend(bv, extra)
                } else {
                    solver.bv_zero_extend(bv, extra)
                }
            } else {
                solver.bv_extract(bv, MATH_WIDTH - 1, 0)
            };
            Ok(ContractTerm::Int {
                bv: widened,
                orig_width: ty.width,
                orig_signed: ty.signed,
            })
        }
        SymVal::Array(_) => Err(String::from(
            "array values cannot appear directly in scalar contract",
        )),
    }
}

fn lower_spec_expr(
    solver: &mut BvSolver,
    expr: &SpecExpr,
    vars: &BTreeMap<String, ContractTerm>,
) -> Result<ContractTerm, String> {
    match expr {
        SpecExpr::Int(v) => {
            let mask = (1u128 << MATH_WIDTH) - 1;
            let raw = (*v as u128) & mask;
            Ok(ContractTerm::Int {
                bv: solver.bv_const(raw, MATH_WIDTH),
                orig_width: MATH_WIDTH,
                orig_signed: true,
            })
        }
        SpecExpr::Bool(b) => Ok(ContractTerm::Bool(if *b { LIT_TRUE } else { LIT_FALSE })),
        SpecExpr::Str(_) => Err(String::from(
            "string predicates are not modeled in source_qfbv",
        )),
        SpecExpr::Var(name) => match vars.get(name) {
            Some(ContractTerm::Bool(b)) => Ok(ContractTerm::Bool(*b)),
            Some(ContractTerm::Int {
                bv,
                orig_width,
                orig_signed,
            }) => Ok(ContractTerm::Int {
                bv: bv.clone(),
                orig_width: *orig_width,
                orig_signed: *orig_signed,
            }),
            None => Err(format!("unknown spec variable '{name}'")),
        },
        SpecExpr::Unary(SpecUnaryOp::Not, inner) => {
            let ContractTerm::Bool(b) = lower_spec_expr(solver, inner, vars)? else {
                return Err(String::from("spec '!' expects boolean"));
            };
            Ok(ContractTerm::Bool(-b))
        }
        SpecExpr::Unary(SpecUnaryOp::Neg, inner) => {
            let ContractTerm::Int { bv, .. } = lower_spec_expr(solver, inner, vars)? else {
                return Err(String::from("spec '-' expects integer"));
            };
            Ok(ContractTerm::Int {
                bv: solver.bv_neg(&bv),
                orig_width: MATH_WIDTH,
                orig_signed: true,
            })
        }
        SpecExpr::Unary(SpecUnaryOp::BitNot, inner) => {
            let ContractTerm::Int {
                bv,
                orig_width,
                orig_signed,
            } = lower_spec_expr(solver, inner, vars)?
            else {
                return Err(String::from("spec '~' expects integer"));
            };
            let inv = if !orig_signed && orig_width < MATH_WIDTH {
                let low = solver.bv_extract(&bv, orig_width - 1, 0);
                let nlow = solver.bv_not(&low);
                solver.bv_zero_extend(&nlow, MATH_WIDTH - orig_width)
            } else {
                solver.bv_not(&bv)
            };
            Ok(ContractTerm::Int {
                bv: inv,
                orig_width,
                orig_signed,
            })
        }
        SpecExpr::Binary(op, l, r) => {
            let lv = lower_spec_expr(solver, l, vars)?;
            let rv = lower_spec_expr(solver, r, vars)?;
            match (op, lv, rv) {
                (BinaryOp::Implies, ContractTerm::Bool(a), ContractTerm::Bool(b)) => {
                    Ok(ContractTerm::Bool(solver.implies(a, b)))
                }
                (BinaryOp::Or, ContractTerm::Bool(a), ContractTerm::Bool(b)) => {
                    Ok(ContractTerm::Bool(solver.or(a, b)))
                }
                (BinaryOp::And, ContractTerm::Bool(a), ContractTerm::Bool(b)) => {
                    Ok(ContractTerm::Bool(solver.and(a, b)))
                }
                (BinaryOp::Eq, ContractTerm::Bool(a), ContractTerm::Bool(b)) => {
                    Ok(ContractTerm::Bool(solver.iff(a, b)))
                }
                (BinaryOp::Ne, ContractTerm::Bool(a), ContractTerm::Bool(b)) => {
                    Ok(ContractTerm::Bool(solver.xor(a, b)))
                }
                (
                    BinaryOp::Eq,
                    ContractTerm::Int { bv: a, .. },
                    ContractTerm::Int { bv: b, .. },
                ) => Ok(ContractTerm::Bool(solver.bv_eq(&a, &b))),
                (
                    BinaryOp::Ne,
                    ContractTerm::Int { bv: a, .. },
                    ContractTerm::Int { bv: b, .. },
                ) => {
                    let eq = solver.bv_eq(&a, &b);
                    Ok(ContractTerm::Bool(-eq))
                }
                (
                    BinaryOp::Lt,
                    ContractTerm::Int { bv: a, .. },
                    ContractTerm::Int { bv: b, .. },
                ) => Ok(ContractTerm::Bool(solver.bv_slt(&a, &b))),
                (
                    BinaryOp::Le,
                    ContractTerm::Int { bv: a, .. },
                    ContractTerm::Int { bv: b, .. },
                ) => Ok(ContractTerm::Bool(solver.bv_sle(&a, &b))),
                (
                    BinaryOp::Gt,
                    ContractTerm::Int { bv: a, .. },
                    ContractTerm::Int { bv: b, .. },
                ) => Ok(ContractTerm::Bool(solver.bv_slt(&b, &a))),
                (
                    BinaryOp::Ge,
                    ContractTerm::Int { bv: a, .. },
                    ContractTerm::Int { bv: b, .. },
                ) => Ok(ContractTerm::Bool(solver.bv_sle(&b, &a))),
                (
                    BinaryOp::Add,
                    ContractTerm::Int { bv: a, .. },
                    ContractTerm::Int { bv: b, .. },
                ) => Ok(ContractTerm::Int {
                    bv: solver.bv_add(&a, &b),
                    orig_width: MATH_WIDTH,
                    orig_signed: true,
                }),
                (
                    BinaryOp::Sub,
                    ContractTerm::Int { bv: a, .. },
                    ContractTerm::Int { bv: b, .. },
                ) => Ok(ContractTerm::Int {
                    bv: solver.bv_sub(&a, &b),
                    orig_width: MATH_WIDTH,
                    orig_signed: true,
                }),
                (
                    BinaryOp::Mul,
                    ContractTerm::Int { bv: a, .. },
                    ContractTerm::Int { bv: b, .. },
                ) => Ok(ContractTerm::Int {
                    bv: solver.bv_mul(&a, &b),
                    orig_width: MATH_WIDTH,
                    orig_signed: true,
                }),
                (
                    BinaryOp::Div,
                    ContractTerm::Int { bv: a, .. },
                    ContractTerm::Int { bv: b, .. },
                ) => Ok(ContractTerm::Int {
                    bv: solver.bv_sdiv_srem(&a, &b).0,
                    orig_width: MATH_WIDTH,
                    orig_signed: true,
                }),
                (
                    BinaryOp::Mod,
                    ContractTerm::Int { bv: a, .. },
                    ContractTerm::Int { bv: b, .. },
                ) => Ok(ContractTerm::Int {
                    bv: solver.bv_sdiv_srem(&a, &b).1,
                    orig_width: MATH_WIDTH,
                    orig_signed: true,
                }),
                (
                    BinaryOp::BitAnd,
                    ContractTerm::Int {
                        bv: a,
                        orig_width,
                        orig_signed,
                    },
                    ContractTerm::Int { bv: b, .. },
                ) => Ok(ContractTerm::Int {
                    bv: solver.bv_and(&a, &b),
                    orig_width,
                    orig_signed,
                }),
                (
                    BinaryOp::BitOr,
                    ContractTerm::Int {
                        bv: a,
                        orig_width,
                        orig_signed,
                    },
                    ContractTerm::Int { bv: b, .. },
                ) => Ok(ContractTerm::Int {
                    bv: solver.bv_or(&a, &b),
                    orig_width,
                    orig_signed,
                }),
                (
                    BinaryOp::BitXor,
                    ContractTerm::Int {
                        bv: a,
                        orig_width,
                        orig_signed,
                    },
                    ContractTerm::Int { bv: b, .. },
                ) => Ok(ContractTerm::Int {
                    bv: solver.bv_xor(&a, &b),
                    orig_width,
                    orig_signed,
                }),
                (
                    BinaryOp::Shl,
                    ContractTerm::Int { bv: a, .. },
                    ContractTerm::Int { bv: b, .. },
                ) => Ok(ContractTerm::Int {
                    bv: solver.bv_shl(&a, &b),
                    orig_width: MATH_WIDTH,
                    orig_signed: true,
                }),
                (
                    BinaryOp::Shr,
                    ContractTerm::Int { bv: a, .. },
                    ContractTerm::Int { bv: b, .. },
                ) => Ok(ContractTerm::Int {
                    bv: solver.bv_ashr(&a, &b),
                    orig_width: MATH_WIDTH,
                    orig_signed: true,
                }),
                _ => Err(format!("type mismatch in contract operator {op:?}")),
            }
        }
        SpecExpr::Call(name, args) => match (name.as_str(), args.len()) {
            ("min", 2) => {
                let ContractTerm::Int { bv: a, .. } = lower_spec_expr(solver, &args[0], vars)?
                else {
                    return Err(String::from("min() expects integer"));
                };
                let ContractTerm::Int { bv: b, .. } = lower_spec_expr(solver, &args[1], vars)?
                else {
                    return Err(String::from("min() expects integer"));
                };
                let lt = solver.bv_slt(&a, &b);
                Ok(ContractTerm::Int {
                    bv: solver.bv_ite(lt, &a, &b),
                    orig_width: MATH_WIDTH,
                    orig_signed: true,
                })
            }
            ("max", 2) => {
                let ContractTerm::Int { bv: a, .. } = lower_spec_expr(solver, &args[0], vars)?
                else {
                    return Err(String::from("max() expects integer"));
                };
                let ContractTerm::Int { bv: b, .. } = lower_spec_expr(solver, &args[1], vars)?
                else {
                    return Err(String::from("max() expects integer"));
                };
                let gt = solver.bv_slt(&b, &a);
                Ok(ContractTerm::Int {
                    bv: solver.bv_ite(gt, &a, &b),
                    orig_width: MATH_WIDTH,
                    orig_signed: true,
                })
            }
            ("abs", 1) => {
                let ContractTerm::Int { bv: a, .. } = lower_spec_expr(solver, &args[0], vars)?
                else {
                    return Err(String::from("abs() expects integer"));
                };
                let neg = solver.bv_neg(&a);
                Ok(ContractTerm::Int {
                    bv: solver.bv_ite(a.sign_bit(), &neg, &a),
                    orig_width: MATH_WIDTH,
                    orig_signed: true,
                })
            }
            _ => Err(format!("unsupported contract function '{name}'")),
        },
    }
}

fn strip_for_lang(src_text: &str, lang: SourceLang) -> String {
    match lang {
        SourceLang::Rust => strip_rust_noncode(src_text),
        SourceLang::Zig | SourceLang::C | SourceLang::Cpp => strip_c_zig_noncode(src_text, false),
        SourceLang::Python => strip_python_noncode(src_text),
        SourceLang::TypeScript => strip_ts_noncode(src_text, false),
    }
}

fn parse_closure_functions(
    entry_file: &std::path::Path,
    src_text: &str,
    lang: SourceLang,
) -> Result<BTreeMap<String, SourceFnDef>, String> {
    let mut all_fns = BTreeMap::new();
    let entry_canon = std::fs::canonicalize(entry_file).ok();

    if entry_file.is_file() {
        if let Ok(closure) = crate::freshness::discover_source_closure(entry_file) {
            for f in closure {
                let f_canon = std::fs::canonicalize(&f).ok();
                if entry_canon.is_some() && f_canon == entry_canon {
                    continue;
                }
                if let Ok(sib_text) = std::fs::read_to_string(&f) {
                    let sib_stripped = strip_for_lang(&sib_text, lang);
                    if let Ok(sib_toks) = lex_code(&sib_stripped, lang) {
                        let mut sib_parser = Parser::new(&sib_toks, lang);
                        if let Ok(sib_fns) = sib_parser.parse_module_functions() {
                            let stem = f
                                .file_stem()
                                .and_then(|s| s.to_str())
                                .unwrap_or("")
                                .to_string();
                            for (fname, def) in sib_fns {
                                if !stem.is_empty() {
                                    all_fns.insert(format!("{stem}::{fname}"), def.clone());
                                    all_fns.insert(format!("{stem}.{fname}"), def.clone());
                                }
                                all_fns.entry(fname).or_insert(def);
                            }
                        }
                    }
                }
            }
        }
    }

    let stripped = strip_for_lang(src_text, lang);
    let toks = lex_code(&stripped, lang)?;
    let mut parser = Parser::new(&toks, lang);
    let entry_fns = parser.parse_module_functions()?;
    for (k, v) in entry_fns {
        all_fns.insert(k, v);
    }
    Ok(all_fns)
}

#[derive(Clone, Debug)]
pub(crate) struct SourceFnSummary {
    pub name: String,
    pub params: Vec<(String, String)>,
    pub return_type: String,
    pub exact_ensures_hint: Option<String>,
    pub uses_loops: bool,
    pub uses_div_or_mod: bool,
    pub uses_sub: bool,
}

fn sexpr_to_spec_str(expr: &SExpr, params: &[String]) -> Option<String> {
    match expr {
        SExpr::Int(v, _) => Some(v.to_string()),
        SExpr::Bool(b) => Some(b.to_string()),
        SExpr::Var(n) if params.iter().any(|p| p == n) => Some(n.clone()),
        SExpr::Unary(op, inner) => {
            let s = sexpr_to_spec_str(inner, params)?;
            match *op {
                "-" => Some(format!("(-({s}))")),
                "!" => Some(format!("(!({s}))")),
                "~" => Some(format!("(~({s}))")),
                _ => None,
            }
        }
        SExpr::Binary(op, l, r) => {
            let ls = sexpr_to_spec_str(l, params)?;
            let rs = sexpr_to_spec_str(r, params)?;
            let mapped = match *op {
                "+%" => "+",
                "-%" => "-",
                "*%" => "*",
                "//" => "/",
                other => other,
            };
            Some(format!("(({ls}) {mapped} ({rs}))"))
        }
        SExpr::MethodCall { recv, method, args } if args.len() == 1 => {
            let ls = sexpr_to_spec_str(recv, params)?;
            let rs = sexpr_to_spec_str(&args[0], params)?;
            match method.as_str() {
                "wrapping_add" => Some(format!("(({ls}) + ({rs}))")),
                "wrapping_sub" => Some(format!("(({ls}) - ({rs}))")),
                "wrapping_mul" => Some(format!("(({ls}) * ({rs}))")),
                "min" => Some(format!("min({ls}, {rs})")),
                "max" => Some(format!("max({ls}, {rs})")),
                _ => None,
            }
        }
        SExpr::Call { name, args } => match (name.as_str(), args.len()) {
            ("min", 2) => Some(format!(
                "min({}, {})",
                sexpr_to_spec_str(&args[0], params)?,
                sexpr_to_spec_str(&args[1], params)?
            )),
            ("max", 2) => Some(format!(
                "max({}, {})",
                sexpr_to_spec_str(&args[0], params)?,
                sexpr_to_spec_str(&args[1], params)?
            )),
            ("abs", 1) => Some(format!("abs({})", sexpr_to_spec_str(&args[0], params)?)),
            _ => None,
        },
        SExpr::Cast(inner, _) => sexpr_to_spec_str(inner, params),
        SExpr::Block { stmts, tail } if stmts.is_empty() => {
            sexpr_to_spec_str(tail.as_deref()?, params)
        }
        _ => None,
    }
}

fn stmts_to_ensures_hint(stmts: &[Stmt], params: &[String]) -> Option<String> {
    match stmts {
        [Stmt::Return(e)] | [Stmt::TailExpr(e)] => match e {
            SExpr::Ternary {
                cond,
                then_e,
                else_e,
            } => {
                let c = sexpr_to_spec_str(cond, params)?;
                let t = sexpr_to_spec_str(then_e, params)?;
                let el = sexpr_to_spec_str(else_e, params)?;
                Some(format!(
                    "(({c}) ==> (result == {t})) && ((!({c})) ==> (result == {el}))"
                ))
            }
            SExpr::Match {
                scrutinee,
                arms,
                default_arm,
            } => {
                let _ = sexpr_to_spec_str(scrutinee, params)?;
                let mut clauses = Vec::new();
                let mut negs = Vec::new();
                for (pats, arm_e) in arms {
                    let av = sexpr_to_spec_str(arm_e, params)?;
                    let pcond = Parser::pat_cond_expr(scrutinee, pats);
                    let pc_s = sexpr_to_spec_str(&pcond, params)?;
                    clauses.push(format!("(({pc_s}) ==> (result == {av}))"));
                    negs.push(format!("(!({pc_s}))"));
                }
                if let Some(def_e) = default_arm {
                    let dv = sexpr_to_spec_str(def_e, params)?;
                    if negs.is_empty() {
                        clauses.push(format!("(result == {dv})"));
                    } else {
                        clauses.push(format!("(({}) ==> (result == {dv}))", negs.join(" && ")));
                    }
                }
                (!clauses.is_empty()).then(|| clauses.join(" && "))
            }
            other => sexpr_to_spec_str(other, params).map(|s| format!("result == {s}")),
        },
        [Stmt::If {
            cond,
            then_body,
            else_body,
        }] => {
            let c = sexpr_to_spec_str(cond, params)?;
            let t = stmts_to_ensures_hint(then_body, params)?;
            let el = stmts_to_ensures_hint(else_body, params)?;
            Some(format!("(({c}) ==> ({t})) && ((!({c})) ==> ({el}))"))
        }
        [Stmt::If {
            cond,
            then_body,
            else_body,
        }, rest @ ..]
            if else_body.is_empty() && !rest.is_empty() =>
        {
            let c = sexpr_to_spec_str(cond, params)?;
            let t = stmts_to_ensures_hint(then_body, params)?;
            let el = stmts_to_ensures_hint(rest, params)?;
            Some(format!("(({c}) ==> ({t})) && ((!({c})) ==> ({el}))"))
        }
        _ => None,
    }
}

fn scan_stmt_features(
    stmts: &[Stmt],
    uses_loops: &mut bool,
    uses_div: &mut bool,
    uses_sub: &mut bool,
) {
    fn scan_expr(e: &SExpr, uses_loops: &mut bool, uses_div: &mut bool, uses_sub: &mut bool) {
        match e {
            SExpr::Binary(op, l, r) => {
                if matches!(*op, "/" | "//" | "%") {
                    *uses_div = true;
                }
                if *op == "-" {
                    *uses_sub = true;
                }
                scan_expr(l, uses_loops, uses_div, uses_sub);
                scan_expr(r, uses_loops, uses_div, uses_sub);
            }
            SExpr::Unary(_, x) | SExpr::Cast(x, _) | SExpr::ArrayRepeat(x, _) => {
                scan_expr(x, uses_loops, uses_div, uses_sub);
            }
            SExpr::Ternary {
                cond,
                then_e,
                else_e,
            } => {
                scan_expr(cond, uses_loops, uses_div, uses_sub);
                scan_expr(then_e, uses_loops, uses_div, uses_sub);
                scan_expr(else_e, uses_loops, uses_div, uses_sub);
            }
            SExpr::Block { stmts, tail } => {
                scan_stmt_features(stmts, uses_loops, uses_div, uses_sub);
                if let Some(t) = tail {
                    scan_expr(t, uses_loops, uses_div, uses_sub);
                }
            }
            SExpr::Call { args, .. } | SExpr::ArrayLit(args) => {
                for a in args {
                    scan_expr(a, uses_loops, uses_div, uses_sub);
                }
            }
            SExpr::MethodCall { recv, args, .. } => {
                scan_expr(recv, uses_loops, uses_div, uses_sub);
                for a in args {
                    scan_expr(a, uses_loops, uses_div, uses_sub);
                }
            }
            SExpr::Index { base, index } => {
                scan_expr(base, uses_loops, uses_div, uses_sub);
                scan_expr(index, uses_loops, uses_div, uses_sub);
            }
            SExpr::Match {
                scrutinee,
                arms,
                default_arm,
            } => {
                scan_expr(scrutinee, uses_loops, uses_div, uses_sub);
                for (_, ae) in arms {
                    scan_expr(ae, uses_loops, uses_div, uses_sub);
                }
                if let Some(de) = default_arm {
                    scan_expr(de, uses_loops, uses_div, uses_sub);
                }
            }
            SExpr::Int(_, _) | SExpr::Bool(_) | SExpr::Var(_) => {}
        }
    }
    for s in stmts {
        match s {
            Stmt::While { cond, body } => {
                *uses_loops = true;
                scan_expr(cond, uses_loops, uses_div, uses_sub);
                scan_stmt_features(body, uses_loops, uses_div, uses_sub);
            }
            Stmt::ForRange {
                start,
                end,
                step,
                body,
                ..
            } => {
                *uses_loops = true;
                scan_expr(start, uses_loops, uses_div, uses_sub);
                scan_expr(end, uses_loops, uses_div, uses_sub);
                if let Some(st) = step {
                    scan_expr(st, uses_loops, uses_div, uses_sub);
                }
                scan_stmt_features(body, uses_loops, uses_div, uses_sub);
            }
            Stmt::If {
                cond,
                then_body,
                else_body,
            } => {
                scan_expr(cond, uses_loops, uses_div, uses_sub);
                scan_stmt_features(then_body, uses_loops, uses_div, uses_sub);
                scan_stmt_features(else_body, uses_loops, uses_div, uses_sub);
            }
            Stmt::Let { init, .. }
            | Stmt::Return(init)
            | Stmt::TailExpr(init)
            | Stmt::Assert(init) => {
                scan_expr(init, uses_loops, uses_div, uses_sub);
            }
            Stmt::Assign { op, rhs, .. } => {
                if *op == Some("-=") {
                    *uses_sub = true;
                }
                scan_expr(rhs, uses_loops, uses_div, uses_sub);
            }
            Stmt::IndexAssign { index, rhs, .. } => {
                scan_expr(index, uses_loops, uses_div, uses_sub);
                scan_expr(rhs, uses_loops, uses_div, uses_sub);
            }
            Stmt::Noop => {}
        }
    }
}

/// Inspect all top-level pure functions in `src_text` (preserving ABI parameter order,
/// inferred types, and candidate exact `ensures` hints) for `spec_infer`.
pub(crate) fn inspect_source_functions(
    src_text: &str,
    lang_str: &str,
) -> Result<Vec<SourceFnSummary>, String> {
    let lang =
        SourceLang::parse(lang_str).ok_or_else(|| format!("unsupported language '{lang_str}'"))?;
    let stripped = strip_for_lang(src_text, lang);
    let toks = lex_code(&stripped, lang)?;
    let mut parser = Parser::new(&toks, lang);
    let fns = parser.parse_module_functions()?;
    let default_ty = match lang {
        SourceLang::Python | SourceLang::TypeScript => "int",
        SourceLang::C | SourceLang::Cpp => "i32",
        SourceLang::Rust | SourceLang::Zig => "u64",
    };

    let mut out = Vec::new();
    for def in fns.into_values() {
        let param_names: Vec<String> = def.params.iter().map(|(n, _)| n.clone()).collect();
        let params: Vec<(String, String)> = def
            .params
            .iter()
            .map(|(n, ty)| {
                (
                    n.clone(),
                    ty.map_or(default_ty, SymType::to_spec_str).to_string(),
                )
            })
            .collect();
        let return_type = def
            .ret_type
            .map_or(default_ty, SymType::to_spec_str)
            .to_string();
        let exact_ensures_hint = stmts_to_ensures_hint(&def.body, &param_names);
        let mut uses_loops = false;
        let mut uses_div_or_mod = false;
        let mut uses_sub = false;
        scan_stmt_features(
            &def.body,
            &mut uses_loops,
            &mut uses_div_or_mod,
            &mut uses_sub,
        );
        out.push(SourceFnSummary {
            name: def.name,
            params,
            return_type,
            exact_ensures_hint,
            uses_loops,
            uses_div_or_mod,
            uses_sub,
        });
    }
    Ok(out)
}

/// Verify a pure source function across Rust, Zig, C, C++, Python (Monty), or TypeScript (`ts_pure`)
/// completely offline at `V2` using the embedded `cellproof-qfbv-cdcl` solver.
///
/// Returns `Ok(AdapterVerifyResult)` (`Proved` at `V2` or `Counterexample` with concrete inputs),
/// or `Err(reason)` when the source uses constructs outside the pure `source_qfbv` model
/// (so callers can fail closed / fall back to `ToolUnavailable`).
pub fn verify_source_function_qfbv(
    src_text: &str,
    lang_str: &str,
    ctx: &VerifyRequestContext,
    vac: &VacuityResult,
    weak_spec_warning: Option<String>,
) -> Result<AdapterVerifyResult, String> {
    let started = Instant::now();
    let lang = SourceLang::parse(lang_str)
        .ok_or_else(|| format!("unsupported source_qfbv language '{lang_str}'"))?;
    let fns = parse_closure_functions(&ctx.entry_file, src_text, lang)?;
    let target_fn = fns
        .get(&ctx.function_name)
        .ok_or_else(|| format!("function '{}' not found for source_qfbv", ctx.function_name))?;

    let ordered_contract_params = resolve_ordered_params(ctx, src_text, lang_str);
    if target_fn.params.len() != ordered_contract_params.len() {
        return Err(format!(
            "parameter count mismatch for '{}': source has {}, spec has {}",
            ctx.function_name,
            target_fn.params.len(),
            ordered_contract_params.len()
        ));
    }

    let ret_ty = target_fn
        .ret_type
        .or_else(|| SymType::parse(&ctx.return_type, lang))
        .ok_or_else(|| format!("unsupported return type '{}'", ctx.return_type))?;

    let mut solver = BvSolver::new();
    let mut init_vars = BTreeMap::new();
    let mut contract_vars = BTreeMap::new();
    let mut param_meta: Vec<(String, SymType)> = Vec::new();
    let mut extra_preconds: Vec<i32> = Vec::new();

    for ((src_name, src_ty_opt), (spec_name, spec_ty_str)) in
        target_fn.params.iter().zip(ordered_contract_params.iter())
    {
        let ty = src_ty_opt
            .or_else(|| SymType::parse(spec_ty_str, lang))
            .ok_or_else(|| format!("unsupported parameter type '{spec_ty_str}'"))?;
        let sym_val = if ty.is_bool {
            let bv = solver.bv_var(spec_name, 1);
            SymVal::Bool(bv.bits[0])
        } else {
            let bv = solver.bv_var(spec_name, ty.width);
            if ty.safe_int53 {
                let max53: i128 = (1i128 << 53) - 1;
                let hi = solver.bv_const(max53 as u128, MATH_WIDTH);
                let lo = solver.bv_const((-max53) as u128, MATH_WIDTH);
                let le_hi = solver.bv_sle(&bv, &hi);
                let ge_lo = solver.bv_sle(&lo, &bv);
                extra_preconds.push(solver.and(le_hi, ge_lo));
            } else if ty.math_unbounded {
                // Keep mathematical `int`/`bigint` inputs inside signed 64-bit input domain
                // (envelope check catches any intermediate overflow past 66 bits!)
                let max64 = solver.bv_const(i64::MAX as u128, MATH_WIDTH);
                let min64 = solver.bv_const((i64::MIN as i128) as u128, MATH_WIDTH);
                let le_hi = solver.bv_sle(&bv, &max64);
                let ge_lo = solver.bv_sle(&min64, &bv);
                extra_preconds.push(solver.and(le_hi, ge_lo));
            }
            SymVal::Int { bv, ty }
        };
        init_vars.insert(src_name.clone(), sym_val.clone());
        contract_vars.insert(spec_name.clone(), to_contract_term(&solver, &sym_val)?);
        param_meta.push((spec_name.clone(), ty));
    }

    let mut env = ExecEnv {
        vars: init_vars,
        has_returned: LIT_FALSE,
        ret_val: None,
    };

    let unwind = (ctx.unwind as usize).clamp(1, MAX_SOURCE_UNROLL);
    let (safety_fail, safety_reason, unwind_fail, envelope_overflow) = {
        let mut exec = SymExec {
            solver: &mut solver,
            lang,
            fns: &fns,
            unwind,
            safety_fail: LIT_FALSE,
            safety_reason: None,
            unwind_fail: LIT_FALSE,
            envelope_overflow: LIT_FALSE,
        };
        exec.exec_stmts(&target_fn.body, &mut env, LIT_TRUE, Some(ret_ty), 0)?;
        (
            exec.safety_fail,
            exec.safety_reason,
            exec.unwind_fail,
            exec.envelope_overflow,
        )
    };

    let ret_val = env.ret_val.ok_or_else(|| {
        format!(
            "function '{}' has no symbolic return value",
            ctx.function_name
        )
    })?;
    contract_vars.insert(String::from("result"), to_contract_term(&solver, &ret_val)?);

    let req_ast = parse_predicate(&ctx.contract.requires_expr)?;
    let ens_ast = parse_predicate(&ctx.contract.ensures_expr)?;
    let ContractTerm::Bool(req_lit) = lower_spec_expr(&mut solver, &req_ast, &contract_vars)?
    else {
        return Err(String::from("requires must be boolean"));
    };
    let ContractTerm::Bool(ens_lit) = lower_spec_expr(&mut solver, &ens_ast, &contract_vars)?
    else {
        return Err(String::from("ensures must be boolean"));
    };

    let mut full_req = req_lit;
    for ep in extra_preconds {
        full_req = solver.and(full_req, ep);
    }
    let not_ret = -env.has_returned;
    let missing_ret = solver.and(full_req, not_ret);
    let fail_any = solver.or_all(&[
        -ens_lit,
        safety_fail,
        unwind_fail,
        missing_ret,
        envelope_overflow,
    ]);
    let query = solver.and(full_req, fail_any);
    solver.assert_true(query);

    let elapsed_ms = started.elapsed().as_millis() as u64;
    let src_label = ctx.entry_file.to_string_lossy().replace('\\', "/");

    match solver.solve(
        DEFAULT_MAX_CONFLICTS,
        ctx.limits.timeout_ms.min(15_000),
        ctx.limits.cancel_token.as_ref(),
    ) {
        SatOutcome::Unsat => Ok(AdapterVerifyResult {
            status: AdapterStatus::Proved,
            assurance_level: String::from("V2"),
            obligations: vec![
                ObligationRecord {
                    detail: format!("witness={:?}", vac.witness),
                    elapsed_ms: 1,
                    function: ctx.function_name.clone(),
                    kind: String::from("vacuity_sat"),
                    obligation_id: format!("{}::vacuity_sat", ctx.function_name),
                    solver: vac.engine.clone(),
                    status: String::from("Proved"),
                },
                ObligationRecord {
                    detail: format!(
                        "Pure-Rust cellproof-source-qfbv proved {} contract offline ({lang_str})",
                        ctx.function_name
                    ),
                    elapsed_ms,
                    function: ctx.function_name.clone(),
                    kind: String::from("contract"),
                    obligation_id: format!("{}::source_symbolic_qfbv", ctx.function_name),
                    solver: String::from("cellproof-qfbv-cdcl"),
                    status: String::from("Proved"),
                },
            ],
            counterexamples: Vec::new(),
            subset_findings: Vec::new(),
            verifier_tool: String::from("cellproof-source-qfbv"),
            verifier_version: String::from(env!("CARGO_PKG_VERSION")),
            artifact_path: None,
            artifact_sha256: None,
            raw_output: String::from("SOURCE_QFBV_VERIFIED"),
            weak_spec_warning,
        }),
        SatOutcome::Sat(model) => {
            let eval_lit = |lit: i32| -> bool {
                if lit == LIT_TRUE {
                    return true;
                }
                if lit == LIT_FALSE {
                    return false;
                }
                let var = (lit.unsigned_abs() - 1) as usize;
                let v = model.get(var).copied().unwrap_or(false);
                if lit < 0 {
                    !v
                } else {
                    v
                }
            };
            // If ONLY envelope_overflow triggered (without a genuine spec/safety/unwind failure),
            // fail closed as Unsupported rather than emitting a false counterexample.
            let is_genuine_fail = !eval_lit(ens_lit)
                || eval_lit(safety_fail)
                || eval_lit(unwind_fail)
                || eval_lit(missing_ret);
            if !is_genuine_fail && eval_lit(envelope_overflow) {
                return Err(String::from(
                    "integer magnitude exceeds 66-bit offline symbolic envelope",
                ));
            }

            let mut inputs = BTreeMap::new();
            for (name, ty) in &param_meta {
                if ty.is_bool {
                    let v = solver.model_u128(&model, name).unwrap_or(0) != 0;
                    inputs.insert(name.clone(), v.to_string());
                } else if ty.signed {
                    let v = solver.model_i128(&model, name, true).unwrap_or(0);
                    inputs.insert(name.clone(), v.to_string());
                } else {
                    let v = solver.model_u128(&model, name).unwrap_or(0);
                    inputs.insert(name.clone(), v.to_string());
                }
            }

            let property_violated = if eval_lit(unwind_fail) {
                format!(
                    "loop unwinding bound ({unwind}) exceeded for `{}`",
                    ctx.function_name
                )
            } else if eval_lit(safety_fail) {
                safety_reason
                    .unwrap_or_else(|| String::from("arithmetic / division safety violated"))
            } else if eval_lit(missing_ret) {
                format!(
                    "function `{}` may exit without returning a value",
                    ctx.function_name
                )
            } else {
                format!(
                    "postcondition ensures `{}` violated",
                    ctx.contract.ensures_expr
                )
            };

            Ok(AdapterVerifyResult {
                status: AdapterStatus::Counterexample,
                assurance_level: String::from("V0"),
                obligations: vec![ObligationRecord {
                    detail: property_violated.clone(),
                    elapsed_ms,
                    function: ctx.function_name.clone(),
                    kind: String::from("contract"),
                    obligation_id: format!("{}::source_symbolic_qfbv", ctx.function_name),
                    solver: String::from("cellproof-qfbv-cdcl"),
                    status: String::from("Counterexample"),
                }],
                counterexamples: vec![CounterexampleRecord {
                    function: ctx.function_name.clone(),
                    file: src_label,
                    line: 1,
                    property_violated: property_violated.clone(),
                    inputs: inputs.clone(),
                    trace_summary: format!(
                        "cellproof-source-qfbv counterexample for {}: {property_violated} inputs={inputs:?}",
                        ctx.function_name
                    ),
                }],
                subset_findings: Vec::new(),
                verifier_tool: String::from("cellproof-source-qfbv"),
                verifier_version: String::from(env!("CARGO_PKG_VERSION")),
                artifact_path: None,
                artifact_sha256: None,
                raw_output: format!("COUNTEREXAMPLE: {property_violated} inputs={inputs:?}"),
                weak_spec_warning,
            })
        }
        SatOutcome::Unknown(reason) => Err(format!("cellproof-source-qfbv inconclusive: {reason}")),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::adapters::AdapterRegistry;
    use crate::runner::{MockRunner, RunnerLimits};
    use cellproof_core::vacuity_ast::ContractSpec;

    fn make_ctx(
        lang: &str,
        entry: std::path::PathBuf,
        fn_name: &str,
        params: &[(&str, &str)],
        ret_ty: &str,
        req: &str,
        ens: &str,
    ) -> VerifyRequestContext {
        let mut pmap = BTreeMap::new();
        let mut order = Vec::new();
        for &(k, v) in params {
            pmap.insert(k.to_string(), v.to_string());
            order.push(k.to_string());
        }
        VerifyRequestContext {
            language: lang.to_string(),
            entry_file: entry,
            function_name: fn_name.to_string(),
            contract: ContractSpec {
                function: fn_name.to_string(),
                params: pmap,
                requires_expr: req.to_string(),
                ensures_expr: ens.to_string(),
            },
            param_order: order,
            return_type: ret_ty.to_string(),
            strict_spec: true,
            unwind: 16,
            lean_model_path: None,
            theorem_name: None,
            v4_spec_path: None,
            v4_spec_sha256: None,
            v4_proof_path: None,
            x86_lean_pkg_dir: None,
            binary_artifact: None,
            limits: RunnerLimits::default(),
        }
    }

    #[test]
    fn offline_source_qfbv_proves_and_refutes_python_monty_with_zero_external_tools() {
        let tmp = tempfile::tempdir().unwrap();
        let py_ok = tmp.path().join("quota.py");
        std::fs::write(
            &py_ok,
            "def debit(balance: int, amount: int) -> int:\n    if amount > balance:\n        return 0\n    elif amount == 0:\n        return balance\n    else:\n        return balance - amount\n",
        )
        .unwrap();

        let empty_mock = MockRunner::new(Vec::<String>::new(), vec![]);
        let ctx_ok = make_ctx(
            "python",
            py_ok,
            "debit",
            &[("balance", "int"), ("amount", "int")],
            "int",
            "balance >= 0 && balance <= 1000 && amount >= 0 && amount <= 1000",
            "((amount > balance) ==> (result == 0)) && ((amount <= balance) ==> (result == balance - amount))",
        );
        let res = AdapterRegistry::verify(&empty_mock, &ctx_ok);
        assert_eq!(res.status, AdapterStatus::Proved, "raw={}", res.raw_output);
        assert_eq!(res.assurance_level, "V2");
        assert_eq!(res.verifier_tool, "cellproof-source-qfbv");

        // Buggy Python with magic backdoor caught with exact counterexample
        let py_bug = tmp.path().join("bug.py");
        std::fs::write(
            &py_bug,
            "def safe_div(a: int, b: int) -> int:\n    if a == 42:\n        return 999\n    return a // b\n",
        )
        .unwrap();
        let ctx_bug = make_ctx(
            "python",
            py_bug,
            "safe_div",
            &[("a", "int"), ("b", "int")],
            "int",
            "a >= 0 && a <= 100 && b >= 1 && b <= 10",
            "result == a / b",
        );
        let res_bug = AdapterRegistry::verify(&empty_mock, &ctx_bug);
        assert_eq!(res_bug.status, AdapterStatus::Counterexample);
        assert_eq!(
            res_bug.counterexamples[0]
                .inputs
                .get("a")
                .map(String::as_str),
            Some("42")
        );
    }

    #[test]
    fn offline_source_qfbv_proves_rust_zig_c_ts_loops_helpers_and_catches_overflow() {
        let tmp = tempfile::tempdir().unwrap();
        let empty_mock = MockRunner::new(Vec::<String>::new(), vec![]);

        // 1. Rust with intra-file helper + bounded `for` loop
        let rs_ok = tmp.path().join("sum_upto.rs");
        std::fs::write(
            &rs_ok,
            "fn step_add(acc: u64, v: u64) -> u64 { acc.wrapping_add(v) }\npub fn sum_upto(n: u64) -> u64 {\n    let mut s: u64 = 0;\n    for i in 0..n {\n        s = step_add(s, 2);\n    }\n    s\n}\n",
        )
        .unwrap();
        let r_rs = AdapterRegistry::verify(
            &empty_mock,
            &make_ctx(
                "rust",
                rs_ok,
                "sum_upto",
                &[("n", "u64")],
                "u64",
                "n <= 8",
                "result == n * 2",
            ),
        );
        assert_eq!(
            r_rs.status,
            AdapterStatus::Proved,
            "raw={}",
            r_rs.raw_output
        );
        assert_eq!(r_rs.assurance_level, "V2");

        // Rust checked overflow trap caught when `requires` allows u64::MAX
        let rs_ovf = tmp.path().join("ovf.rs");
        std::fs::write(&rs_ovf, "pub fn inc(x: u64) -> u64 { x + 1 }\n").unwrap();
        let r_ovf = AdapterRegistry::verify(
            &empty_mock,
            &make_ctx(
                "rust",
                rs_ovf,
                "inc",
                &[("x", "u64")],
                "u64",
                "x >= 0",
                "result == x + 1",
            ),
        );
        assert_eq!(r_ovf.status, AdapterStatus::Counterexample);
        assert!(
            r_ovf.counterexamples[0]
                .property_violated
                .contains("overflow"),
            "got: {}",
            r_ovf.counterexamples[0].property_violated
        );

        // 2. Zig without `.zean.lean` proved offline at V2!
        let zig_ok = tmp.path().join("clamp.zig");
        std::fs::write(
            &zig_ok,
            "pub fn clamp(x: u64, cap: u64) u64 {\n    if (x > cap) { return cap; }\n    return x;\n}\n",
        )
        .unwrap();
        let r_zig = AdapterRegistry::verify(
            &empty_mock,
            &make_ctx(
                "zig",
                zig_ok,
                "clamp",
                &[("x", "u64"), ("cap", "u64")],
                "u64",
                "cap <= 1000",
                "result == min(x, cap)",
            ),
        );
        assert_eq!(
            r_zig.status,
            AdapterStatus::Proved,
            "raw={}",
            r_zig.raw_output
        );
        assert_eq!(r_zig.assurance_level, "V2");

        // 3. C11 function proved offline at V2!
        let c_ok = tmp.path().join("fee.c");
        std::fs::write(
            &c_ok,
            "#include <stdint.h>\nuint64_t apply_fee(uint64_t amt, uint64_t fee) {\n    if (fee >= amt) { return 0; }\n    return amt - fee;\n}\n",
        )
        .unwrap();
        let r_c = AdapterRegistry::verify(
            &empty_mock,
            &make_ctx(
                "c",
                c_ok,
                "apply_fee",
                &[("amt", "u64"), ("fee", "u64")],
                "u64",
                "amt <= 10000 && fee <= 10000",
                "((fee >= amt) ==> (result == 0)) && ((fee < amt) ==> (result == amt - fee))",
            ),
        );
        assert_eq!(r_c.status, AdapterStatus::Proved, "raw={}", r_c.raw_output);

        // 4. TypeScript `ts_pure` bigint proved offline with zero Z3!
        let ts_ok = tmp.path().join("clamp.ts");
        std::fs::write(
            &ts_ok,
            "export function clamp(x: bigint, cap: bigint): bigint {\n    return x > cap ? cap : x;\n}\n",
        )
        .unwrap();
        let r_ts = AdapterRegistry::verify(
            &empty_mock,
            &make_ctx(
                "typescript",
                ts_ok,
                "clamp",
                &[("x", "bigint"), ("cap", "bigint")],
                "bigint",
                "x >= 0 && cap >= 0 && x <= 1000 && cap <= 1000",
                "result == min(x, cap)",
            ),
        );
        assert_eq!(
            r_ts.status,
            AdapterStatus::Proved,
            "raw={}",
            r_ts.raw_output
        );
        assert_eq!(r_ts.assurance_level, "V2");
    }

    #[test]
    fn offline_source_qfbv_proves_cross_file_helpers_match_switch_and_array_bounds() {
        let tmp = tempfile::tempdir().unwrap();
        let empty_mock = MockRunner::new(Vec::<String>::new(), vec![]);

        // 1. Cross-file Rust `mod helper;` + `match` expression with range pattern
        std::fs::write(
            tmp.path().join("helper.rs"),
            "pub fn bump(x: u64) -> u64 { x.wrapping_add(10) }\n",
        )
        .unwrap();
        let rs_main = tmp.path().join("lib.rs");
        std::fs::write(
            &rs_main,
            "mod helper;\npub fn tier_fee(tier: u64) -> u64 {\n    match tier {\n        0 => 0,\n        1..=2 => helper::bump(tier),\n        _ => 100,\n    }\n}\n",
        )
        .unwrap();
        let r_match = AdapterRegistry::verify(
            &empty_mock,
            &make_ctx(
                "rust",
                rs_main,
                "tier_fee",
                &[("tier", "u64")],
                "u64",
                "tier <= 5",
                "((tier == 0) ==> (result == 0)) && (((tier >= 1) && (tier <= 2)) ==> (result == tier + 10)) && ((tier > 2) ==> (result == 100))",
            ),
        );
        assert_eq!(
            r_match.status,
            AdapterStatus::Proved,
            "raw={}",
            r_match.raw_output
        );

        // 2. Cross-file Python `from util import double_val` + `match` statement
        std::fs::write(
            tmp.path().join("util.py"),
            "def double_val(x: int) -> int:\n    return x * 2\n",
        )
        .unwrap();
        let py_main = tmp.path().join("app.py");
        std::fs::write(
            &py_main,
            "from util import double_val\ndef score(k: int) -> int:\n    match k:\n        case 0:\n            return 1\n        case 1 | 2:\n            return double_val(k)\n        case _:\n            return 9\n",
        )
        .unwrap();
        let r_py_match = AdapterRegistry::verify(
            &empty_mock,
            &make_ctx(
                "python",
                py_main,
                "score",
                &[("k", "int")],
                "int",
                "k >= 0 && k <= 5",
                "((k == 0) ==> (result == 1)) && (((k == 1) || (k == 2)) ==> (result == k * 2)) && ((k >= 3) ==> (result == 9))",
            ),
        );
        assert_eq!(
            r_py_match.status,
            AdapterStatus::Proved,
            "raw={}",
            r_py_match.raw_output
        );

        // 3. C fixed array read/write with automatic OOB safety trap
        let c_arr = tmp.path().join("table.c");
        std::fs::write(
            &c_arr,
            "#include <stdint.h>\nuint64_t lookup(uint64_t idx, uint64_t bonus) {\n    uint64_t arr[4] = {10, 20, 30, 40};\n    arr[1] = 20 + bonus;\n    return arr[idx];\n}\n",
        )
        .unwrap();
        let r_ok = AdapterRegistry::verify(
            &empty_mock,
            &make_ctx(
                "c",
                c_arr.clone(),
                "lookup",
                &[("idx", "u64"), ("bonus", "u64")],
                "u64",
                "idx <= 3 && bonus <= 10",
                "((idx == 1) ==> (result == 20 + bonus)) && ((idx != 1) ==> (result == (idx + 1) * 10))",
            ),
        );
        assert_eq!(
            r_ok.status,
            AdapterStatus::Proved,
            "raw={}",
            r_ok.raw_output
        );

        // Out-of-bounds `idx == 4` must be caught with exact counterexample!
        let r_oob = AdapterRegistry::verify(
            &empty_mock,
            &make_ctx(
                "c",
                c_arr,
                "lookup",
                &[("idx", "u64"), ("bonus", "u64")],
                "u64",
                "idx <= 4 && bonus <= 10",
                "((idx == 1) ==> (result == 20 + bonus)) && ((idx != 1) ==> (result == (idx + 1) * 10))",
            ),
        );
        assert_eq!(r_oob.status, AdapterStatus::Counterexample);
        assert!(
            r_oob.counterexamples[0]
                .property_violated
                .contains("out of bounds"),
            "got: {}",
            r_oob.counterexamples[0].property_violated
        );
        assert_eq!(
            r_oob.counterexamples[0]
                .inputs
                .get("idx")
                .map(String::as_str),
            Some("4")
        );
    }
}
