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
    parse_composite_type, parse_predicate, type_bounds, BinaryOp, CompositeType, Expr as SpecExpr,
    UnaryOp as SpecUnaryOp, VacuityResult,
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
    Int {
        bv: Bv,
        ty: SymType,
    },
    Array(Vec<SymVal>),
    Struct(BTreeMap<String, SymVal>),
    /// Internal placeholder for the inactive payload slot of `None`, `Ok`, or `Err`.
    Uninit,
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
            Self::Struct(_) | Self::Uninit => SymType::fixed(64, false),
        }
    }
}

fn make_option_some(val: SymVal) -> SymVal {
    let mut m = BTreeMap::new();
    m.insert(String::from("is_some"), SymVal::Bool(LIT_TRUE));
    m.insert(String::from("value"), val);
    SymVal::Struct(m)
}

fn make_option_none() -> SymVal {
    let mut m = BTreeMap::new();
    m.insert(String::from("is_some"), SymVal::Bool(LIT_FALSE));
    m.insert(String::from("value"), SymVal::Uninit);
    SymVal::Struct(m)
}

fn make_result_ok(val: SymVal) -> SymVal {
    let mut m = BTreeMap::new();
    m.insert(String::from("is_ok"), SymVal::Bool(LIT_TRUE));
    m.insert(String::from("value"), val);
    m.insert(String::from("err"), SymVal::Uninit);
    SymVal::Struct(m)
}

fn make_result_err(err: SymVal) -> SymVal {
    let mut m = BTreeMap::new();
    m.insert(String::from("is_ok"), SymVal::Bool(LIT_FALSE));
    m.insert(String::from("value"), SymVal::Uninit);
    m.insert(String::from("err"), err);
    SymVal::Struct(m)
}

fn is_option_struct(v: &SymVal) -> bool {
    matches!(v, SymVal::Struct(m) if m.len() == 2 && m.contains_key("is_some") && m.contains_key("value"))
}

fn is_result_struct(v: &SymVal) -> bool {
    matches!(v, SymVal::Struct(m) if m.len() == 3 && m.contains_key("is_ok") && m.contains_key("value") && m.contains_key("err"))
}

fn is_none_sentinel(v: &SymVal) -> bool {
    matches!(
        v,
        SymVal::Struct(m)
            if m.len() == 2
                && matches!(m.get("is_some"), Some(SymVal::Bool(b)) if *b == LIT_FALSE)
                && matches!(m.get("value"), Some(SymVal::Uninit))
    )
}

fn zero_symval_like(solver: &BvSolver, template: &SymVal) -> SymVal {
    match template {
        SymVal::Bool(_) => SymVal::Bool(LIT_FALSE),
        SymVal::Int { ty, .. } => SymVal::Int {
            bv: solver.bv_const(0, ty.width),
            ty: *ty,
        },
        SymVal::Array(elems) => {
            SymVal::Array(elems.iter().map(|e| zero_symval_like(solver, e)).collect())
        }
        SymVal::Struct(fields) => SymVal::Struct(
            fields
                .iter()
                .map(|(k, v)| (k.clone(), zero_symval_like(solver, v)))
                .collect(),
        ),
        SymVal::Uninit => SymVal::Uninit,
    }
}

fn zero_symval_for_type(
    solver: &BvSolver,
    type_str: &str,
    lang: SourceLang,
) -> Result<SymVal, String> {
    match parse_composite_type(type_str) {
        Some(CompositeType::MutScalar(inner)) => zero_symval_for_type(solver, &inner, lang),
        Some(CompositeType::FixedArray { elem, len, .. }) => {
            let z = zero_symval_for_type(solver, &elem, lang)?;
            Ok(SymVal::Array(vec![z; len]))
        }
        Some(CompositeType::Struct { fields, .. }) => {
            let mut m = BTreeMap::new();
            for (fname, fty) in fields {
                m.insert(fname, zero_symval_for_type(solver, &fty, lang)?);
            }
            Ok(SymVal::Struct(m))
        }
        Some(CompositeType::Tuple(elems)) => {
            let mut m = BTreeMap::new();
            for (idx, ety) in elems.into_iter().enumerate() {
                m.insert(idx.to_string(), zero_symval_for_type(solver, &ety, lang)?);
            }
            Ok(SymVal::Struct(m))
        }
        Some(CompositeType::Option(inner)) => {
            let mut m = BTreeMap::new();
            m.insert(String::from("is_some"), SymVal::Bool(LIT_FALSE));
            m.insert(
                String::from("value"),
                zero_symval_for_type(solver, &inner, lang)?,
            );
            Ok(SymVal::Struct(m))
        }
        Some(CompositeType::Result { ok, err }) => {
            let mut m = BTreeMap::new();
            m.insert(String::from("is_ok"), SymVal::Bool(LIT_FALSE));
            m.insert(
                String::from("value"),
                zero_symval_for_type(solver, &ok, lang)?,
            );
            m.insert(
                String::from("err"),
                zero_symval_for_type(solver, &err, lang)?,
            );
            Ok(SymVal::Struct(m))
        }
        None => {
            let ty = SymType::parse(type_str, lang)
                .ok_or_else(|| format!("unsupported type '{type_str}' in source_qfbv"))?;
            if ty.is_bool {
                Ok(SymVal::Bool(LIT_FALSE))
            } else {
                Ok(SymVal::Int {
                    bv: solver.bv_const(0, ty.width),
                    ty,
                })
            }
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
    FieldAssign {
        name: String,
        field: String,
        op: Option<&'static str>,
        rhs: SExpr,
    },
    If {
        cond: SExpr,
        then_body: Vec<Stmt>,
        else_body: Vec<Stmt>,
    },
    IfLet {
        kind: &'static str,
        bind: Option<String>,
        scrutinee: SExpr,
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
    Expr(SExpr),
    Return(SExpr),
    TailExpr(SExpr),
    Noop,
}

#[derive(Clone, Debug)]
enum MatchPat {
    Int(i128),
    Bool(bool),
    Range(i128, i128),
    Adt {
        kind: &'static str,
        bind: Option<String>,
        subpat: Option<Box<MatchPat>>,
    },
}

#[derive(Clone, Debug)]
enum SExpr {
    Int(u128, Option<SymType>),
    Bool(bool),
    NullLit,
    Var(String),
    Unary(&'static str, Box<SExpr>),
    Binary(&'static str, Box<SExpr>, Box<SExpr>),
    Ternary {
        cond: Box<SExpr>,
        then_e: Box<SExpr>,
        else_e: Box<SExpr>,
    },
    Try(Box<SExpr>),
    Orelse(Box<SExpr>, Box<SExpr>),
    EarlyReturn(Box<SExpr>),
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
    FieldAccess {
        base: Box<SExpr>,
        field: String,
    },
    StructLit(Vec<(String, SExpr)>),
    TupleLit(Vec<SExpr>),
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
    enums: BTreeMap<String, i128>,
}

mod exec;
mod parser;
#[cfg(test)]
mod tests;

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

// ---------------------------------------------------------------------------
// Part 4: Contract Predicate Lowering & Top-Level Verification Entrypoint
// ---------------------------------------------------------------------------

#[derive(Clone)]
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
        SymVal::Array(_) | SymVal::Struct(_) | SymVal::Uninit => Err(String::from(
            "aggregate values cannot appear directly in scalar contract",
        )),
    }
}

fn flatten_symval_to_contract(
    solver: &BvSolver,
    prefix: &str,
    val: &SymVal,
    out: &mut BTreeMap<String, ContractTerm>,
) -> Result<(), String> {
    match val {
        SymVal::Bool(_) | SymVal::Int { .. } => {
            out.insert(String::from(prefix), to_contract_term(solver, val)?);
            Ok(())
        }
        SymVal::Array(elems) => {
            for (k, el) in elems.iter().enumerate() {
                flatten_symval_to_contract(solver, &format!("{prefix}[{k}]"), el, out)?;
            }
            Ok(())
        }
        SymVal::Struct(fields) => {
            for (fname, fval) in fields {
                flatten_symval_to_contract(solver, &format!("{prefix}.{fname}"), fval, out)?;
            }
            Ok(())
        }
        SymVal::Uninit => Ok(()),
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
            ("wrap64", 1) => {
                let ContractTerm::Int { bv: a, .. } = lower_spec_expr(solver, &args[0], vars)?
                else {
                    return Err(String::from("wrap64() expects integer"));
                };
                let lo64 = solver.bv_extract(&a, 63, 0);
                Ok(ContractTerm::Int {
                    bv: solver.bv_zero_extend(&lo64, MATH_WIDTH - 64),
                    orig_width: 64,
                    orig_signed: false,
                })
            }
            ("wrapping_add", 2) => {
                let ContractTerm::Int { bv: a, .. } = lower_spec_expr(solver, &args[0], vars)?
                else {
                    return Err(String::from("wrapping_add() expects integer"));
                };
                let ContractTerm::Int { bv: b, .. } = lower_spec_expr(solver, &args[1], vars)?
                else {
                    return Err(String::from("wrapping_add() expects integer"));
                };
                let a64 = solver.bv_extract(&a, 63, 0);
                let b64 = solver.bv_extract(&b, 63, 0);
                let sum64 = solver.bv_add(&a64, &b64);
                Ok(ContractTerm::Int {
                    bv: solver.bv_zero_extend(&sum64, MATH_WIDTH - 64),
                    orig_width: 64,
                    orig_signed: false,
                })
            }
            ("wrapping_sub", 2) => {
                let ContractTerm::Int { bv: a, .. } = lower_spec_expr(solver, &args[0], vars)?
                else {
                    return Err(String::from("wrapping_sub() expects integer"));
                };
                let ContractTerm::Int { bv: b, .. } = lower_spec_expr(solver, &args[1], vars)?
                else {
                    return Err(String::from("wrapping_sub() expects integer"));
                };
                let a64 = solver.bv_extract(&a, 63, 0);
                let b64 = solver.bv_extract(&b, 63, 0);
                let diff64 = solver.bv_sub(&a64, &b64);
                Ok(ContractTerm::Int {
                    bv: solver.bv_zero_extend(&diff64, MATH_WIDTH - 64),
                    orig_width: 64,
                    orig_signed: false,
                })
            }
            ("wrapping_mul", 2) => {
                let ContractTerm::Int { bv: a, .. } = lower_spec_expr(solver, &args[0], vars)?
                else {
                    return Err(String::from("wrapping_mul() expects integer"));
                };
                let ContractTerm::Int { bv: b, .. } = lower_spec_expr(solver, &args[1], vars)?
                else {
                    return Err(String::from("wrapping_mul() expects integer"));
                };
                let a64 = solver.bv_extract(&a, 63, 0);
                let b64 = solver.bv_extract(&b, 63, 0);
                let prod64 = solver.bv_mul(&a64, &b64);
                Ok(ContractTerm::Int {
                    bv: solver.bv_zero_extend(&prod64, MATH_WIDTH - 64),
                    orig_width: 64,
                    orig_signed: false,
                })
            }
            ("old", 1) => {
                let mut old_vars = vars.clone();
                for (k, v) in vars {
                    if let Some(stripped) = k.strip_prefix("old::") {
                        old_vars.insert(String::from(stripped), v.clone());
                    }
                }
                lower_spec_expr(solver, &args[0], &old_vars)
            }
            ("index", 2) => {
                let SpecExpr::Var(base) = &args[0] else {
                    return Err(String::from("index() requires array variable"));
                };
                let ContractTerm::Int { bv: idx_bv, .. } = lower_spec_expr(solver, &args[1], vars)?
                else {
                    return Err(String::from("index() subscript must be integer"));
                };
                let mut elems: Vec<(usize, &ContractTerm)> = Vec::new();
                for k in 0..MAX_ARRAY_LEN {
                    if let Some(v) = vars.get(&format!("{base}[{k}]")) {
                        elems.push((k, v));
                    } else {
                        break;
                    }
                }
                if elems.is_empty() {
                    return Err(format!("unknown spec array '{base}'"));
                }
                match elems[0].1 {
                    ContractTerm::Int {
                        bv: first_bv,
                        orig_width,
                        orig_signed,
                    } => {
                        let mut acc = first_bv.clone();
                        for (k, term) in elems.into_iter().skip(1) {
                            let ContractTerm::Int { bv: ebv, .. } = term else {
                                return Err(String::from("mixed element types in spec array"));
                            };
                            let k_bv = solver.bv_const(k as u128, MATH_WIDTH);
                            let eq = solver.bv_eq(&idx_bv, &k_bv);
                            acc = solver.bv_ite(eq, ebv, &acc);
                        }
                        Ok(ContractTerm::Int {
                            bv: acc,
                            orig_width: *orig_width,
                            orig_signed: *orig_signed,
                        })
                    }
                    ContractTerm::Bool(first_b) => {
                        let mut acc = *first_b;
                        for (k, term) in elems.into_iter().skip(1) {
                            let ContractTerm::Bool(eb) = term else {
                                return Err(String::from("mixed element types in spec array"));
                            };
                            let k_bv = solver.bv_const(k as u128, MATH_WIDTH);
                            let eq = solver.bv_eq(&idx_bv, &k_bv);
                            acc = solver.mux(eq, *eb, acc);
                        }
                        Ok(ContractTerm::Bool(acc))
                    }
                }
            }
            ("len", 1) => {
                let SpecExpr::Var(base) = &args[0] else {
                    return Err(String::from("len() requires array variable"));
                };
                let mut count = 0usize;
                while vars.contains_key(&format!("{base}[{count}]")) {
                    count += 1;
                }
                if count > 0 {
                    Ok(ContractTerm::Int {
                        bv: solver.bv_const(count as u128, MATH_WIDTH),
                        orig_width: MATH_WIDTH,
                        orig_signed: false,
                    })
                } else {
                    Err(format!("unknown array length for '{base}'"))
                }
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
    let mut all_enums = BTreeMap::new();
    let entry_canon = std::fs::canonicalize(entry_file).ok();

    let stripped = strip_for_lang(src_text, lang);
    let toks = lex_code(&stripped, lang)?;
    all_enums.extend(parser::collect_module_enums(&toks, lang));

    let mut sib_lexed: Vec<(String, Vec<Tok>)> = Vec::new();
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
                        all_enums.extend(parser::collect_module_enums(&sib_toks, lang));
                        let stem = f
                            .file_stem()
                            .and_then(|s| s.to_str())
                            .unwrap_or("")
                            .to_string();
                        sib_lexed.push((stem, sib_toks));
                    }
                }
            }
        }
    }

    for (stem, sib_toks) in &sib_lexed {
        let mut sib_parser = Parser::new_with_enums(sib_toks, lang, all_enums.clone());
        if let Ok(sib_fns) = sib_parser.parse_module_functions() {
            for (fname, def) in sib_fns {
                if !stem.is_empty() {
                    all_fns.insert(format!("{stem}::{fname}"), def.clone());
                    all_fns.insert(format!("{stem}.{fname}"), def.clone());
                }
                all_fns.entry(fname).or_insert(def);
            }
        }
    }

    let mut parser = Parser::new_with_enums(&toks, lang, all_enums);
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
            SExpr::Unary(_, x)
            | SExpr::Cast(x, _)
            | SExpr::ArrayRepeat(x, _)
            | SExpr::Try(x)
            | SExpr::EarlyReturn(x) => {
                scan_expr(x, uses_loops, uses_div, uses_sub);
            }
            SExpr::Orelse(l, r) => {
                scan_expr(l, uses_loops, uses_div, uses_sub);
                scan_expr(r, uses_loops, uses_div, uses_sub);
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
            SExpr::FieldAccess { base, .. } => {
                scan_expr(base, uses_loops, uses_div, uses_sub);
            }
            SExpr::StructLit(fields) => {
                for (_, fe) in fields {
                    scan_expr(fe, uses_loops, uses_div, uses_sub);
                }
            }
            SExpr::TupleLit(elems) => {
                for e in elems {
                    scan_expr(e, uses_loops, uses_div, uses_sub);
                }
            }
            SExpr::Int(_, _) | SExpr::Bool(_) | SExpr::NullLit | SExpr::Var(_) => {}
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
            Stmt::IfLet {
                scrutinee,
                then_body,
                else_body,
                ..
            } => {
                scan_expr(scrutinee, uses_loops, uses_div, uses_sub);
                scan_stmt_features(then_body, uses_loops, uses_div, uses_sub);
                scan_stmt_features(else_body, uses_loops, uses_div, uses_sub);
            }
            Stmt::Let { init, .. }
            | Stmt::Return(init)
            | Stmt::TailExpr(init)
            | Stmt::Expr(init)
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
            Stmt::FieldAssign { op, rhs, .. } => {
                if *op == Some("-=") {
                    *uses_sub = true;
                }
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

#[allow(clippy::too_many_arguments)]
fn alloc_param_symval(
    solver: &mut BvSolver,
    spec_name: &str,
    src_ty_opt: Option<SymType>,
    spec_ty_str: &str,
    lang: SourceLang,
    extra_preconds: &mut Vec<i32>,
    param_meta: &mut Vec<(String, SymType)>,
) -> Result<SymVal, String> {
    let alloc_scalar = |solver: &mut BvSolver,
                        var_name: &str,
                        ty: SymType,
                        extra_preconds: &mut Vec<i32>,
                        param_meta: &mut Vec<(String, SymType)>|
     -> SymVal {
        let sym_val = if ty.is_bool {
            let bv = solver.bv_var(var_name, 1);
            SymVal::Bool(bv.bits[0])
        } else {
            let bv = solver.bv_var(var_name, ty.width);
            if ty.safe_int53 {
                let max53: i128 = (1i128 << 53) - 1;
                let hi = solver.bv_const(max53 as u128, MATH_WIDTH);
                let lo = solver.bv_const((-max53) as u128, MATH_WIDTH);
                let le_hi = solver.bv_sle(&bv, &hi);
                let ge_lo = solver.bv_sle(&lo, &bv);
                extra_preconds.push(solver.and(le_hi, ge_lo));
            } else if ty.math_unbounded {
                let max64 = solver.bv_const(i64::MAX as u128, MATH_WIDTH);
                let min64 = solver.bv_const((i64::MIN as i128) as u128, MATH_WIDTH);
                let le_hi = solver.bv_sle(&bv, &max64);
                let ge_lo = solver.bv_sle(&min64, &bv);
                extra_preconds.push(solver.and(le_hi, ge_lo));
            }
            SymVal::Int { bv, ty }
        };
        param_meta.push((String::from(var_name), ty));
        sym_val
    };

    match parse_composite_type(spec_ty_str) {
        Some(CompositeType::MutScalar(inner)) => {
            let ty = src_ty_opt
                .or_else(|| SymType::parse(&inner, lang))
                .ok_or_else(|| format!("unsupported parameter type '{spec_ty_str}'"))?;
            Ok(alloc_scalar(
                solver,
                spec_name,
                ty,
                extra_preconds,
                param_meta,
            ))
        }
        Some(CompositeType::FixedArray { elem, len, .. }) => {
            let mut elems = Vec::with_capacity(len);
            for k in 0..len {
                let ename = format!("{spec_name}[{k}]");
                elems.push(alloc_param_symval(
                    solver,
                    &ename,
                    None,
                    &elem,
                    lang,
                    extra_preconds,
                    param_meta,
                )?);
            }
            Ok(SymVal::Array(elems))
        }
        Some(CompositeType::Struct { fields, .. }) => {
            let mut map = BTreeMap::new();
            for (fname, fty_str) in fields {
                let vname = format!("{spec_name}.{fname}");
                map.insert(
                    fname,
                    alloc_param_symval(
                        solver,
                        &vname,
                        None,
                        &fty_str,
                        lang,
                        extra_preconds,
                        param_meta,
                    )?,
                );
            }
            Ok(SymVal::Struct(map))
        }
        Some(CompositeType::Tuple(elems)) => {
            let mut map = BTreeMap::new();
            for (idx, ety_str) in elems.into_iter().enumerate() {
                let vname = format!("{spec_name}.{idx}");
                map.insert(
                    idx.to_string(),
                    alloc_param_symval(
                        solver,
                        &vname,
                        None,
                        &ety_str,
                        lang,
                        extra_preconds,
                        param_meta,
                    )?,
                );
            }
            Ok(SymVal::Struct(map))
        }
        Some(CompositeType::Option(inner)) => {
            let mut map = BTreeMap::new();
            let tag_name = format!("{spec_name}.is_some");
            map.insert(
                String::from("is_some"),
                alloc_scalar(solver, &tag_name, SymType::BOOL, extra_preconds, param_meta),
            );
            let val_name = format!("{spec_name}.value");
            map.insert(
                String::from("value"),
                alloc_param_symval(
                    solver,
                    &val_name,
                    None,
                    &inner,
                    lang,
                    extra_preconds,
                    param_meta,
                )?,
            );
            Ok(SymVal::Struct(map))
        }
        Some(CompositeType::Result { ok, err }) => {
            let mut map = BTreeMap::new();
            let tag_name = format!("{spec_name}.is_ok");
            map.insert(
                String::from("is_ok"),
                alloc_scalar(solver, &tag_name, SymType::BOOL, extra_preconds, param_meta),
            );
            let val_name = format!("{spec_name}.value");
            map.insert(
                String::from("value"),
                alloc_param_symval(
                    solver,
                    &val_name,
                    None,
                    &ok,
                    lang,
                    extra_preconds,
                    param_meta,
                )?,
            );
            let err_name = format!("{spec_name}.err");
            map.insert(
                String::from("err"),
                alloc_param_symval(
                    solver,
                    &err_name,
                    None,
                    &err,
                    lang,
                    extra_preconds,
                    param_meta,
                )?,
            );
            Ok(SymVal::Struct(map))
        }
        None => {
            let ty = src_ty_opt
                .or_else(|| SymType::parse(spec_ty_str, lang))
                .ok_or_else(|| format!("unsupported parameter type '{spec_ty_str}'"))?;
            Ok(alloc_scalar(
                solver,
                spec_name,
                ty,
                extra_preconds,
                param_meta,
            ))
        }
    }
}

fn finalize_return_symval(
    solver: &BvSolver,
    val: SymVal,
    return_type: &str,
    lang: SourceLang,
) -> Result<SymVal, String> {
    let resize_scalar = |v: SymVal, ty_str: &str| -> Result<SymVal, String> {
        let Some(target) = SymType::parse(ty_str, lang) else {
            return Ok(v);
        };
        match v {
            SymVal::Int { bv, ty } if !target.is_bool => {
                let resized = if bv.width() == target.width {
                    bv
                } else if bv.width() < target.width {
                    let extra = target.width - bv.width();
                    if ty.signed {
                        solver.bv_sign_extend(&bv, extra)
                    } else {
                        solver.bv_zero_extend(&bv, extra)
                    }
                } else {
                    solver.bv_extract(&bv, target.width - 1, 0)
                };
                Ok(SymVal::Int {
                    bv: resized,
                    ty: target,
                })
            }
            other => Ok(other),
        }
    };

    match parse_composite_type(return_type) {
        Some(CompositeType::Option(inner)) => {
            let wrapped = if is_option_struct(&val) {
                val
            } else if lang == SourceLang::Zig {
                make_option_some(val)
            } else {
                return Err(String::from("function return value is not an Option"));
            };
            let SymVal::Struct(mut fields) = wrapped else {
                unreachable!()
            };
            let inner_v = match fields.remove("value") {
                Some(SymVal::Uninit) | None => zero_symval_for_type(solver, &inner, lang)?,
                Some(other) => finalize_return_symval(solver, other, &inner, lang)?,
            };
            fields.insert(String::from("value"), inner_v);
            Ok(SymVal::Struct(fields))
        }
        Some(CompositeType::Result { ok, err }) => {
            if !is_result_struct(&val) {
                return Err(String::from("function return value is not a Result"));
            }
            let SymVal::Struct(mut fields) = val else {
                unreachable!()
            };
            let ok_v = match fields.remove("value") {
                Some(SymVal::Uninit) | None => zero_symval_for_type(solver, &ok, lang)?,
                Some(other) => finalize_return_symval(solver, other, &ok, lang)?,
            };
            let err_v = match fields.remove("err") {
                Some(SymVal::Uninit) | None => zero_symval_for_type(solver, &err, lang)?,
                Some(other) => finalize_return_symval(solver, other, &err, lang)?,
            };
            fields.insert(String::from("value"), ok_v);
            fields.insert(String::from("err"), err_v);
            Ok(SymVal::Struct(fields))
        }
        None => resize_scalar(val, return_type),
        _ => Ok(val),
    }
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
        .or_else(|| SymType::parse(&ctx.return_type, lang));
    let ret_is_composite = parse_composite_type(&ctx.return_type).is_some();
    if ret_ty.is_none() && !ret_is_composite {
        return Err(format!("unsupported return type '{}'", ctx.return_type));
    }

    let mut solver = BvSolver::new();
    let mut init_vars = BTreeMap::new();
    let mut pre_contract_vars = BTreeMap::new();
    let mut param_meta: Vec<(String, SymType)> = Vec::new();
    let mut extra_preconds: Vec<i32> = Vec::new();

    for ((src_name, src_ty_opt), (spec_name, spec_ty_str)) in
        target_fn.params.iter().zip(ordered_contract_params.iter())
    {
        let sym_val = alloc_param_symval(
            &mut solver,
            spec_name,
            *src_ty_opt,
            spec_ty_str,
            lang,
            &mut extra_preconds,
            &mut param_meta,
        )?;
        init_vars.insert(src_name.clone(), sym_val.clone());
        flatten_symval_to_contract(&solver, spec_name, &sym_val, &mut pre_contract_vars)?;
        flatten_symval_to_contract(
            &solver,
            &format!("old::{spec_name}"),
            &sym_val,
            &mut pre_contract_vars,
        )?;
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
        exec.exec_stmts(&target_fn.body, &mut env, LIT_TRUE, ret_ty, 0)?;
        (
            exec.safety_fail,
            exec.safety_reason,
            exec.unwind_fail,
            exec.envelope_overflow,
        )
    };

    let raw_ret_val = env.ret_val.ok_or_else(|| {
        format!(
            "function '{}' has no symbolic return value",
            ctx.function_name
        )
    })?;
    let ret_val = finalize_return_symval(&solver, raw_ret_val, &ctx.return_type, lang)?;

    // Build post-state contract environment: keep `old::*` from pre-entry, update live params from post-exit!
    let mut post_contract_vars = pre_contract_vars.clone();
    for ((src_name, _), (spec_name, _)) in
        target_fn.params.iter().zip(ordered_contract_params.iter())
    {
        if let Some(post_v) = env.vars.get(src_name) {
            flatten_symval_to_contract(&solver, spec_name, post_v, &mut post_contract_vars)?;
        }
    }
    flatten_symval_to_contract(&solver, "result", &ret_val, &mut post_contract_vars)?;

    let req_ast = parse_predicate(&ctx.contract.requires_expr)?;
    let ens_ast = parse_predicate(&ctx.contract.ensures_expr)?;
    let ContractTerm::Bool(req_lit) = lower_spec_expr(&mut solver, &req_ast, &pre_contract_vars)?
    else {
        return Err(String::from("requires must be boolean"));
    };
    let ContractTerm::Bool(ens_lit) = lower_spec_expr(&mut solver, &ens_ast, &post_contract_vars)?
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
        SatOutcome::Unsat => {
            let rup = solver
                .verify_last_unsat_rup()
                .map_err(|e| format!("RUP proof verification failed: {e}"))?;
            Ok(AdapterVerifyResult {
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
                            "Pure-Rust cellproof-source-qfbv proved {} contract offline ({lang_str}; rup_checked=true, clauses={}, derived={})",
                            ctx.function_name, rup.original_clause_count, rup.derived_clause_count
                        ),
                        elapsed_ms,
                        function: ctx.function_name.clone(),
                        kind: String::from("contract"),
                        obligation_id: format!("{}::source_symbolic_qfbv", ctx.function_name),
                        solver: String::from("cellproof-qfbv-cdcl+rup"),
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
            })
        }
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
