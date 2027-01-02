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

use cellproof_core::receipt::ObligationRecord;
use cellproof_core::vacuity_ast::{
    is_mutable_param_type, parse_composite_type, parse_predicate, type_bounds, CompositeType,
    VacuityResult,
};

use crate::adapters::{
    resolve_ordered_params, AdapterStatus, AdapterVerifyResult, CalleeContractSummary,
    CounterexampleRecord, VerifyRequestContext,
};
use crate::qfbv_solver::{
    lower_contract_expr_dyn, Bv, BvSolver, ContractBvTerm, SatOutcome, DEFAULT_MAX_CONFLICTS,
    LIT_FALSE, LIT_TRUE,
};

const MATH_WIDTH: usize = 132;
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
    Slice {
        elems: Vec<SymVal>,
        len_bv: Bv,
    },
    Struct(BTreeMap<String, SymVal>),
    /// Internal placeholder for the inactive payload slot of `None`, `Ok`, or `Err`.
    Uninit,
}

impl SymVal {
    fn ty(&self) -> SymType {
        match self {
            Self::Bool(_) => SymType::BOOL,
            Self::Int { ty, .. } => *ty,
            Self::Array(elems) | Self::Slice { elems, .. } => elems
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
        SymVal::Slice { elems, len_bv } => SymVal::Slice {
            elems: elems.iter().map(|e| zero_symval_like(solver, e)).collect(),
            len_bv: solver.bv_const(0, len_bv.width()),
        },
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
        Some(CompositeType::BoundedSlice { elem, max_len, .. }) => {
            let z = zero_symval_for_type(solver, &elem, lang)?;
            let len_w = match lang {
                SourceLang::Python | SourceLang::TypeScript => MATH_WIDTH,
                _ => 64,
            };
            Ok(SymVal::Slice {
                elems: vec![z; max_len],
                len_bv: solver.bv_const(0, len_w),
            })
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
    Lifetime(String),
    Str(String),
    ByteStr(Vec<u8>),
    Unsupported(String),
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

fn parse_escaped_byte_or_char(
    bytes: &[u8],
    src: &str,
    pos: usize,
    is_byte: bool,
) -> Option<(u32, usize)> {
    let n = bytes.len();
    if pos >= n {
        return None;
    }
    if bytes[pos] != b'\\' {
        if is_byte {
            return Some((u32::from(bytes[pos]), pos + 1));
        }
        let ch = src[pos..].chars().next()?;
        return Some((ch as u32, pos + ch.len_utf8()));
    }
    let j = pos + 1;
    if j >= n {
        return None;
    }
    match bytes[j] {
        b'n' => Some((u32::from(b'\n'), j + 1)),
        b'r' => Some((u32::from(b'\r'), j + 1)),
        b't' => Some((u32::from(b'\t'), j + 1)),
        b'0' => Some((0, j + 1)),
        b'\\' => Some((u32::from(b'\\'), j + 1)),
        b'\'' => Some((u32::from(b'\''), j + 1)),
        b'"' => Some((u32::from(b'"'), j + 1)),
        b'x' => {
            if j + 3 <= n {
                let hex = std::str::from_utf8(&bytes[j + 1..j + 3]).ok()?;
                let v = u32::from_str_radix(hex, 16).ok()?;
                Some((v, j + 3))
            } else {
                None
            }
        }
        b'u' if !is_byte => {
            if j + 1 < n && bytes[j + 1] == b'{' {
                let mut k = j + 2;
                while k < n && bytes[k] != b'}' {
                    k += 1;
                }
                if k < n && bytes[k] == b'}' {
                    let hex = std::str::from_utf8(&bytes[j + 2..k]).ok()?.replace('_', "");
                    let v = u32::from_str_radix(&hex, 16).ok()?;
                    return Some((v, k + 1));
                }
            }
            None
        }
        other => Some((u32::from(other), j + 1)),
    }
}

fn lex_quoted_string(
    bytes: &[u8],
    src: &str,
    start_after_quote: usize,
    quote: u8,
    is_byte: bool,
    cur_line: &mut u32,
) -> (Vec<u8>, usize) {
    let n = bytes.len();
    let mut j = start_after_quote;
    let mut buf = Vec::new();
    while j < n {
        if bytes[j] == quote {
            return (buf, j + 1);
        }
        if bytes[j] == b'\n' {
            *cur_line = cur_line.saturating_add(1);
            buf.push(b'\n');
            j += 1;
            continue;
        }
        if bytes[j] == b'\\' {
            if j + 1 < n && bytes[j + 1] == b'\n' {
                *cur_line = cur_line.saturating_add(1);
                j += 2;
                continue;
            }
            if let Some((cp, next_j)) = parse_escaped_byte_or_char(bytes, src, j, is_byte) {
                if is_byte {
                    buf.push((cp & 0xff) as u8);
                } else if let Some(ch) = char::from_u32(cp) {
                    let mut tmp = [0u8; 4];
                    buf.extend_from_slice(ch.encode_utf8(&mut tmp).as_bytes());
                }
                j = next_j;
                continue;
            }
        }
        buf.push(bytes[j]);
        j += 1;
    }
    (buf, n)
}

fn lex_source_code(raw_src: &str, lang: SourceLang) -> Result<(Vec<Tok>, Vec<u32>), String> {
    let mut out = Vec::new();
    let mut lines = Vec::new();
    let bytes = raw_src.as_bytes();
    let n = bytes.len();
    let mut i = 0usize;
    let mut cur_line = 1u32;
    let mut indent_stack: Vec<usize> = vec![0];
    let mut at_line_start = true;
    let mut paren_depth = 0usize;

    macro_rules! push_tok {
        ($tok:expr) => {{
            out.push($tok);
            lines.push(cur_line);
        }};
    }

    while i < n {
        // Skip C/C++ preprocessor directives (`#include`, `#define`, etc., including `\` continuations)
        if lang.is_c_like() && at_line_start {
            let mut k = i;
            while k < n && matches!(bytes[k], b' ' | b'\t') {
                k += 1;
            }
            if k < n && bytes[k] == b'#' {
                while k < n {
                    if bytes[k] == b'\n' {
                        let continued = k > 0 && bytes[k - 1] == b'\\';
                        cur_line = cur_line.saturating_add(1);
                        k += 1;
                        if !continued {
                            break;
                        }
                    } else {
                        k += 1;
                    }
                }
                i = k;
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
            // Blank line or full-line Python `#` comment does not alter indentation
            if bytes[k] == b'\n' || bytes[k] == b'\r' {
                if bytes[k] == b'\n' {
                    cur_line = cur_line.saturating_add(1);
                }
                i = k + 1;
                continue;
            }
            if bytes[k] == b'#' {
                while k < n && bytes[k] != b'\n' {
                    k += 1;
                }
                if k < n && bytes[k] == b'\n' {
                    cur_line = cur_line.saturating_add(1);
                    k += 1;
                }
                i = k;
                continue;
            }
            i = k;
            at_line_start = false;
            let top = *indent_stack.last().unwrap_or(&0);
            if col > top {
                indent_stack.push(col);
                push_tok!(Tok::Indent);
            } else {
                while col < *indent_stack.last().unwrap_or(&0) {
                    indent_stack.pop();
                    push_tok!(Tok::Dedent);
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
                    push_tok!(Tok::Newline);
                }
                at_line_start = true;
            } else if lang.is_c_like() {
                at_line_start = true;
            }
            cur_line = cur_line.saturating_add(1);
            continue;
        }

        // Line comments
        if lang == SourceLang::Python && b == b'#' {
            while i < n && bytes[i] != b'\n' {
                i += 1;
            }
            continue;
        }
        if lang != SourceLang::Python && b == b'/' && i + 1 < n && bytes[i + 1] == b'/' {
            while i < n && bytes[i] != b'\n' {
                i += 1;
            }
            continue;
        }
        // Block comments (nested in Rust/Zig, non-nested in C/C++/TS)
        if lang != SourceLang::Python && b == b'/' && i + 1 < n && bytes[i + 1] == b'*' {
            let nested = matches!(lang, SourceLang::Rust | SourceLang::Zig);
            let mut depth = 1usize;
            i += 2;
            while i < n && depth > 0 {
                if bytes[i] == b'\n' {
                    cur_line = cur_line.saturating_add(1);
                    i += 1;
                } else if nested && i + 1 < n && bytes[i] == b'/' && bytes[i + 1] == b'*' {
                    depth += 1;
                    i += 2;
                } else if i + 1 < n && bytes[i] == b'*' && bytes[i + 1] == b'/' {
                    depth -= 1;
                    i += 2;
                } else {
                    i += 1;
                }
            }
            continue;
        }

        at_line_start = false;

        // Rust raw strings `r#"..."#`, `br#"..."#`, `cr#"..."#`
        if lang == SourceLang::Rust && matches!(b, b'r' | b'b' | b'c') {
            let mut j = i;
            let is_byte = bytes[j] == b'b';
            if matches!(bytes[j], b'b' | b'c') {
                j += 1;
            }
            if j < n && bytes[j] == b'r' {
                let mut k = j + 1;
                while k < n && bytes[k] == b'#' {
                    k += 1;
                }
                if k < n && bytes[k] == b'"' {
                    let hashes = k - (j + 1);
                    let content_start = k + 1;
                    let mut p = content_start;
                    let mut end_idx = n;
                    let mut content_end = n;
                    while p < n {
                        if bytes[p] == b'\n' {
                            cur_line = cur_line.saturating_add(1);
                        }
                        if bytes[p] == b'"'
                            && p + 1 + hashes <= n
                            && bytes[p + 1..p + 1 + hashes].iter().all(|&c| c == b'#')
                        {
                            content_end = p;
                            end_idx = p + 1 + hashes;
                            break;
                        }
                        p += 1;
                    }
                    let slice = &bytes[content_start..content_end];
                    if is_byte {
                        push_tok!(Tok::ByteStr(slice.to_vec()));
                    } else {
                        push_tok!(Tok::Str(String::from_utf8_lossy(slice).into_owned()));
                    }
                    i = end_idx;
                    continue;
                }
            }
        }

        // Rust byte literal `b'x'` and byte string `b"..."` / c-string `c"..."`
        if lang == SourceLang::Rust && b == b'b' && i + 1 < n && bytes[i + 1] == b'\'' {
            if let Some((bv, next_j)) = parse_escaped_byte_or_char(bytes, raw_src, i + 2, true) {
                if next_j < n && bytes[next_j] == b'\'' {
                    push_tok!(Tok::Int(
                        u128::from(bv & 0xff),
                        Some(SymType::fixed(8, false))
                    ));
                    i = next_j + 1;
                    continue;
                }
            }
            push_tok!(Tok::Unsupported(String::from("malformed byte literal")));
            i += 2;
            continue;
        }
        if lang == SourceLang::Rust && matches!(b, b'b' | b'c') && i + 1 < n && bytes[i + 1] == b'"'
        {
            let is_byte = b == b'b';
            let (buf, next_i) =
                lex_quoted_string(bytes, raw_src, i + 2, b'"', is_byte, &mut cur_line);
            if is_byte {
                push_tok!(Tok::ByteStr(buf));
            } else {
                push_tok!(Tok::Str(String::from_utf8_lossy(&buf).into_owned()));
            }
            i = next_i;
            continue;
        }

        // Python string prefixes `r"..."`, `b"..."`, `f"..."`, triple quotes `"""..."""`, `'''...'''`
        if lang == SourceLang::Python {
            let mut prefix_len = 0usize;
            let mut is_fstring = false;
            let mut is_byte = false;
            let mut is_raw = false;
            if matches!(b, b'r' | b'R' | b'b' | b'B' | b'f' | b'F' | b'u' | b'U') {
                let mut k = i;
                while k < n
                    && k - i < 2
                    && matches!(
                        bytes[k],
                        b'r' | b'R' | b'b' | b'B' | b'f' | b'F' | b'u' | b'U'
                    )
                {
                    if matches!(bytes[k], b'f' | b'F') {
                        is_fstring = true;
                    }
                    if matches!(bytes[k], b'b' | b'B') {
                        is_byte = true;
                    }
                    if matches!(bytes[k], b'r' | b'R') {
                        is_raw = true;
                    }
                    k += 1;
                }
                if k < n && matches!(bytes[k], b'"' | b'\'') {
                    prefix_len = k - i;
                }
            }
            let qpos = i + prefix_len;
            if qpos < n && matches!(bytes[qpos], b'"' | b'\'') {
                let quote = bytes[qpos];
                let is_triple =
                    qpos + 2 < n && bytes[qpos + 1] == quote && bytes[qpos + 2] == quote;
                if is_triple {
                    let start_c = qpos + 3;
                    let mut p = start_c;
                    let mut end_c = n;
                    let mut end_i = n;
                    while p < n {
                        if bytes[p] == b'\n' {
                            cur_line = cur_line.saturating_add(1);
                            p += 1;
                            continue;
                        }
                        if !is_raw && bytes[p] == b'\\' && p + 1 < n {
                            if bytes[p + 1] == b'\n' {
                                cur_line = cur_line.saturating_add(1);
                            }
                            p += 2;
                            continue;
                        }
                        if p + 2 < n
                            && bytes[p] == quote
                            && bytes[p + 1] == quote
                            && bytes[p + 2] == quote
                        {
                            end_c = p;
                            end_i = p + 3;
                            break;
                        }
                        p += 1;
                    }
                    if is_fstring {
                        push_tok!(Tok::Unsupported(String::from(
                            "Python f-string not modeled"
                        )));
                    } else if is_byte {
                        push_tok!(Tok::ByteStr(bytes[start_c..end_c].to_vec()));
                    } else {
                        push_tok!(Tok::Str(
                            String::from_utf8_lossy(&bytes[start_c..end_c]).into_owned()
                        ));
                    }
                    i = end_i;
                    continue;
                } else {
                    let (buf, next_i) =
                        lex_quoted_string(bytes, raw_src, qpos + 1, quote, is_byte, &mut cur_line);
                    if is_fstring {
                        push_tok!(Tok::Unsupported(String::from(
                            "Python f-string not modeled"
                        )));
                    } else if is_byte {
                        push_tok!(Tok::ByteStr(buf));
                    } else {
                        push_tok!(Tok::Str(String::from_utf8_lossy(&buf).into_owned()));
                    }
                    i = next_i;
                    continue;
                }
            }
        }

        // Standard double-quoted string literal (Rust, Zig, C, C++, TypeScript)
        if b == b'"' {
            let (buf, next_i) =
                lex_quoted_string(bytes, raw_src, i + 1, b'"', false, &mut cur_line);
            push_tok!(Tok::Str(String::from_utf8_lossy(&buf).into_owned()));
            i = next_i;
            continue;
        }

        // Single-quoted literal: TS string, OR Rust/C/C++/Zig char literal, OR Rust lifetime `'a`
        if b == b'\'' {
            if lang == SourceLang::TypeScript {
                let (buf, next_i) =
                    lex_quoted_string(bytes, raw_src, i + 1, b'\'', false, &mut cur_line);
                push_tok!(Tok::Str(String::from_utf8_lossy(&buf).into_owned()));
                i = next_i;
                continue;
            }
            // Try char literal `'x'` / `'\n'` / `'\xHH'` / `'\u{...}'` first
            if let Some((cp, next_j)) = parse_escaped_byte_or_char(bytes, raw_src, i + 1, false) {
                if next_j < n && bytes[next_j] == b'\'' {
                    let char_ty = match lang {
                        SourceLang::Rust => SymType::fixed(32, false),
                        SourceLang::Zig => SymType::fixed(8, false),
                        _ => SymType::fixed(8, true),
                    };
                    push_tok!(Tok::Int(u128::from(cp), Some(char_ty)));
                    i = next_j + 1;
                    continue;
                }
            }
            // Rust lifetime or loop label: `'static`, `'a`, `'_`
            if lang == SourceLang::Rust
                && i + 1 < n
                && (bytes[i + 1].is_ascii_alphabetic() || bytes[i + 1] == b'_')
            {
                let start_lt = i + 1;
                let mut k = start_lt;
                while k < n && (bytes[k].is_ascii_alphanumeric() || bytes[k] == b'_') {
                    k += 1;
                }
                push_tok!(Tok::Lifetime(raw_src[start_lt..k].to_string()));
                i = k;
                continue;
            }
            push_tok!(Tok::Unsupported(String::from(
                "unsupported token character '''"
            )));
            i += 1;
            continue;
        }

        // Backtick template literal in TS
        if b == b'`' && lang == SourceLang::TypeScript {
            let (_, next_i) = lex_quoted_string(bytes, raw_src, i + 1, b'`', false, &mut cur_line);
            push_tok!(Tok::Unsupported(String::from(
                "TypeScript template literal not modeled"
            )));
            i = next_i;
            continue;
        }

        // Number literal (float or 128-bit literals emit per-token `Tok::Unsupported` instead of aborting file)
        if b.is_ascii_digit() {
            let start = i;
            while i < n && (bytes[i].is_ascii_alphanumeric() || bytes[i] == b'_') {
                i += 1;
            }
            if i + 1 < n && bytes[i] == b'.' && bytes[i + 1].is_ascii_digit() {
                i += 1;
                while i < n && (bytes[i].is_ascii_alphanumeric() || bytes[i] == b'_') {
                    i += 1;
                }
                push_tok!(Tok::Unsupported(String::from(
                    "floating-point literals are not supported in source_qfbv"
                )));
                continue;
            }
            match parse_int_literal(&raw_src[start..i], lang) {
                Ok((val, hint)) => push_tok!(Tok::Int(val, hint)),
                Err(msg) => push_tok!(Tok::Unsupported(msg)),
            }
            continue;
        }

        // Identifier / keyword
        if b.is_ascii_alphabetic() || b == b'_' {
            let start = i;
            while i < n && (bytes[i].is_ascii_alphanumeric() || bytes[i] == b'_') {
                i += 1;
            }
            let word = &raw_src[start..i];
            match (lang, word) {
                (SourceLang::Python, "True") => push_tok!(Tok::Bool(true)),
                (SourceLang::Python, "False") => push_tok!(Tok::Bool(false)),
                (_, "true") if lang != SourceLang::Python => push_tok!(Tok::Bool(true)),
                (_, "false") if lang != SourceLang::Python => push_tok!(Tok::Bool(false)),
                _ => push_tok!(Tok::Ident(word.to_string())),
            }
            continue;
        }

        // Multi-character operators (longest match first)
        let rem = &raw_src[i..];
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
            push_tok!(Tok::Sym(sym));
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
            push_tok!(Tok::Sym(s));
            i += 1;
            continue;
        }
        // Per-token unsupported marker instead of aborting the whole file
        let ch = raw_src[i..].chars().next().unwrap_or('?');
        push_tok!(Tok::Unsupported(format!(
            "unsupported token character '{ch}'"
        )));
        i += ch.len_utf8();
    }

    if lang == SourceLang::Python {
        if !matches!(
            out.last(),
            None | Some(Tok::Newline | Tok::Indent | Tok::Dedent)
        ) {
            push_tok!(Tok::Newline);
        }
        while indent_stack.len() > 1 {
            indent_stack.pop();
            push_tok!(Tok::Dedent);
        }
    }
    Ok((out, lines))
}

// ---------------------------------------------------------------------------
// Part 2: Pure Source AST & Multi-Language Parser
// ---------------------------------------------------------------------------

#[derive(Clone, Debug)]
struct TaggedEnumInfo {
    total_variants: usize,
    unit_variants: BTreeMap<String, usize>,
    payload_variants: BTreeMap<String, (usize, SymType)>,
    payload_spec: String,
    payload_ty: SymType,
}

#[derive(Clone, Debug)]
enum ParamDomain {
    ClosedDiscs(Vec<i128>),
    TaggedCanonical { total: usize, unit_tags: Vec<usize> },
}

#[derive(Clone, Debug)]
struct SourceFnDef {
    name: String,
    params: Vec<(String, Option<SymType>)>,
    param_specs: Vec<Option<String>>,
    param_domains: BTreeMap<String, ParamDomain>,
    str_param_paths: Vec<String>,
    ret_type: Option<SymType>,
    ret_spec: Option<String>,
    start_line: u32,
    body: Vec<Stmt>,
    unmodeled_reason: Option<String>,
}

#[derive(Clone, Debug)]
enum Stmt {
    Line(u32),
    Let {
        name: String,
        ty: Option<SymType>,
        init: SExpr,
    },
    LetTuple {
        names: Vec<String>,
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
        pat: MatchPat,
        scrutinee: SExpr,
        then_body: Vec<Stmt>,
        else_body: Vec<Stmt>,
    },
    LetElse {
        pat: MatchPat,
        scrutinee: SExpr,
        else_body: Vec<Stmt>,
    },
    CopyFromSlice {
        name: String,
        start: Option<SExpr>,
        end: Option<SExpr>,
        inclusive: bool,
        src: SExpr,
    },
    While {
        cond: SExpr,
        body: Vec<Stmt>,
    },
    Loop {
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
    ForEach {
        idx_var: Option<String>,
        var: String,
        skip: Option<SExpr>,
        iter: SExpr,
        body: Vec<Stmt>,
    },
    Break,
    Continue,
    Assert(SExpr),
    LoopInvariant(SExpr),
    LoopDecreases(SExpr),
    Expr(SExpr),
    Return(SExpr),
    TailExpr(SExpr),
    Noop,
}

#[derive(Clone, Debug)]
enum MatchPat {
    Wild,
    Bind(String),
    Int(i128),
    Bool(bool),
    Range(i128, i128),
    Bytes(Vec<u8>),
    Tuple(Vec<MatchPat>),
    Adt {
        kind: &'static str,
        bind: Option<String>,
        subpat: Option<Box<MatchPat>>,
    },
    TaggedEnum {
        tag: usize,
        subpat: Option<Box<MatchPat>>,
    },
}

#[derive(Clone, Debug)]
enum SExpr {
    Int(u128, Option<SymType>),
    Bool(bool),
    SymbolicBool,
    ByteSliceLit(Vec<u8>),
    NullLit,
    Range {
        start: Option<Box<SExpr>>,
        end: Option<Box<SExpr>>,
        inclusive: bool,
    },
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
    Subslice {
        base: Box<SExpr>,
        start: Option<Box<SExpr>>,
        end: Option<Box<SExpr>>,
        inclusive: bool,
    },
    ExplicitTrap(&'static str),
    FieldAccess {
        base: Box<SExpr>,
        field: String,
    },
    StructLit(Vec<(String, SExpr)>),
    TupleLit(Vec<SExpr>),
    Match {
        scrutinee: Box<SExpr>,
        arms: Vec<(Vec<MatchPat>, Option<SExpr>, SExpr)>,
        default_arm: Option<Box<SExpr>>,
    },
    Closure {
        params: Vec<String>,
        body: Box<SExpr>,
    },
    FnRef(String),
}

struct Parser<'a> {
    toks: &'a [Tok],
    tok_lines: &'a [u32],
    pos: usize,
    lang: SourceLang,
    enums: BTreeMap<String, i128>,
    closed_enums: BTreeMap<String, Vec<i128>>,
    tagged_enums: BTreeMap<String, TaggedEnumInfo>,
    structs: BTreeMap<String, String>,
    tuple_structs: BTreeMap<String, usize>,
    struct_domains: BTreeMap<String, Vec<(String, ParamDomain)>>,
    struct_str_fields: BTreeMap<String, Vec<String>>,
    consts: BTreeMap<String, SExpr>,
    current_impl_type: Option<(String, Option<String>)>,
}

mod exec;
mod parser;
#[cfg(test)]
mod tests;

// ---------------------------------------------------------------------------
// Part 3: Symbolic Execution Engine over `BvSolver`
// ---------------------------------------------------------------------------

#[derive(Clone, Debug)]
struct SafetySite {
    cond: i32,
    line: u32,
    bug_class: &'static str,
    reason: String,
}

struct SymExec<'a> {
    solver: &'a mut BvSolver,
    lang: SourceLang,
    fns: &'a BTreeMap<String, SourceFnDef>,
    callee_contracts: &'a BTreeMap<String, CalleeContractSummary>,
    root_fn: &'a str,
    active_calls: Vec<String>,
    summary_counter: usize,
    havoc_counter: usize,
    unwind: usize,
    cur_line: u32,
    safety_fail: i32,
    safety_sites: Vec<SafetySite>,
    unwind_fail: i32,
    envelope_overflow: i32,
}

#[derive(Clone)]
struct ExecEnv {
    vars: BTreeMap<String, SymVal>,
    has_returned: i32,
    has_broken: i32,
    has_continued: i32,
    ret_val: Option<SymVal>,
}

// ---------------------------------------------------------------------------
// Part 4: Contract Predicate Lowering & Top-Level Verification Entrypoint
// ---------------------------------------------------------------------------

fn to_contract_term(solver: &BvSolver, val: &SymVal) -> Result<ContractBvTerm, String> {
    match val {
        SymVal::Bool(b) => Ok(ContractBvTerm::Bool(*b)),
        SymVal::Int { bv, ty } => {
            let signed_bv = if ty.signed {
                bv.clone()
            } else {
                solver.bv_zero_extend(bv, 1)
            };
            Ok(ContractBvTerm::Int {
                bv: signed_bv,
                orig_width: ty.width,
                orig_signed: ty.signed,
            })
        }
        SymVal::Array(_) | SymVal::Slice { .. } | SymVal::Struct(_) | SymVal::Uninit => Err(
            String::from("aggregate values cannot appear directly in scalar contract"),
        ),
    }
}

fn flatten_symval_to_contract(
    solver: &BvSolver,
    prefix: &str,
    val: &SymVal,
    out: &mut BTreeMap<String, ContractBvTerm>,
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
        SymVal::Slice { elems, len_bv } => {
            let signed_len = solver.bv_zero_extend(len_bv, 1);
            out.insert(
                format!("{prefix}.len"),
                ContractBvTerm::Int {
                    bv: signed_len,
                    orig_width: len_bv.width(),
                    orig_signed: false,
                },
            );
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

fn parse_closure_functions(
    entry_file: &std::path::Path,
    src_text: &str,
    lang: SourceLang,
) -> Result<BTreeMap<String, SourceFnDef>, String> {
    let mut all_fns = BTreeMap::new();
    let mut all_enums = BTreeMap::new();
    let mut all_closed_enums = BTreeMap::new();
    let mut all_tagged_enums = BTreeMap::new();
    let mut all_structs = BTreeMap::new();
    let mut all_tuple_structs = BTreeMap::new();
    let mut all_struct_domains = BTreeMap::new();
    let mut all_struct_str_fields = BTreeMap::new();
    let mut all_consts = BTreeMap::new();
    let entry_canon = std::fs::canonicalize(entry_file).ok();

    let (toks, tok_lines) = lex_source_code(src_text, lang)?;
    all_enums.extend(parser::collect_module_enums(&toks, lang));
    all_closed_enums.extend(parser::collect_closed_enums(&toks, lang));
    all_tagged_enums.extend(parser::collect_tagged_enums(&toks, lang));
    for (ename, info) in &all_tagged_enums {
        all_structs.insert(
            ename.clone(),
            format!("{{ __tag: u8, __payload: {} }}", info.payload_spec),
        );
    }
    all_consts.extend(parser::collect_module_consts(&toks, lang));
    let collected = parser::collect_module_structs(
        &toks,
        lang,
        &all_closed_enums,
        &all_tagged_enums,
        &all_consts,
        &all_structs,
    );
    all_structs.extend(collected.structs);
    all_tuple_structs.extend(collected.tuple_structs);
    all_struct_domains.extend(collected.struct_domains);
    all_struct_str_fields.extend(collected.struct_str_fields);

    let mut sib_lexed: Vec<(String, Vec<Tok>, Vec<u32>)> = Vec::new();
    if entry_file.is_file() {
        if let Ok(closure) = crate::freshness::discover_source_closure(entry_file) {
            for f in closure {
                let f_canon = std::fs::canonicalize(&f).ok();
                if entry_canon.is_some() && f_canon == entry_canon {
                    continue;
                }
                if let Ok(sib_text) = std::fs::read_to_string(&f) {
                    if let Ok((sib_toks, sib_lines)) = lex_source_code(&sib_text, lang) {
                        all_enums.extend(parser::collect_module_enums(&sib_toks, lang));
                        all_closed_enums.extend(parser::collect_closed_enums(&sib_toks, lang));
                        all_tagged_enums.extend(parser::collect_tagged_enums(&sib_toks, lang));
                        for (ename, info) in &all_tagged_enums {
                            all_structs.insert(
                                ename.clone(),
                                format!("{{ __tag: u8, __payload: {} }}", info.payload_spec),
                            );
                        }
                        all_consts.extend(parser::collect_module_consts(&sib_toks, lang));
                        let sib_col = parser::collect_module_structs(
                            &sib_toks,
                            lang,
                            &all_closed_enums,
                            &all_tagged_enums,
                            &all_consts,
                            &all_structs,
                        );
                        all_structs.extend(sib_col.structs);
                        all_tuple_structs.extend(sib_col.tuple_structs);
                        all_struct_domains.extend(sib_col.struct_domains);
                        all_struct_str_fields.extend(sib_col.struct_str_fields);
                        let stem = f
                            .file_stem()
                            .and_then(|s| s.to_str())
                            .unwrap_or("")
                            .to_string();
                        sib_lexed.push((stem, sib_toks, sib_lines));
                    }
                }
            }
        }
    }

    for (stem, sib_toks, sib_lines) in &sib_lexed {
        let mut sib_parser = Parser::new_with_context(
            sib_toks,
            sib_lines,
            lang,
            all_enums.clone(),
            all_closed_enums.clone(),
            all_tagged_enums.clone(),
            all_structs.clone(),
            all_tuple_structs.clone(),
            all_struct_domains.clone(),
            all_struct_str_fields.clone(),
            all_consts.clone(),
        );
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

    let mut parser = Parser::new_with_context(
        &toks,
        &tok_lines,
        lang,
        all_enums,
        all_closed_enums,
        all_tagged_enums,
        all_structs,
        all_tuple_structs,
        all_struct_domains,
        all_struct_str_fields,
        all_consts,
    );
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
    let clean: Vec<&Stmt> = stmts
        .iter()
        .filter(|s| !matches!(s, Stmt::Line(_) | Stmt::Noop))
        .collect();
    match clean.as_slice() {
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
                for (pats, _, arm_e) in arms {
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
            let rest_owned: Vec<Stmt> = rest.iter().map(|s| (*s).clone()).collect();
            let c = sexpr_to_spec_str(cond, params)?;
            let t = stmts_to_ensures_hint(then_body, params)?;
            let el = stmts_to_ensures_hint(&rest_owned, params)?;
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
            SExpr::Subslice {
                base, start, end, ..
            } => {
                scan_expr(base, uses_loops, uses_div, uses_sub);
                if let Some(s) = start {
                    scan_expr(s, uses_loops, uses_div, uses_sub);
                }
                if let Some(e) = end {
                    scan_expr(e, uses_loops, uses_div, uses_sub);
                }
            }
            SExpr::Range { start, end, .. } => {
                if let Some(s) = start {
                    scan_expr(s, uses_loops, uses_div, uses_sub);
                }
                if let Some(e) = end {
                    scan_expr(e, uses_loops, uses_div, uses_sub);
                }
            }
            SExpr::ExplicitTrap(_) => {}
            SExpr::Match {
                scrutinee,
                arms,
                default_arm,
            } => {
                scan_expr(scrutinee, uses_loops, uses_div, uses_sub);
                for (_, guard, ae) in arms {
                    if let Some(ge) = guard {
                        scan_expr(ge, uses_loops, uses_div, uses_sub);
                    }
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
            SExpr::Closure { body, .. } => {
                scan_expr(body, uses_loops, uses_div, uses_sub);
            }
            SExpr::Int(_, _)
            | SExpr::Bool(_)
            | SExpr::SymbolicBool
            | SExpr::ByteSliceLit(_)
            | SExpr::NullLit
            | SExpr::Var(_)
            | SExpr::FnRef(_) => {}
        }
    }
    for s in stmts {
        match s {
            Stmt::While { cond, body } => {
                *uses_loops = true;
                scan_expr(cond, uses_loops, uses_div, uses_sub);
                scan_stmt_features(body, uses_loops, uses_div, uses_sub);
            }
            Stmt::Loop { body } => {
                *uses_loops = true;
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
            Stmt::ForEach {
                skip, iter, body, ..
            } => {
                *uses_loops = true;
                if let Some(sk) = skip {
                    scan_expr(sk, uses_loops, uses_div, uses_sub);
                }
                scan_expr(iter, uses_loops, uses_div, uses_sub);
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
            Stmt::LetElse {
                scrutinee,
                else_body,
                ..
            } => {
                scan_expr(scrutinee, uses_loops, uses_div, uses_sub);
                scan_stmt_features(else_body, uses_loops, uses_div, uses_sub);
            }
            Stmt::CopyFromSlice {
                start, end, src, ..
            } => {
                if let Some(s) = start {
                    scan_expr(s, uses_loops, uses_div, uses_sub);
                }
                if let Some(e) = end {
                    scan_expr(e, uses_loops, uses_div, uses_sub);
                }
                scan_expr(src, uses_loops, uses_div, uses_sub);
            }
            Stmt::Let { init, .. }
            | Stmt::LetTuple { init, .. }
            | Stmt::Return(init)
            | Stmt::TailExpr(init)
            | Stmt::Expr(init)
            | Stmt::Assert(init)
            | Stmt::LoopInvariant(init)
            | Stmt::LoopDecreases(init) => {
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
            Stmt::Line(_) | Stmt::Break | Stmt::Continue | Stmt::Noop => {}
        }
    }
}

/// Inspect all top-level pure functions in `src_text` (preserving ABI parameter order,
/// inferred types, and candidate exact `ensures` hints) for `spec_infer` and `bug_hunt`.
pub(crate) fn inspect_source_functions(
    src_text: &str,
    lang_str: &str,
) -> Result<Vec<SourceFnSummary>, String> {
    let lang =
        SourceLang::parse(lang_str).ok_or_else(|| format!("unsupported language '{lang_str}'"))?;
    let (toks, tok_lines) = lex_source_code(src_text, lang)?;
    let mut parser = Parser::new(&toks, &tok_lines, lang);
    let fns = parser.parse_module_functions()?;
    let default_ty = match lang {
        SourceLang::Python | SourceLang::TypeScript => "int",
        SourceLang::C | SourceLang::Cpp => "i32",
        SourceLang::Rust | SourceLang::Zig => "u64",
    };

    let mut out = Vec::new();
    for (map_key, def) in fns {
        let param_names: Vec<String> = def.params.iter().map(|(n, _)| n.clone()).collect();
        let params: Vec<(String, String)> = def
            .params
            .iter()
            .enumerate()
            .map(|(idx, (n, ty))| {
                let spec_s = def
                    .param_specs
                    .get(idx)
                    .and_then(|s| s.clone())
                    .unwrap_or_else(|| ty.map_or(default_ty, SymType::to_spec_str).to_string());
                (n.clone(), spec_s)
            })
            .collect();
        let return_type = def.ret_spec.clone().unwrap_or_else(|| {
            def.ret_type
                .map_or(default_ty, SymType::to_spec_str)
                .to_string()
        });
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
            name: map_key,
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
                let hi = solver.bv_const_i128(max53, MATH_WIDTH);
                let lo = solver.bv_const_i128(-max53, MATH_WIDTH);
                let le_hi = solver.bv_sle(&bv, &hi);
                let ge_lo = solver.bv_sle(&lo, &bv);
                extra_preconds.push(solver.and(le_hi, ge_lo));
            } else if ty.math_unbounded {
                let max64 = solver.bv_const_i128(i128::from(i64::MAX), MATH_WIDTH);
                let min64 = solver.bv_const_i128(i128::from(i64::MIN), MATH_WIDTH);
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
        Some(CompositeType::BoundedSlice { elem, max_len, .. }) => {
            let len_ty = match lang {
                SourceLang::Python | SourceLang::TypeScript => SymType::MATH_INT,
                _ => SymType::fixed(64, false),
            };
            let len_name = format!("{spec_name}.len");
            let len_bv = solver.bv_var(&len_name, len_ty.width);
            let max_bv = solver.bv_const(max_len as u128, len_ty.width);
            let le_max = if len_ty.signed {
                let zero = solver.bv_const(0, len_ty.width);
                let ge0 = solver.bv_sle(&zero, &len_bv);
                let le = solver.bv_sle(&len_bv, &max_bv);
                solver.and(ge0, le)
            } else {
                solver.bv_ule(&len_bv, &max_bv)
            };
            extra_preconds.push(le_max);
            param_meta.push((len_name, len_ty));

            let mut elems = Vec::with_capacity(max_len);
            for k in 0..max_len {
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
            Ok(SymVal::Slice { elems, len_bv })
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
    if let Some(ref reason) = target_fn.unmodeled_reason {
        return Err(reason.clone());
    }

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
        has_broken: LIT_FALSE,
        has_continued: LIT_FALSE,
        ret_val: None,
    };

    let unwind = (ctx.unwind as usize).clamp(1, MAX_SOURCE_UNROLL);
    let (safety_fail, safety_sites, unwind_fail, envelope_overflow) = {
        let mut exec = SymExec {
            solver: &mut solver,
            lang,
            fns: &fns,
            callee_contracts: &ctx.callee_contracts,
            root_fn: &ctx.function_name,
            active_calls: vec![ctx.function_name.clone()],
            summary_counter: 0,
            havoc_counter: 0,
            unwind,
            cur_line: target_fn.start_line.max(1),
            safety_fail: LIT_FALSE,
            safety_sites: Vec::new(),
            unwind_fail: LIT_FALSE,
            envelope_overflow: LIT_FALSE,
        };
        exec.exec_stmts(&target_fn.body, &mut env, LIT_TRUE, ret_ty, 0)?;
        (
            exec.safety_fail,
            exec.safety_sites,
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
    let ContractBvTerm::Bool(req_lit) =
        lower_contract_expr_dyn(&mut solver, &req_ast, &pre_contract_vars)?
    else {
        return Err(String::from("requires must be boolean"));
    };
    let ContractBvTerm::Bool(ens_lit) =
        lower_contract_expr_dyn(&mut solver, &ens_ast, &post_contract_vars)?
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

            let (property_violated, fail_line) = if eval_lit(unwind_fail) {
                (
                    format!(
                        "loop unwinding bound ({unwind}) exceeded for `{}`",
                        ctx.function_name
                    ),
                    target_fn.start_line.max(1) as usize,
                )
            } else if eval_lit(safety_fail) {
                if let Some(site) = safety_sites.iter().find(|s| eval_lit(s.cond)) {
                    (
                        format!("[{}] {}", site.bug_class, site.reason),
                        site.line.max(1) as usize,
                    )
                } else {
                    (
                        String::from("arithmetic / division safety violated"),
                        target_fn.start_line.max(1) as usize,
                    )
                }
            } else if eval_lit(missing_ret) {
                (
                    format!(
                        "function `{}` may exit without returning a value",
                        ctx.function_name
                    ),
                    target_fn.start_line.max(1) as usize,
                )
            } else {
                (
                    format!(
                        "postcondition ensures `{}` violated",
                        ctx.contract.ensures_expr
                    ),
                    target_fn.start_line.max(1) as usize,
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
                    line: fail_line,
                    property_violated: property_violated.clone(),
                    inputs: inputs.clone(),
                    trace_summary: format!(
                        "cellproof-source-qfbv counterexample for {} (line {fail_line}): {property_violated} inputs={inputs:?}",
                        ctx.function_name
                    ),
                }],
                subset_findings: Vec::new(),
                verifier_tool: String::from("cellproof-source-qfbv"),
                verifier_version: String::from(env!("CARGO_PKG_VERSION")),
                artifact_path: None,
                artifact_sha256: None,
                raw_output: format!("COUNTEREXAMPLE: {property_violated} (line {fail_line}) inputs={inputs:?}"),
                weak_spec_warning,
            })
        }
        SatOutcome::Unknown(reason) => Err(format!("cellproof-source-qfbv inconclusive: {reason}")),
    }
}

/// Result of a Zero-Spec safety hunt on a single function (`cellproof hunt`).
#[derive(Clone, Debug)]
pub(crate) enum HuntSafetyOutcome {
    VerifiedSafe {
        original_clauses: usize,
        derived_clauses: usize,
    },
    BugFound {
        line: usize,
        bug_class: String,
        message: String,
        inputs: BTreeMap<String, String>,
    },
    UnwindInconclusive {
        detail: String,
    },
}

/// Zero-Spec symbolic safety check on a single function: proves absence of panics, arithmetic
/// overflow, div-by-zero, shift UB, slice/array OOB, unwrap-on-None/Err, and assertion failures
/// across all inputs (with independent RUP check), OR returns a concrete crashing counterexample
/// pinned to the exact source line.
pub(crate) fn hunt_function_safety_qfbv(
    entry_file: &std::path::Path,
    src_text: &str,
    lang_str: &str,
    fn_name: &str,
    unwind_limit: u32,
    timeout_ms: u32,
) -> Result<HuntSafetyOutcome, String> {
    let lang = SourceLang::parse(lang_str)
        .ok_or_else(|| format!("unsupported source_qfbv language '{lang_str}'"))?;
    let fns = parse_closure_functions(entry_file, src_text, lang)?;
    let target_fn = fns
        .get(fn_name)
        .ok_or_else(|| format!("function '{fn_name}' not found"))?;
    if let Some(ref reason) = target_fn.unmodeled_reason {
        return Err(reason.clone());
    }
    let default_ty = match lang {
        SourceLang::Python | SourceLang::TypeScript => "int",
        SourceLang::C | SourceLang::Cpp => "i32",
        SourceLang::Rust | SourceLang::Zig => "u64",
    };

    let mut solver = BvSolver::new();
    let mut init_vars = BTreeMap::new();
    let mut param_meta: Vec<(String, SymType)> = Vec::new();
    let mut extra_preconds: Vec<i32> = Vec::new();

    for (idx, (pname, pty_opt)) in target_fn.params.iter().enumerate() {
        let spec_str = target_fn
            .param_specs
            .get(idx)
            .and_then(|s| s.clone())
            .unwrap_or_else(|| pty_opt.map_or(default_ty, SymType::to_spec_str).to_string());
        let sym_val = alloc_param_symval(
            &mut solver,
            pname,
            *pty_opt,
            &spec_str,
            lang,
            &mut extra_preconds,
            &mut param_meta,
        )?;
        init_vars.insert(pname.clone(), sym_val);
    }

    fn apply_domain_at_segments(
        solver: &mut BvSolver,
        cur: &SymVal,
        segs: &[&str],
        domain: &ParamDomain,
        extra_preconds: &mut Vec<i32>,
    ) {
        if let Some((&head, rest)) = segs.split_first() {
            if head == "*" {
                match cur {
                    SymVal::Slice { elems, .. } | SymVal::Array(elems) => {
                        for el in elems {
                            apply_domain_at_segments(solver, el, rest, domain, extra_preconds);
                        }
                    }
                    _ => {}
                }
            } else if let SymVal::Struct(m) = cur {
                if let Some(next) = m.get(head) {
                    apply_domain_at_segments(solver, next, rest, domain, extra_preconds);
                }
            }
            return;
        }
        match (cur, domain) {
            (SymVal::Int { bv, ty }, ParamDomain::ClosedDiscs(discs)) if !discs.is_empty() => {
                let mask = if ty.width >= 128 {
                    u128::MAX
                } else {
                    (1u128 << ty.width) - 1
                };
                let mut valid = LIT_FALSE;
                for &d in discs {
                    let c = solver.bv_const((d as u128) & mask, ty.width);
                    let eq = solver.bv_eq(bv, &c);
                    valid = solver.or(valid, eq);
                }
                extra_preconds.push(valid);
            }
            (SymVal::Struct(fields), ParamDomain::TaggedCanonical { total, unit_tags })
                if *total > 0 =>
            {
                if let (
                    Some(SymVal::Int { bv: tag_bv, .. }),
                    Some(SymVal::Int { bv: pay_bv, .. }),
                ) = (fields.get("__tag"), fields.get("__payload"))
                {
                    let tot_c = solver.bv_const(*total as u128, tag_bv.width());
                    let tag_lt = solver.bv_ult(tag_bv, &tot_c);
                    extra_preconds.push(tag_lt);
                    let zero_p = solver.bv_const(0, pay_bv.width());
                    let pay_zero = solver.bv_eq(pay_bv, &zero_p);
                    for &ut in unit_tags {
                        let ut_c = solver.bv_const(ut as u128, tag_bv.width());
                        let is_ut = solver.bv_eq(tag_bv, &ut_c);
                        let imp = solver.or(-is_ut, pay_zero);
                        extra_preconds.push(imp);
                    }
                }
            }
            _ => {}
        }
    }

    // Constrain closed C-like enum and canonical tagged-enum parameters / struct fields / slice elements.
    for (path_key, domain) in &target_fn.param_domains {
        let segs: Vec<&str> = path_key.split('.').collect();
        if let Some((&root_name, rest)) = segs.split_first() {
            if let Some(root_val) = init_vars.get(root_name) {
                apply_domain_at_segments(&mut solver, root_val, rest, domain, &mut extra_preconds);
            }
        }
    }

    fn expr_uses_chars(
        e: &SExpr,
        fns: &BTreeMap<String, SourceFnDef>,
        seen: &mut std::collections::BTreeSet<String>,
    ) -> bool {
        match e {
            SExpr::MethodCall { recv, method, args } => {
                if method == "chars" {
                    return true;
                }
                if let Some(callee) = fns.get(method) {
                    if seen.insert(method.clone()) && stmts_use_chars(&callee.body, fns, seen) {
                        return true;
                    }
                }
                expr_uses_chars(recv, fns, seen)
                    || args.iter().any(|a| expr_uses_chars(a, fns, seen))
            }
            SExpr::Call { name, args } => {
                if let Some(callee) = fns.get(name) {
                    if seen.insert(name.clone()) && stmts_use_chars(&callee.body, fns, seen) {
                        return true;
                    }
                }
                args.iter().any(|a| expr_uses_chars(a, fns, seen))
            }
            SExpr::Unary(_, x)
            | SExpr::Cast(x, _)
            | SExpr::ArrayRepeat(x, _)
            | SExpr::Try(x)
            | SExpr::EarlyReturn(x)
            | SExpr::FieldAccess { base: x, .. }
            | SExpr::Closure { body: x, .. } => expr_uses_chars(x, fns, seen),
            SExpr::Binary(_, l, r) | SExpr::Orelse(l, r) | SExpr::Index { base: l, index: r } => {
                expr_uses_chars(l, fns, seen) || expr_uses_chars(r, fns, seen)
            }
            SExpr::Ternary {
                cond,
                then_e,
                else_e,
            } => {
                expr_uses_chars(cond, fns, seen)
                    || expr_uses_chars(then_e, fns, seen)
                    || expr_uses_chars(else_e, fns, seen)
            }
            SExpr::Block { stmts, tail } => {
                stmts_use_chars(stmts, fns, seen)
                    || tail
                        .as_deref()
                        .is_some_and(|t| expr_uses_chars(t, fns, seen))
            }
            SExpr::Subslice {
                base, start, end, ..
            } => {
                expr_uses_chars(base, fns, seen)
                    || start
                        .as_deref()
                        .is_some_and(|s| expr_uses_chars(s, fns, seen))
                    || end
                        .as_deref()
                        .is_some_and(|s| expr_uses_chars(s, fns, seen))
            }
            SExpr::Range { start, end, .. } => {
                start
                    .as_deref()
                    .is_some_and(|s| expr_uses_chars(s, fns, seen))
                    || end
                        .as_deref()
                        .is_some_and(|s| expr_uses_chars(s, fns, seen))
            }
            SExpr::ArrayLit(xs) | SExpr::TupleLit(xs) => {
                xs.iter().any(|x| expr_uses_chars(x, fns, seen))
            }
            SExpr::StructLit(fs) => fs.iter().any(|(_, x)| expr_uses_chars(x, fns, seen)),
            SExpr::Match {
                scrutinee,
                arms,
                default_arm,
            } => {
                expr_uses_chars(scrutinee, fns, seen)
                    || arms.iter().any(|(_, g, a)| {
                        g.as_ref().is_some_and(|ge| expr_uses_chars(ge, fns, seen))
                            || expr_uses_chars(a, fns, seen)
                    })
                    || default_arm
                        .as_deref()
                        .is_some_and(|d| expr_uses_chars(d, fns, seen))
            }
            _ => false,
        }
    }
    fn stmts_use_chars(
        stmts: &[Stmt],
        fns: &BTreeMap<String, SourceFnDef>,
        seen: &mut std::collections::BTreeSet<String>,
    ) -> bool {
        stmts.iter().any(|s| match s {
            Stmt::Let { init, .. }
            | Stmt::LetTuple { init, .. }
            | Stmt::Assign { rhs: init, .. }
            | Stmt::FieldAssign { rhs: init, .. }
            | Stmt::Assert(init)
            | Stmt::LoopInvariant(init)
            | Stmt::LoopDecreases(init)
            | Stmt::Expr(init)
            | Stmt::Return(init)
            | Stmt::TailExpr(init) => expr_uses_chars(init, fns, seen),
            Stmt::IndexAssign { index, rhs, .. } => {
                expr_uses_chars(index, fns, seen) || expr_uses_chars(rhs, fns, seen)
            }
            Stmt::CopyFromSlice {
                start, end, src, ..
            } => {
                start
                    .as_ref()
                    .is_some_and(|x| expr_uses_chars(x, fns, seen))
                    || end.as_ref().is_some_and(|x| expr_uses_chars(x, fns, seen))
                    || expr_uses_chars(src, fns, seen)
            }
            Stmt::If {
                cond,
                then_body,
                else_body,
            } => {
                expr_uses_chars(cond, fns, seen)
                    || stmts_use_chars(then_body, fns, seen)
                    || stmts_use_chars(else_body, fns, seen)
            }
            Stmt::IfLet {
                scrutinee,
                then_body,
                else_body,
                ..
            } => {
                expr_uses_chars(scrutinee, fns, seen)
                    || stmts_use_chars(then_body, fns, seen)
                    || stmts_use_chars(else_body, fns, seen)
            }
            Stmt::LetElse {
                scrutinee,
                else_body,
                ..
            } => expr_uses_chars(scrutinee, fns, seen) || stmts_use_chars(else_body, fns, seen),
            Stmt::While { cond, body } => {
                expr_uses_chars(cond, fns, seen) || stmts_use_chars(body, fns, seen)
            }
            Stmt::Loop { body } => stmts_use_chars(body, fns, seen),
            Stmt::ForRange {
                start,
                end,
                step,
                body,
                ..
            } => {
                expr_uses_chars(start, fns, seen)
                    || expr_uses_chars(end, fns, seen)
                    || step.as_ref().is_some_and(|x| expr_uses_chars(x, fns, seen))
                    || stmts_use_chars(body, fns, seen)
            }
            Stmt::ForEach {
                skip, iter, body, ..
            } => {
                skip.as_ref().is_some_and(|x| expr_uses_chars(x, fns, seen))
                    || expr_uses_chars(iter, fns, seen)
                    || stmts_use_chars(body, fns, seen)
            }
            Stmt::Line(_) | Stmt::Break | Stmt::Continue | Stmt::Noop => false,
        })
    }

    // Demand-driven RFC-3629 UTF-8 precondition on `&str` inputs ONLY when `.chars()` is invoked
    // (when `.chars()` is not used, unconstrained `[u8; <= 16]` is a faster, 100% sound over-approximation).
    if !target_fn.str_param_paths.is_empty() {
        let mut seen = std::collections::BTreeSet::new();
        seen.insert(String::from(fn_name));
        if stmts_use_chars(&target_fn.body, &fns, &mut seen) {
            for str_path in &target_fn.str_param_paths {
                let mut parts = str_path.split('.');
                if let Some(root_name) = parts.next() {
                    let mut cur = init_vars.get(root_name);
                    for seg in parts {
                        cur = match cur {
                            Some(SymVal::Struct(m)) => m.get(seg),
                            _ => None,
                        };
                    }
                    if let Some(SymVal::Slice { elems, len_bv }) = cur {
                        if let Ok(utf8_ok) = exec::eval_utf8_valid_lit(&mut solver, elems, len_bv) {
                            extra_preconds.push(utf8_ok);
                        }
                    }
                }
            }
        }
    }

    fn max_symval_slice_cap(v: &SymVal) -> usize {
        match v {
            SymVal::Slice { elems, .. } => elems.len(),
            SymVal::Struct(fields) => fields.values().map(max_symval_slice_cap).max().unwrap_or(0),
            _ => 0,
        }
    }
    let max_slice_cap = init_vars
        .values()
        .map(max_symval_slice_cap)
        .max()
        .unwrap_or(0);

    let mut env = ExecEnv {
        vars: init_vars,
        has_returned: LIT_FALSE,
        has_broken: LIT_FALSE,
        has_continued: LIT_FALSE,
        ret_val: None,
    };

    let empty_callees = BTreeMap::new();
    let min_slice_unwind = if max_slice_cap > 0 {
        max_slice_cap + 1
    } else {
        0
    };
    let unwind = (unwind_limit as usize)
        .max(min_slice_unwind)
        .clamp(1, MAX_SOURCE_UNROLL);
    let (safety_fail, safety_sites, unwind_fail, envelope_overflow) = {
        let mut exec = SymExec {
            solver: &mut solver,
            lang,
            fns: &fns,
            callee_contracts: &empty_callees,
            root_fn: fn_name,
            active_calls: vec![String::from(fn_name)],
            summary_counter: 0,
            havoc_counter: 0,
            unwind,
            cur_line: target_fn.start_line.max(1),
            safety_fail: LIT_FALSE,
            safety_sites: Vec::new(),
            unwind_fail: LIT_FALSE,
            envelope_overflow: LIT_FALSE,
        };
        exec.exec_stmts(&target_fn.body, &mut env, LIT_TRUE, target_fn.ret_type, 0)?;
        (
            exec.safety_fail,
            exec.safety_sites,
            exec.unwind_fail,
            exec.envelope_overflow,
        )
    };

    for ep in extra_preconds {
        solver.assert_true(ep);
    }

    // Stage 1: Check strictly for a genuine reachable safety bug (`safety_fail`).
    if safety_fail != LIT_FALSE {
        match solver.solve_with_assumptions(
            &[safety_fail],
            DEFAULT_MAX_CONFLICTS,
            timeout_ms.min(10_000),
            None,
        ) {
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
                let (line, bug_class, message) =
                    if let Some(site) = safety_sites.iter().find(|s| eval_lit(s.cond)) {
                        (
                            site.line.max(1) as usize,
                            String::from(site.bug_class),
                            site.reason.clone(),
                        )
                    } else {
                        (
                            target_fn.start_line.max(1) as usize,
                            String::from("SafetyViolation"),
                            String::from("runtime safety / UB property violated"),
                        )
                    };
                return Ok(HuntSafetyOutcome::BugFound {
                    line,
                    bug_class,
                    message,
                    inputs,
                });
            }
            SatOutcome::Unsat => {
                let rup = solver
                    .verify_last_unsat_rup()
                    .map_err(|e| format!("RUP check failed during bug hunt: {e}"))?;
                // Stage 2: Check whether loops / 132-bit envelope were bounded cleanly.
                let incomplete = solver.or(unwind_fail, envelope_overflow);
                if incomplete == LIT_FALSE {
                    return Ok(HuntSafetyOutcome::VerifiedSafe {
                        original_clauses: rup.original_clause_count,
                        derived_clauses: rup.derived_clause_count,
                    });
                }
                match solver.solve_with_assumptions(
                    &[incomplete],
                    DEFAULT_MAX_CONFLICTS,
                    timeout_ms.min(6_000),
                    None,
                ) {
                    SatOutcome::Unsat => {
                        let rup2 = solver
                            .verify_last_unsat_rup()
                            .map_err(|e| format!("RUP unwind check failed: {e}"))?;
                        return Ok(HuntSafetyOutcome::VerifiedSafe {
                            original_clauses: rup2.original_clause_count,
                            derived_clauses: rup2.derived_clause_count,
                        });
                    }
                    _ => {
                        return Ok(HuntSafetyOutcome::UnwindInconclusive {
                            detail: format!(
                                "no safety bug found within unwind={unwind}, but unbounded loop or 132-bit math envelope exceeded"
                            ),
                        });
                    }
                }
            }
            SatOutcome::Unknown(r) => {
                return Ok(HuntSafetyOutcome::UnwindInconclusive {
                    detail: format!("solver inconclusive ({r})"),
                });
            }
        }
    }

    // No safety sites could even fire structurally; verify unwind/envelope cleanliness.
    let incomplete = solver.or(unwind_fail, envelope_overflow);
    if incomplete == LIT_FALSE {
        return Ok(HuntSafetyOutcome::VerifiedSafe {
            original_clauses: 0,
            derived_clauses: 0,
        });
    }
    match solver.solve_with_assumptions(
        &[incomplete],
        DEFAULT_MAX_CONFLICTS,
        timeout_ms.min(4_000),
        None,
    ) {
        SatOutcome::Unsat => {
            let rup = solver
                .verify_last_unsat_rup()
                .map_err(|e| format!("RUP check failed: {e}"))?;
            Ok(HuntSafetyOutcome::VerifiedSafe {
                original_clauses: rup.original_clause_count,
                derived_clauses: rup.derived_clause_count,
            })
        }
        _ => Ok(HuntSafetyOutcome::UnwindInconclusive {
            detail: format!("no safety bug found within unwind={unwind}, loop bound exceeded"),
        }),
    }
}
