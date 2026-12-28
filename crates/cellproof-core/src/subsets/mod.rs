// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Verifiable Subset Gates (`< 1 ms`, `no_std`) for Rust, C, C++, Zig, Monty-Python,
//! and soundness-restricted pure TypeScript (`bigint`/`boolean`/`SafeInt53`).

use alloc::format;
use alloc::string::String;
use alloc::vec::Vec;

pub mod c_cpp;
pub mod python_monty;
pub mod rust_safe;
pub mod ts_pure;
pub mod zig;

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct OutOfSubsetFinding {
    pub rule_id: String,
    pub file: String,
    pub line_start: usize,
    pub line_end: usize,
    pub message: String,
    pub hint: String,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SubsetReport {
    pub language: String,
    pub in_subset: bool,
    pub findings: Vec<OutOfSubsetFinding>,
}

pub(crate) fn line_of(text: &str, pos: usize) -> usize {
    text.as_bytes()[..pos.min(text.len())]
        .iter()
        .filter(|&&b| b == b'\n')
        .count()
        + 1
}

pub(crate) fn is_word_byte(b: u8) -> bool {
    b.is_ascii_alphanumeric() || b == b'_'
}

pub(crate) fn skip_ws(bytes: &[u8], mut i: usize) -> usize {
    while i < bytes.len() && bytes[i].is_ascii_whitespace() {
        i += 1;
    }
    i
}

pub(crate) fn find_word_offsets(text: &str, word: &str) -> Vec<usize> {
    let mut hits = Vec::new();
    let bytes = text.as_bytes();
    let wlen = word.len();
    let mut pos = 0usize;
    while let Some(rel) = text[pos..].find(word) {
        let start = pos + rel;
        let end = start + wlen;
        let left_ok = start == 0 || !is_word_byte(bytes[start - 1]);
        let right_ok = end == bytes.len() || !is_word_byte(bytes[end]);
        if left_ok && right_ok {
            hits.push(start);
        }
        pos = start + 1;
    }
    hits
}

pub(crate) fn sort_findings(findings: &mut [OutOfSubsetFinding]) {
    findings.sort_by(|a, b| {
        a.line_start
            .cmp(&b.line_start)
            .then(a.rule_id.cmp(&b.rule_id))
    });
}

/// Run the verifiable subset gate for `language` on `text`.
pub fn check_language_subset(
    text: &str,
    language: &str,
    file_label: &str,
) -> Result<SubsetReport, String> {
    let lang = language.to_ascii_lowercase();
    match lang.as_str() {
        "c" => Ok(c_cpp::check_c_subset(text, file_label)),
        "cpp" | "c++" => Ok(c_cpp::check_cpp_subset(text, file_label)),
        "zig" => Ok(zig::check_zig_subset(text, file_label)),
        "python" | "py" => Ok(python_monty::check_python_monty_subset(text, file_label)),
        "rust" | "rs" => Ok(rust_safe::check_rust_safe_subset(text, file_label)),
        "typescript" | "ts" => Ok(ts_pure::check_ts_pure_subset(text, file_label)),
        "lean4" | "lean" => Ok(SubsetReport {
            language: String::from("lean4"),
            in_subset: true,
            findings: Vec::new(),
        }),
        _ => Err(format!("unsupported language for subset gate: {language}")),
    }
}

fn find_matching_delim(bytes: &[u8], open_idx: usize, open: u8, close: u8) -> Option<usize> {
    if open_idx >= bytes.len() || bytes[open_idx] != open {
        return None;
    }
    let mut depth = 0usize;
    for (idx, &b) in bytes.iter().enumerate().skip(open_idx) {
        if b == open {
            depth += 1;
        } else if b == close {
            depth -= 1;
            if depth == 0 {
                return Some(idx);
            }
        }
    }
    None
}

fn split_top_level_commas(s: &str) -> Vec<&str> {
    let mut parts = Vec::new();
    let bytes = s.as_bytes();
    let mut start = 0usize;
    let mut paren = 0usize;
    let mut bracket = 0usize;
    let mut brace = 0usize;
    let mut angle = 0usize;

    for (i, &b) in bytes.iter().enumerate() {
        match b {
            b'(' => paren += 1,
            b')' => paren = paren.saturating_sub(1),
            b'[' => bracket += 1,
            b']' => bracket = bracket.saturating_sub(1),
            b'{' => brace += 1,
            b'}' => brace = brace.saturating_sub(1),
            b'<' => angle += 1,
            b'>' => angle = angle.saturating_sub(1),
            b',' if paren == 0 && bracket == 0 && brace == 0 && angle == 0 => {
                parts.push(&s[start..i]);
                start = i + 1;
            }
            _ => {}
        }
    }
    if start <= s.len() {
        parts.push(&s[start..]);
    }
    parts
}

fn is_valid_ident(s: &str) -> bool {
    let mut chars = s.chars();
    let Some(first) = chars.next() else {
        return false;
    };
    (first.is_ascii_alphabetic() || first == '_')
        && chars.all(|c| c.is_ascii_alphanumeric() || c == '_')
}

fn last_ident_word(s: &str) -> Option<&str> {
    let bytes = s.as_bytes();
    let mut end = bytes.len();
    while end > 0 && !is_word_byte(bytes[end - 1]) {
        end -= 1;
    }
    if end == 0 {
        return None;
    }
    let mut start = end;
    while start > 0 && is_word_byte(bytes[start - 1]) {
        start -= 1;
    }
    let cand = &s[start..end];
    if is_valid_ident(cand) {
        Some(cand)
    } else {
        None
    }
}

fn find_kw_fn_param_span<'a>(code: &'a str, kw: &str, fn_name: &str) -> Option<&'a str> {
    let bytes = code.as_bytes();
    for kw_pos in find_word_offsets(code, kw) {
        let mut i = skip_ws(bytes, kw_pos + kw.len());
        if !code[i..].starts_with(fn_name) {
            continue;
        }
        let name_end = i + fn_name.len();
        if name_end < bytes.len() && is_word_byte(bytes[name_end]) {
            continue;
        }
        i = skip_ws(bytes, name_end);
        // Optional Rust/TS generics `<...>`
        if i < bytes.len() && bytes[i] == b'<' {
            if let Some(close) = find_matching_delim(bytes, i, b'<', b'>') {
                i = skip_ws(bytes, close + 1);
            } else {
                continue;
            }
        }
        if i < bytes.len() && bytes[i] == b'(' {
            if let Some(close) = find_matching_delim(bytes, i, b'(', b')') {
                return Some(&code[i + 1..close]);
            }
        }
    }
    None
}

fn find_c_cpp_param_span<'a>(code: &'a str, fn_name: &str) -> Option<&'a str> {
    let bytes = code.as_bytes();
    let mut fallback_proto: Option<&'a str> = None;

    for pos in find_word_offsets(code, fn_name) {
        // Must have a return type / qualifier before `fn_name`, not a call or control keyword.
        let mut back = pos;
        while back > 0
            && (bytes[back - 1].is_ascii_whitespace()
                || bytes[back - 1] == b'*'
                || bytes[back - 1] == b'&')
        {
            back -= 1;
        }
        if back == 0 || !is_word_byte(bytes[back - 1]) {
            continue;
        }
        let mut word_start = back;
        while word_start > 0 && is_word_byte(bytes[word_start - 1]) {
            word_start -= 1;
        }
        let prev_word = &code[word_start..back];
        if matches!(
            prev_word,
            "return"
                | "if"
                | "while"
                | "for"
                | "switch"
                | "case"
                | "else"
                | "do"
                | "goto"
                | "sizeof"
        ) {
            continue;
        }

        let open = skip_ws(bytes, pos + fn_name.len());
        if open >= bytes.len() || bytes[open] != b'(' {
            continue;
        }
        let Some(close) = find_matching_delim(bytes, open, b'(', b')') else {
            continue;
        };

        // Scan past optional qualifiers (`const`, `noexcept`, trailing return) to see `{` or `;`.
        let mut after = skip_ws(bytes, close + 1);
        while after < bytes.len() {
            let b = bytes[after];
            if b == b'{' {
                return Some(&code[open + 1..close]);
            }
            if b == b';' {
                if fallback_proto.is_none() {
                    fallback_proto = Some(&code[open + 1..close]);
                }
                break;
            }
            if is_word_byte(b) || matches!(b, b':' | b'&' | b'*' | b'-' | b'>' | b'_' | b' ') {
                after += 1;
                continue;
            }
            if b == b'(' {
                if let Some(c) = find_matching_delim(bytes, after, b'(', b')') {
                    after = skip_ws(bytes, c + 1);
                    continue;
                }
            }
            break;
        }
    }
    fallback_proto
}

/// Extract ordered parameter names for `fn_name` from source code (comment/string-stripped).
///
/// Used to preserve ABI argument register order instead of falling back to alphabetical
/// `BTreeMap` key ordering from `.spec.toml`.
pub fn extract_function_param_order(text: &str, language: &str, fn_name: &str) -> Vec<String> {
    if fn_name.trim().is_empty() {
        return Vec::new();
    }
    let lang = language.to_ascii_lowercase();
    let code = match lang.as_str() {
        "rust" | "rs" => crate::lexer::strip_rust_noncode(text),
        "c" | "cpp" | "c++" | "zig" => crate::lexer::strip_c_zig_noncode(text, false),
        "python" | "py" => crate::lexer::strip_python_noncode(text),
        "typescript" | "ts" => crate::lexer::strip_ts_noncode(text, false),
        _ => return Vec::new(),
    };

    match lang.as_str() {
        "rust" | "rs" | "zig" => {
            let Some(span) = find_kw_fn_param_span(&code, "fn", fn_name) else {
                return Vec::new();
            };
            let mut out = Vec::new();
            for raw in split_top_level_commas(span) {
                let seg = raw.trim();
                if seg.is_empty() {
                    continue;
                }
                let lhs = seg.split(':').next().unwrap_or(seg).trim();
                if lhs == "self" || lhs.ends_with(" self") || lhs.ends_with("&self") {
                    continue;
                }
                if let Some(name) = last_ident_word(lhs) {
                    if name != "self" && name != "_" {
                        out.push(String::from(name));
                    }
                }
            }
            out
        }
        "python" | "py" => {
            let Some(span) = find_kw_fn_param_span(&code, "def", fn_name) else {
                return Vec::new();
            };
            let mut out = Vec::new();
            for raw in split_top_level_commas(span) {
                let seg = raw.trim();
                if seg.is_empty() || seg == "/" || seg == "*" {
                    continue;
                }
                let no_default = seg.split('=').next().unwrap_or(seg).trim();
                let no_annot = no_default.split(':').next().unwrap_or(no_default).trim();
                let name = no_annot.trim_start_matches('*').trim();
                if is_valid_ident(name) && name != "self" && name != "cls" {
                    out.push(String::from(name));
                }
            }
            out
        }
        "typescript" | "ts" => {
            let Some(span) = find_kw_fn_param_span(&code, "function", fn_name) else {
                return Vec::new();
            };
            let mut out = Vec::new();
            for raw in split_top_level_commas(span) {
                let seg = raw.trim();
                if seg.is_empty() {
                    continue;
                }
                let no_default = seg.split('=').next().unwrap_or(seg).trim();
                let no_annot = no_default.split(':').next().unwrap_or(no_default).trim();
                let name = no_annot
                    .trim_start_matches("...")
                    .trim_end_matches('?')
                    .trim();
                if is_valid_ident(name) && name != "this" {
                    out.push(String::from(name));
                }
            }
            out
        }
        "c" | "cpp" | "c++" => {
            let Some(span) = find_c_cpp_param_span(&code, fn_name) else {
                return Vec::new();
            };
            let trimmed = span.trim();
            if trimmed.is_empty() || trimmed == "void" {
                return Vec::new();
            }
            let mut out = Vec::new();
            for raw in split_top_level_commas(trimmed) {
                let seg = raw.trim();
                if seg.is_empty() || seg == "void" || seg == "..." {
                    continue;
                }
                let no_default = seg.split('=').next().unwrap_or(seg).trim();
                let no_array = no_default.split('[').next().unwrap_or(no_default).trim();
                if let Some(name) = last_ident_word(no_array) {
                    if !matches!(
                        name,
                        "void"
                            | "int"
                            | "char"
                            | "long"
                            | "short"
                            | "unsigned"
                            | "signed"
                            | "const"
                            | "volatile"
                            | "float"
                            | "double"
                            | "bool"
                    ) {
                        out.push(String::from(name));
                    }
                }
            }
            out
        }
        _ => Vec::new(),
    }
}

fn strip_toml_line_comment(line: &str) -> &str {
    let bytes = line.as_bytes();
    let mut in_double = false;
    let mut in_single = false;
    let mut i = 0usize;
    while i < bytes.len() {
        let b = bytes[i];
        if in_double {
            if b == b'\\' {
                i += 2;
                continue;
            }
            if b == b'"' {
                in_double = false;
            }
        } else if in_single {
            if b == b'\'' {
                in_single = false;
            }
        } else if b == b'"' {
            in_double = true;
        } else if b == b'\'' {
            in_single = true;
        } else if b == b'#' {
            return &line[..i];
        }
        i += 1;
    }
    line
}

/// Preserve raw key declaration order inside a `.spec.toml`'s `[params]` table
/// (or inline `params = { ... }`) without losing order to `BTreeMap` sorting.
pub fn extract_toml_params_key_order(toml_text: &str) -> Vec<String> {
    let mut out = Vec::new();
    let mut in_params = false;

    for raw_line in toml_text.lines() {
        let line = strip_toml_line_comment(raw_line).trim();
        if line.is_empty() {
            continue;
        }
        if line.starts_with('[') && line.ends_with(']') {
            let section = line[1..line.len() - 1].trim();
            in_params = section == "params";
            continue;
        }
        if !in_params {
            // Support inline `params = { x = "u64", a = "u64" }`
            if let Some((lhs, rhs)) = line.split_once('=') {
                if lhs.trim() == "params" {
                    let rhs_trim = rhs.trim();
                    if let Some(inner) =
                        rhs_trim.strip_prefix('{').and_then(|s| s.strip_suffix('}'))
                    {
                        for pair in split_top_level_commas(inner) {
                            if let Some((k, _)) = pair.split_once('=') {
                                let key = k.trim().trim_matches('"').trim_matches('\'');
                                if !key.is_empty() && !out.iter().any(|x| x == key) {
                                    out.push(String::from(key));
                                }
                            }
                        }
                    }
                }
            }
            continue;
        }
        if let Some((k, _)) = line.split_once('=') {
            let key = k.trim().trim_matches('"').trim_matches('\'');
            if !key.is_empty() && !out.iter().any(|x| x == key) {
                out.push(String::from(key));
            }
        }
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;
    use alloc::vec;

    #[test]
    fn extract_param_order_across_languages() {
        let rust_src = r#"
            // fn sub(wrong: u64) {}
            pub extern "C" fn sub(x: u64, a: u64) -> u64 {
                x - a
            }
        "#;
        assert_eq!(
            extract_function_param_order(rust_src, "rust", "sub"),
            vec!["x", "a"]
        );

        let c_src = r#"
            #include <stdint.h>
            uint64_t sub(uint64_t x, uint64_t a) {
                return x - a;
            }
        "#;
        assert_eq!(
            extract_function_param_order(c_src, "c", "sub"),
            vec!["x", "a"]
        );

        let zig_src = r#"
            export fn sub(x: u64, a: u64) callconv(.C) u64 {
                return x - a;
            }
        "#;
        assert_eq!(
            extract_function_param_order(zig_src, "zig", "sub"),
            vec!["x", "a"]
        );

        let py_src = r#"
            def sub(x: int, a: int = 0) -> int:
                return x - a
        "#;
        assert_eq!(
            extract_function_param_order(py_src, "python", "sub"),
            vec!["x", "a"]
        );
    }

    #[test]
    fn extract_toml_params_preserves_declaration_order() {
        let toml = r#"
function = "sub"
requires = "x >= a"
ensures = "result == x - a"

[params]
x = "u64" # first ABI arg
a = "u64" # second ABI arg
m = "u64"

[other]
z = "ignored"
"#;
        assert_eq!(extract_toml_params_key_order(toml), vec!["x", "a", "m"]);

        let inline = r#"params = { z = "u64", b = "u64", a = "u64" }"#;
        assert_eq!(extract_toml_params_key_order(inline), vec!["z", "b", "a"]);
    }
}
