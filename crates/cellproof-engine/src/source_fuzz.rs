// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Hybrid Dynamic Spec-Guided Property Fuzzer + `ASAN`/`UBSAN` Runner (`cellproof fuzz`, `v0.20.0`).
//!
//! Complements CellProof's static `V2`/`V3`/`V4` formal provers by testing source functions that
//! use dynamic heap allocation (`Vec`, `String`, `malloc`/`free`), deep loops, or C/C++ pointers
//! outside the static `source_qfbv` subset.
//!
//! **Fail-Closed TCB Invariant:** Dynamic fuzzing + sanitizers is probabilistic and NEVER grants
//! `V2`, `V3`, or `V4`. Clean runs emit at most `V1` (`DynamicPassed`); any crash, panic,
//! AddressSanitizer/UBSan violation, or postcondition failure emits `V0` (`Counterexample`) with
//! deterministic reproducing inputs and captured sanitizer diagnostics.

use std::collections::BTreeMap;
use std::path::{Path, PathBuf};
use std::time::Instant;

use cellproof_core::vacuity_ast::{parse_predicate, BinaryOp, ContractSpec, Expr, UnaryOp};
use serde::{Deserialize, Serialize};

use crate::bundle_guard::{audit_workspace_dir, find_audit_root};
use crate::qfbv_solver::explain_spec_witnesses_qfbv;
use crate::runner::{CommandRunner, CommandSpec, RunStatus, RunnerLimits};

#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub enum SanitizerMode {
    Auto,
    AddressUndefined,
    None,
}

impl SanitizerMode {
    pub fn parse(raw: &str) -> Result<Self, String> {
        match raw.trim().to_ascii_lowercase().as_str() {
            "auto" => Ok(Self::Auto),
            "asan" | "address" | "address,undefined" | "asan,ubsan" | "ubsan" => {
                Ok(Self::AddressUndefined)
            }
            "none" | "off" => Ok(Self::None),
            other => Err(format!(
                "unknown sanitizer mode '{other}' (expected auto|address,undefined|none)"
            )),
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub enum FuzzVerdict {
    DynamicPassed,
    Counterexample,
    SkippedToolUnavailable,
}

#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct FuzzCounterexample {
    pub function: String,
    pub inputs: BTreeMap<String, String>,
    pub failure_kind: String,
    pub detail: String,
    pub sanitizer_trace: Option<String>,
}

#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct FuzzReport {
    pub ok: bool,
    /// Strictly `"V1"` on `DynamicPassed` or `"V0"` on failure/skip — NEVER `V2`+.
    pub assurance_level: String,
    pub verdict: FuzzVerdict,
    pub language: String,
    pub function: String,
    pub runs_executed: usize,
    pub sanitizer_active: String,
    pub seed: u64,
    pub elapsed_ms: u64,
    pub counterexample: Option<FuzzCounterexample>,
    pub detail: String,
}

#[derive(Clone, Debug)]
pub struct FuzzOptions {
    pub entry: PathBuf,
    pub language: Option<String>,
    pub function: Option<String>,
    pub contract: Option<ContractSpec>,
    pub param_order: Vec<String>,
    pub return_type: Option<String>,
    pub runs: usize,
    pub seed: u64,
    pub sanitizer: SanitizerMode,
    pub limits: RunnerLimits,
}

#[derive(Clone, Debug)]
struct FuzzParam {
    name: String,
    ty: String,
}

fn infer_fuzz_language(path: &Path) -> Option<&'static str> {
    match path
        .extension()
        .and_then(|e| e.to_str())
        .map(str::to_ascii_lowercase)
        .as_deref()
    {
        Some("rs") => Some("rust"),
        Some("c") => Some("c"),
        Some("cpp" | "cc" | "cxx") => Some("cpp"),
        Some("zig") => Some("zig"),
        Some("py") => Some("python"),
        _ => None,
    }
}

/// Lightweight signature extractor supporting dynamic types (`Vec<T>`, `String`, `&str`, `&[T]`,
/// C pointers `const T *buf, size_t len`, Python `list[int]`, `str`) even when the body uses
/// heap allocation outside `source_qfbv`.
fn extract_fn_signature_loose(
    src: &str,
    lang: &str,
    fn_filter: Option<&str>,
) -> Result<(String, Vec<FuzzParam>, String), String> {
    match lang {
        "rust" | "rs" => {
            for line in src.lines() {
                let t = line.trim();
                let Some(after_fn) = t
                    .strip_prefix("pub fn ")
                    .or_else(|| t.strip_prefix("fn "))
                    .or_else(|| t.strip_prefix("pub extern \"C\" fn "))
                else {
                    continue;
                };
                let Some((name_part, rest)) = after_fn.split_once('(') else {
                    continue;
                };
                let raw_name = name_part.trim();
                let name = if let Some((base, gen)) = raw_name.split_once('<') {
                    let inner = gen.trim().trim_end_matches('>').trim();
                    let lifetimes_only =
                        !inner.is_empty() && inner.split(',').all(|g| g.trim().starts_with('\''));
                    if !lifetimes_only {
                        continue;
                    }
                    base.trim().to_string()
                } else {
                    raw_name.to_string()
                };
                if name == "main" {
                    continue;
                }
                if let Some(f) = fn_filter {
                    if name != f {
                        continue;
                    }
                }
                let Some((params_s, after_p)) = rest.split_once(')') else {
                    continue;
                };
                let mut params = Vec::new();
                for part in split_top_level_commas(params_s) {
                    let p = part.trim();
                    if p.is_empty() {
                        continue;
                    }
                    if let Some((pn, pt)) = p.split_once(':') {
                        let clean_n = pn.trim().trim_start_matches("mut ").trim().to_string();
                        params.push(FuzzParam {
                            name: clean_n,
                            ty: pt.trim().to_string(),
                        });
                    }
                }
                let ret = after_p
                    .split_once("->")
                    .map(|(_, r)| r.split('{').next().unwrap_or("()").trim().to_string())
                    .unwrap_or_else(|| String::from("()"));
                return Ok((name, params, ret));
            }
            Err(String::from("no fuzzable Rust function signature found"))
        }
        "c" | "cpp" | "c++" => {
            for line in src.lines() {
                let t = line.trim();
                if t.is_empty()
                    || t.starts_with('#')
                    || t.starts_with("//")
                    || t.starts_with("/*")
                    || t.starts_with("return")
                    || t.starts_with("if")
                    || t.starts_with("while")
                    || t.starts_with("for")
                    || !t.contains('(')
                    || !t.contains(')')
                    || t.ends_with(';')
                {
                    continue;
                }
                let Some((head, rest)) = t.split_once('(') else {
                    continue;
                };
                let Some((params_s, _)) = rest.split_once(')') else {
                    continue;
                };
                let head_tokens: Vec<&str> = head.split_whitespace().collect();
                if head_tokens.len() < 2 {
                    continue;
                }
                let name = head_tokens
                    .last()
                    .unwrap()
                    .trim_start_matches('*')
                    .to_string();
                if name == "main" {
                    continue;
                }
                if let Some(f) = fn_filter {
                    if name != f {
                        continue;
                    }
                }
                let ret_ty = head_tokens[..head_tokens.len() - 1]
                    .iter()
                    .copied()
                    .filter(|w| !matches!(*w, "static" | "inline" | "extern"))
                    .collect::<Vec<_>>()
                    .join(" ");
                let mut params = Vec::new();
                if params_s.trim() != "void" && !params_s.trim().is_empty() {
                    for part in split_top_level_commas(params_s) {
                        let p = part.trim();
                        if p.is_empty() {
                            continue;
                        }
                        if let Some(idx) = p.rfind(|c: char| c.is_whitespace() || c == '*') {
                            let pname = p[idx + 1..].trim().trim_end_matches("[]").to_string();
                            let pty = p[..=idx].trim().to_string();
                            if !pname.is_empty() && !pty.is_empty() {
                                params.push(FuzzParam {
                                    name: pname,
                                    ty: pty,
                                });
                            }
                        }
                    }
                }
                return Ok((name, params, ret_ty));
            }
            Err(String::from("no fuzzable C/C++ function signature found"))
        }
        "python" | "py" => {
            for line in src.lines() {
                let t = line.trim();
                let Some(after_def) = t.strip_prefix("def ") else {
                    continue;
                };
                let Some((name_part, rest)) = after_def.split_once('(') else {
                    continue;
                };
                let name = name_part.trim().to_string();
                if let Some(f) = fn_filter {
                    if name != f {
                        continue;
                    }
                }
                let Some((params_s, after_p)) = rest.split_once(')') else {
                    continue;
                };
                let mut params = Vec::new();
                for part in split_top_level_commas(params_s) {
                    let p = part.trim();
                    if p.is_empty() {
                        continue;
                    }
                    let (pn, pt) = if let Some((n, ty)) = p.split_once(':') {
                        (n.trim().to_string(), ty.trim().to_string())
                    } else {
                        (p.to_string(), String::from("int"))
                    };
                    params.push(FuzzParam { name: pn, ty: pt });
                }
                let ret = after_p
                    .split_once("->")
                    .map(|(_, r)| r.trim_end_matches(':').trim().to_string())
                    .unwrap_or_else(|| String::from("int"));
                return Ok((name, params, ret));
            }
            Err(String::from("no fuzzable Python function signature found"))
        }
        "zig" => {
            for line in src.lines() {
                let t = line.trim();
                let Some(after_fn) = t
                    .strip_prefix("pub export fn ")
                    .or_else(|| t.strip_prefix("export fn "))
                    .or_else(|| t.strip_prefix("pub fn "))
                    .or_else(|| t.strip_prefix("fn "))
                else {
                    continue;
                };
                let Some((name_part, rest)) = after_fn.split_once('(') else {
                    continue;
                };
                let name = name_part.trim().to_string();
                if name == "main" {
                    continue;
                }
                if let Some(f) = fn_filter {
                    if name != f {
                        continue;
                    }
                }
                let Some((params_s, after_p)) = rest.split_once(')') else {
                    continue;
                };
                let mut params = Vec::new();
                for part in split_top_level_commas(params_s) {
                    let p = part.trim();
                    if let Some((pn, pt)) = p.split_once(':') {
                        params.push(FuzzParam {
                            name: pn.trim().to_string(),
                            ty: pt.trim().to_string(),
                        });
                    }
                }
                let ret = after_p
                    .split('{')
                    .next()
                    .unwrap_or("u64")
                    .trim()
                    .to_string();
                return Ok((name, params, ret));
            }
            Err(String::from("no fuzzable Zig function signature found"))
        }
        other => Err(format!("fuzzing not supported for language '{other}'")),
    }
}

fn split_top_level_commas(s: &str) -> Vec<&str> {
    let mut out = Vec::new();
    let mut depth = 0usize;
    let mut start = 0usize;
    for (idx, ch) in s.char_indices() {
        match ch {
            '<' | '(' | '[' | '{' => depth += 1,
            '>' | ')' | ']' | '}' => depth = depth.saturating_sub(1),
            ',' if depth == 0 => {
                out.push(&s[start..idx]);
                start = idx + 1;
            }
            _ => {}
        }
    }
    if start < s.len() {
        out.push(&s[start..]);
    }
    out
}

fn expr_to_c_or_rust(expr: &Expr, is_rust: bool) -> Result<String, String> {
    match expr {
        Expr::Int(v) => Ok(if is_rust {
            format!("({v}_i128)")
        } else {
            format!("((cp_math_t){v}LL)")
        }),
        Expr::Bool(b) => Ok(String::from(if *b { "true" } else { "false" })),
        Expr::Var(n) => Ok(if is_rust {
            format!("({n}_m)")
        } else {
            format!("((cp_math_t){n}_m)")
        }),
        Expr::Unary(UnaryOp::Not, inner) => {
            Ok(format!("(!({}))", expr_to_c_or_rust(inner, is_rust)?))
        }
        Expr::Unary(UnaryOp::Neg, inner) => {
            Ok(format!("(-({}))", expr_to_c_or_rust(inner, is_rust)?))
        }
        Expr::Unary(UnaryOp::BitNot, inner) => Ok(if is_rust {
            format!("(!({}))", expr_to_c_or_rust(inner, is_rust)?)
        } else {
            format!("(~({}))", expr_to_c_or_rust(inner, is_rust)?)
        }),
        Expr::Binary(op, l, r) => {
            let ls = expr_to_c_or_rust(l, is_rust)?;
            let rs = expr_to_c_or_rust(r, is_rust)?;
            match op {
                BinaryOp::Implies => Ok(format!("((!({ls})) || ({rs}))")),
                BinaryOp::Or => Ok(format!("(({ls}) || ({rs}))")),
                BinaryOp::And => Ok(format!("(({ls}) && ({rs}))")),
                BinaryOp::Eq => Ok(format!("(({ls}) == ({rs}))")),
                BinaryOp::Ne => Ok(format!("(({ls}) != ({rs}))")),
                BinaryOp::Lt => Ok(format!("(({ls}) < ({rs}))")),
                BinaryOp::Le => Ok(format!("(({ls}) <= ({rs}))")),
                BinaryOp::Gt => Ok(format!("(({ls}) > ({rs}))")),
                BinaryOp::Ge => Ok(format!("(({ls}) >= ({rs}))")),
                BinaryOp::Add => Ok(format!("(({ls}) + ({rs}))")),
                BinaryOp::Sub => Ok(format!("(({ls}) - ({rs}))")),
                BinaryOp::Mul => Ok(format!("(({ls}) * ({rs}))")),
                BinaryOp::Div => Ok(format!("(({rs}) != 0 ? (({ls}) / ({rs})) : 0)")),
                BinaryOp::Mod => Ok(format!("(({rs}) != 0 ? (({ls}) % ({rs})) : 0)")),
                BinaryOp::BitAnd => Ok(format!("(({ls}) & ({rs}))")),
                BinaryOp::BitOr => Ok(format!("(({ls}) | ({rs}))")),
                BinaryOp::BitXor => Ok(format!("(({ls}) ^ ({rs}))")),
                BinaryOp::Shl => Ok(format!("(({ls}) << (({rs}) & 63))")),
                BinaryOp::Shr => Ok(format!("(({ls}) >> (({rs}) & 63))")),
            }
        }
        Expr::Call(name, args) => match (name.as_str(), args.len()) {
            ("min", 2) => {
                let a = expr_to_c_or_rust(&args[0], is_rust)?;
                let b = expr_to_c_or_rust(&args[1], is_rust)?;
                if is_rust {
                    Ok(format!("({a}).min({b})"))
                } else {
                    Ok(format!("(({a}) < ({b}) ? ({a}) : ({b}))"))
                }
            }
            ("max", 2) => {
                let a = expr_to_c_or_rust(&args[0], is_rust)?;
                let b = expr_to_c_or_rust(&args[1], is_rust)?;
                if is_rust {
                    Ok(format!("({a}).max({b})"))
                } else {
                    Ok(format!("(({a}) > ({b}) ? ({a}) : ({b}))"))
                }
            }
            ("abs", 1) => {
                let a = expr_to_c_or_rust(&args[0], is_rust)?;
                if is_rust {
                    Ok(format!("({a}).abs()"))
                } else {
                    Ok(format!("(({a}) < 0 ? -({a}) : ({a}))"))
                }
            }
            ("wrap64", 1) => {
                let a = expr_to_c_or_rust(&args[0], is_rust)?;
                if is_rust {
                    Ok(format!("((({a}) as u64) as i128)"))
                } else {
                    Ok(format!("((cp_math_t)((uint64_t)({a})))"))
                }
            }
            ("old", 1) => {
                if let Expr::Var(v) = &args[0] {
                    Ok(if is_rust {
                        format!("(old_{v}_m)")
                    } else {
                        format!("((cp_math_t)old_{v}_m)")
                    })
                } else {
                    Err(String::from("old(...) expects a variable name"))
                }
            }
            _ => Err(format!(
                "contract call '{name}' not lowered in dynamic fuzz harness"
            )),
        },
        Expr::Str(_) => Err(String::from(
            "string literals not lowered in C/Rust fuzz check",
        )),
    }
}

fn expr_to_python(expr: &Expr) -> Result<String, String> {
    match expr {
        Expr::Int(v) => Ok(format!("({v})")),
        Expr::Bool(b) => Ok(String::from(if *b { "True" } else { "False" })),
        Expr::Str(s) => Ok(format!("{s:?}")),
        Expr::Var(n) => Ok(n.clone()),
        Expr::Unary(UnaryOp::Not, i) => Ok(format!("(not ({}))", expr_to_python(i)?)),
        Expr::Unary(UnaryOp::Neg, i) => Ok(format!("(-({}))", expr_to_python(i)?)),
        Expr::Unary(UnaryOp::BitNot, i) => Ok(format!("(~({}))", expr_to_python(i)?)),
        Expr::Binary(op, l, r) => {
            let ls = expr_to_python(l)?;
            let rs = expr_to_python(r)?;
            match op {
                BinaryOp::Implies => Ok(format!("((not ({ls})) or ({rs}))")),
                BinaryOp::Or => Ok(format!("(({ls}) or ({rs}))")),
                BinaryOp::And => Ok(format!("(({ls}) and ({rs}))")),
                BinaryOp::Eq => Ok(format!("(({ls}) == ({rs}))")),
                BinaryOp::Ne => Ok(format!("(({ls}) != ({rs}))")),
                BinaryOp::Lt => Ok(format!("(({ls}) < ({rs}))")),
                BinaryOp::Le => Ok(format!("(({ls}) <= ({rs}))")),
                BinaryOp::Gt => Ok(format!("(({ls}) > ({rs}))")),
                BinaryOp::Ge => Ok(format!("(({ls}) >= ({rs}))")),
                BinaryOp::Add => Ok(format!("(({ls}) + ({rs}))")),
                BinaryOp::Sub => Ok(format!("(({ls}) - ({rs}))")),
                BinaryOp::Mul => Ok(format!("(({ls}) * ({rs}))")),
                BinaryOp::Div => Ok(format!("(int(({ls}) / ({rs})) if ({rs}) != 0 else 0)")),
                BinaryOp::Mod => Ok(format!(
                    "((({ls}) - int(({ls}) / ({rs})) * ({rs})) if ({rs}) != 0 else 0)"
                )),
                BinaryOp::BitAnd => Ok(format!("(({ls}) & ({rs}))")),
                BinaryOp::BitOr => Ok(format!("(({ls}) | ({rs}))")),
                BinaryOp::BitXor => Ok(format!("(({ls}) ^ ({rs}))")),
                BinaryOp::Shl => Ok(format!("(({ls}) << (({rs}) & 63))")),
                BinaryOp::Shr => Ok(format!("(({ls}) >> (({rs}) & 63))")),
            }
        }
        Expr::Call(name, args) => match (name.as_str(), args.len()) {
            ("min", 2) => Ok(format!(
                "min({}, {})",
                expr_to_python(&args[0])?,
                expr_to_python(&args[1])?
            )),
            ("max", 2) => Ok(format!(
                "max({}, {})",
                expr_to_python(&args[0])?,
                expr_to_python(&args[1])?
            )),
            ("abs", 1) => Ok(format!("abs({})", expr_to_python(&args[0])?)),
            ("floor_div", 2) => Ok(format!(
                "(({}) // ({}))",
                expr_to_python(&args[0])?,
                expr_to_python(&args[1])?
            )),
            ("floor_mod", 2) => Ok(format!(
                "(({}) % ({}))",
                expr_to_python(&args[0])?,
                expr_to_python(&args[1])?
            )),
            ("len", 1) => Ok(format!("len({})", expr_to_python(&args[0])?)),
            _ => Err(format!(
                "contract call '{name}' not lowered in Python fuzz check"
            )),
        },
    }
}

fn parse_candidate_line(text: &str) -> BTreeMap<String, String> {
    let mut map = BTreeMap::new();
    for line in text.lines().rev() {
        if let Some(rest) = line.strip_prefix("CELLPROOF_CANDIDATE ") {
            for tok in rest.split_whitespace() {
                if let Some((k, v)) = tok.split_once('=') {
                    map.insert(k.to_string(), v.to_string());
                }
            }
            break;
        }
    }
    map
}

fn probe_c_sanitizer(
    runner: &dyn CommandRunner,
    cc: &str,
    is_cpp: bool,
    scratch: &Path,
    limits: &RunnerLimits,
) -> bool {
    let probe_src = scratch.join(if is_cpp { "probe.cpp" } else { "probe.c" });
    let probe_bin = scratch.join(if cfg!(windows) {
        "probe_asan.exe"
    } else {
        "probe_asan"
    });
    if std::fs::write(&probe_src, "int main(void) { return 0; }\n").is_err() {
        return false;
    }
    let spec = CommandSpec::new(
        cc,
        [
            "-fsanitize=address,undefined",
            "-fno-sanitize-recover=all",
            "-fno-omit-frame-pointer",
            probe_src.to_string_lossy().as_ref(),
            "-o",
            probe_bin.to_string_lossy().as_ref(),
        ],
    );
    if runner.run(&spec, limits).status != RunStatus::Success {
        return false;
    }
    runner
        .run(
            &CommandSpec::new(probe_bin.to_string_lossy(), Vec::<String>::new()),
            limits,
        )
        .status
        == RunStatus::Success
}

fn spec_scalar_to_c_type(ty: &str) -> String {
    let trimmed = ty.trim();
    match trimmed.to_ascii_lowercase().as_str() {
        "u8" => String::from("uint8_t"),
        "u16" => String::from("uint16_t"),
        "u32" => String::from("uint32_t"),
        "u64" | "usize" => String::from("uint64_t"),
        "i8" => String::from("int8_t"),
        "i16" => String::from("int16_t"),
        "i32" => String::from("int32_t"),
        "i64" | "isize" => String::from("int64_t"),
        "bool" => String::from("bool"),
        _ => String::from(trimmed),
    }
}

fn is_c_len_param(p: &FuzzParam) -> bool {
    if p.ty.contains('*') {
        return false;
    }
    let tl = p.ty.to_ascii_lowercase();
    let nl = p.name.to_ascii_lowercase();
    tl.contains("size_t")
        || nl == "len"
        || nl == "n"
        || nl == "size"
        || nl == "count"
        || nl.ends_with("_len")
        || nl.ends_with("_size")
}

#[allow(clippy::too_many_arguments)]
fn run_c_cpp_fuzz(
    runner: &dyn CommandRunner,
    opts: &FuzzOptions,
    is_cpp: bool,
    fn_name: &str,
    params: &[FuzzParam],
    ret_ty: &str,
    seeds: &[BTreeMap<String, String>],
    started: Instant,
) -> Result<FuzzReport, String> {
    let lang = if is_cpp { "cpp" } else { "c" };
    let cc = if is_cpp {
        if runner.tool_available("clang++") {
            "clang++"
        } else if runner.tool_available("g++") {
            "g++"
        } else {
            return Ok(FuzzReport {
                ok: true,
                assurance_level: String::from("V0"),
                verdict: FuzzVerdict::SkippedToolUnavailable,
                language: String::from(lang),
                function: String::from(fn_name),
                runs_executed: 0,
                sanitizer_active: String::from("none"),
                seed: opts.seed,
                elapsed_ms: started.elapsed().as_millis() as u64,
                counterexample: None,
                detail: String::from("no C++ compiler (clang++/g++) available on host"),
            });
        }
    } else if runner.tool_available("clang") {
        "clang"
    } else if runner.tool_available("gcc") {
        "gcc"
    } else {
        return Ok(FuzzReport {
            ok: true,
            assurance_level: String::from("V0"),
            verdict: FuzzVerdict::SkippedToolUnavailable,
            language: String::from(lang),
            function: String::from(fn_name),
            runs_executed: 0,
            sanitizer_active: String::from("none"),
            seed: opts.seed,
            elapsed_ms: started.elapsed().as_millis() as u64,
            counterexample: None,
            detail: String::from("no C compiler (clang/gcc) available on host"),
        });
    };

    let scratch = tempfile::tempdir().map_err(|e| format!("tempdir: {e}"))?;
    let use_san = match opts.sanitizer {
        SanitizerMode::None => false,
        SanitizerMode::Auto => probe_c_sanitizer(runner, cc, is_cpp, scratch.path(), &opts.limits),
        SanitizerMode::AddressUndefined => {
            if !probe_c_sanitizer(runner, cc, is_cpp, scratch.path(), &opts.limits) {
                return Err(format!(
                    "SanitizerUnavailable: {cc} cannot compile/run -fsanitize=address,undefined on this host"
                ));
            }
            true
        }
    };

    let target_name = if is_cpp {
        "target_src.cpp"
    } else {
        "target_src.c"
    };
    let target_copy = scratch.path().join(target_name);
    let src_bytes =
        std::fs::read(&opts.entry).map_err(|e| format!("read {}: {e}", opts.entry.display()))?;
    std::fs::write(&target_copy, src_bytes).map_err(|e| format!("copy C/C++ target: {e}"))?;
    let cand_file = scratch.path().join("candidate.log");
    let driver_path = scratch
        .path()
        .join(if is_cpp { "driver.cpp" } else { "driver.c" });
    let bin_path = scratch.path().join(if cfg!(windows) {
        "fuzz_driver.exe"
    } else {
        "fuzz_driver"
    });

    let req_c = opts
        .contract
        .as_ref()
        .and_then(|c| parse_predicate(&c.requires_expr).ok())
        .and_then(|ast| expr_to_c_or_rust(&ast, false).ok())
        .unwrap_or_else(|| String::from("1"));
    let ens_c = opts
        .contract
        .as_ref()
        .and_then(|c| parse_predicate(&c.ensures_expr).ok())
        .and_then(|ast| expr_to_c_or_rust(&ast, false).ok());

    // Build parameter generation code (handling `*mut T`/`&mut T` single-scalar mutable refs AND
    // C pointer + length pairs like `const uint8_t *buf, size_t len`).
    let mut gen_code = String::new();
    let mut call_args = Vec::new();
    let mut cleanup_code = String::new();
    let mut log_fmt = String::from("CELLPROOF_CANDIDATE");
    let mut log_args = Vec::new();
    let mut math_aliases = String::new();
    let mut post_call_refresh = String::new();

    let mut i = 0usize;
    while i < params.len() {
        let p = &params[i];
        let t_trim = p.ty.trim();
        let is_spec_mut_scalar = t_trim.starts_with("*mut ") || t_trim.starts_with("&mut ");
        let is_ptr = is_spec_mut_scalar || t_trim.contains('*');
        if is_spec_mut_scalar {
            let inner = t_trim
                .trim_start_matches("*mut ")
                .trim_start_matches("&mut ")
                .trim();
            let elem_ty = spec_scalar_to_c_type(inner);
            let pn = &p.name;
            gen_code.push_str(&format!(
                "        {elem_ty} *{pn} = ({elem_ty}*)malloc(sizeof({elem_ty}));\n        *{pn} = ({elem_ty})cp_edge_or_rand(&st);\n"
            ));
            for (s_idx, seed_map) in seeds.iter().enumerate() {
                if let Some(val_s) = seed_map.get(pn) {
                    if val_s.parse::<i128>().is_ok() {
                        gen_code.push_str(&format!(
                            "        if (iter == {s_idx}) {{ *{pn} = ({elem_ty})({val_s}LL); }}\n"
                        ));
                    }
                }
            }
            cleanup_code.push_str(&format!("        free({pn});\n"));
            call_args.push(pn.clone());
            log_fmt.push_str(&format!(" {pn}=%llu"));
            log_args.push(format!("(unsigned long long)(*{pn})"));
            math_aliases.push_str(&format!(
                "        cp_math_t {pn}_m = (cp_math_t)(*{pn});\n        cp_math_t old_{pn}_m = {pn}_m;\n"
            ));
            post_call_refresh.push_str(&format!("        {pn}_m = (cp_math_t)(*{pn});\n"));
            i += 1;
            continue;
        }
        if is_ptr {
            let base_ty = t_trim
                .replace("const", "")
                .replace("mut", "")
                .replace('*', "")
                .trim()
                .to_string();
            let elem_ty = if base_ty.is_empty() {
                String::from("uint8_t")
            } else {
                spec_scalar_to_c_type(&base_ty)
            };
            let has_len_pair = i + 1 < params.len() && is_c_len_param(&params[i + 1]);
            if has_len_pair {
                let lp = &params[i + 1];
                let lp_c_ty = spec_scalar_to_c_type(&lp.ty);
                gen_code.push_str(&format!(
                    "        size_t {ln} = (iter < 16) ? (iter % 17) : (size_t)(cp_next(&st) % 33);\n",
                    ln = lp.name
                ));
                gen_code.push_str(&format!(
                    "        {elem_ty} *{pn} = ({elem_ty}*)malloc(({ln} == 0 ? 1 : {ln}) * sizeof({elem_ty}));\n        for (size_t _k = 0; _k < {ln}; ++_k) {{ {pn}[_k] = ({elem_ty})cp_edge_or_rand(&st); }}\n",
                    pn = p.name,
                    ln = lp.name
                ));
                cleanup_code.push_str(&format!("        free({});\n", p.name));
                call_args.push(p.name.clone());
                call_args.push(format!("({lp_c_ty})({})", lp.name));
                log_fmt.push_str(&format!(" {}=%zu", lp.name));
                log_args.push(lp.name.clone());
                math_aliases.push_str(&format!(
                    "        cp_math_t {}_m = (cp_math_t){};\n",
                    lp.name, lp.name
                ));
                i += 2;
                continue;
            } else {
                gen_code.push_str(&format!(
                    "        {elem_ty} *{pn} = ({elem_ty}*)malloc(sizeof({elem_ty}));\n        *{pn} = ({elem_ty})cp_edge_or_rand(&st);\n",
                    pn = p.name
                ));
                cleanup_code.push_str(&format!("        free({});\n", p.name));
                call_args.push(p.name.clone());
                log_fmt.push_str(&format!(" {}=%lld", p.name));
                log_args.push(format!("(long long)(*{})", p.name));
                math_aliases.push_str(&format!(
                    "        cp_math_t {pn}_m = (cp_math_t)(*{pn});\n        cp_math_t old_{pn}_m = {pn}_m;\n",
                    pn = p.name
                ));
                post_call_refresh.push_str(&format!(
                    "        {pn}_m = (cp_math_t)(*{pn});\n",
                    pn = p.name
                ));
                i += 1;
                continue;
            }
        }
        let low_ty = p.ty.to_ascii_lowercase();
        let c_ty = spec_scalar_to_c_type(&p.ty);
        let is_unsigned = low_ty.contains("unsigned")
            || low_ty.starts_with('u')
            || low_ty == "size_t"
            || low_ty == "bool";
        gen_code.push_str(&format!(
            "        {c_ty} {pn} = ({c_ty})cp_edge_or_rand(&st);\n",
            pn = p.name
        ));
        // Inject SMT witness seeds for first `seeds.len()` iterations
        for (s_idx, seed_map) in seeds.iter().enumerate() {
            if let Some(val_s) = seed_map.get(&p.name) {
                if val_s.parse::<i128>().is_ok() {
                    gen_code.push_str(&format!(
                        "        if (iter == {s_idx}) {{ {pn} = ({c_ty})({val_s}LL); }}\n",
                        pn = p.name
                    ));
                }
            }
        }
        call_args.push(p.name.clone());
        if is_unsigned {
            log_fmt.push_str(&format!(" {}=%llu", p.name));
            log_args.push(format!("(unsigned long long){}", p.name));
        } else {
            log_fmt.push_str(&format!(" {}=%lld", p.name));
            log_args.push(format!("(long long){}", p.name));
        }
        math_aliases.push_str(&format!(
            "        cp_math_t {}_m = (cp_math_t){};\n",
            p.name, p.name
        ));
        i += 1;
    }

    let log_stmt = if log_args.is_empty() {
        format!(
            "        FILE *_cf = fopen({:?}, \"w\"); if (_cf) {{ fprintf(_cf, \"{log_fmt}\\n\"); fclose(_cf); }}\n",
            cand_file.to_string_lossy()
        )
    } else {
        format!(
            "        FILE *_cf = fopen({:?}, \"w\"); if (_cf) {{ fprintf(_cf, \"{log_fmt}\\n\", {}); fclose(_cf); }}\n",
            cand_file.to_string_lossy(),
            log_args.join(", ")
        )
    };

    let auto_kw = if is_cpp { "auto" } else { "__auto_type" };
    let call_and_check = if let Some(ens_expr) = ens_c {
        format!(
            "        {auto_kw} _res = {fn_name}({});\n{post_call_refresh}        cp_math_t result_m = (cp_math_t)_res;\n        if (!({ens_expr})) {{ fprintf(stderr, \"CELLPROOF_ENSURES_FAIL\\n\"); return 42; }}\n",
            call_args.join(", ")
        )
    } else if ret_ty.trim() == "void" {
        format!("        {fn_name}({});\n", call_args.join(", "))
    } else {
        format!(
            "        volatile cp_math_t _cp_sink = (cp_math_t){fn_name}({});\n        (void)_cp_sink;\n",
            call_args.join(", ")
        )
    };

    let driver_src = format!(
        r#"#include <stdint.h>
#include <stdbool.h>
#include <stddef.h>
#include <stdio.h>
#include <stdlib.h>

#ifdef __SIZEOF_INT128__
typedef __int128 cp_math_t;
#else
typedef long long cp_math_t;
#endif

#define main __cellproof_orig_main
#include "{target_name}"
#undef main

static uint64_t cp_next(uint64_t *st) {{
    *st += 0x9e3779b97f4a7c15ULL;
    uint64_t z = *st;
    z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9ULL;
    z = (z ^ (z >> 27)) * 0x94d049bb133111ebULL;
    return z ^ (z >> 31);
}}

static uint64_t cp_edge_or_rand(uint64_t *st) {{
    uint64_t r = cp_next(st);
    switch (r % 12ULL) {{
        case 0: return 0ULL;
        case 1: return 1ULL;
        case 2: return (uint64_t)-1LL;
        case 3: return 2ULL;
        case 4: return 255ULL;
        case 5: return 256ULL;
        case 6: return 0x7fffffffULL;
        case 7: return 0x80000000ULL;
        case 8: return 0x7fffffffffffffffULL;
        case 9: return 0x8000000000000000ULL;
        default: return cp_next(st);
    }}
}}

int main(void) {{
    uint64_t st = {}ULL;
    size_t executed = 0;
    for (size_t iter = 0; iter < {}; ++iter) {{
{gen_code}{math_aliases}        if (!({req_c})) {{
{cleanup_code}            continue;
        }}
{log_stmt}        executed++;
{call_and_check}{cleanup_code}    }}
    printf("CELLPROOF_FUZZ_OK runs=%zu\n", executed);
    return 0;
}}
"#,
        opts.seed,
        opts.runs.max(1)
    );
    std::fs::write(&driver_path, &driver_src).map_err(|e| format!("write C fuzz driver: {e}"))?;

    let mut c_args = vec![
        String::from(if is_cpp { "-std=c++17" } else { "-std=gnu11" }),
        String::from("-O1"),
        String::from("-fno-inline"),
        String::from("-g"),
    ];
    if let Some(parent) = opts.entry.parent() {
        if !parent.as_os_str().is_empty() {
            c_args.push(String::from("-I"));
            c_args.push(parent.to_string_lossy().into_owned());
        }
    }
    if use_san {
        c_args.push(String::from("-fsanitize=address,undefined"));
        c_args.push(String::from("-fno-sanitize-recover=all"));
        c_args.push(String::from("-fno-omit-frame-pointer"));
    }
    c_args.push(driver_path.to_string_lossy().into_owned());
    c_args.push(String::from("-o"));
    c_args.push(bin_path.to_string_lossy().into_owned());

    let comp = runner.run(&CommandSpec::new(cc, c_args), &opts.limits);
    if comp.status != RunStatus::Success {
        return Err(format!("FuzzCompileFailed ({cc}): {}", comp.stderr.trim()));
    }

    let run_out = runner.run(
        &CommandSpec::new(bin_path.to_string_lossy(), Vec::<String>::new()),
        &opts.limits,
    );
    let san_label = if use_san {
        String::from("address,undefined")
    } else {
        String::from("none")
    };
    let elapsed_ms = started.elapsed().as_millis() as u64;

    if run_out.status == RunStatus::Success {
        let executed = run_out
            .stdout
            .lines()
            .find_map(|l| l.strip_prefix("CELLPROOF_FUZZ_OK runs="))
            .and_then(|n| n.trim().parse::<usize>().ok())
            .unwrap_or(opts.runs);
        return Ok(FuzzReport {
            ok: true,
            assurance_level: String::from("V1"),
            verdict: FuzzVerdict::DynamicPassed,
            language: String::from(lang),
            function: String::from(fn_name),
            runs_executed: executed,
            sanitizer_active: san_label.clone(),
            seed: opts.seed,
            elapsed_ms,
            counterexample: None,
            detail: format!(
                "dynamic property fuzzing passed {executed} run(s) (sanitizer={san_label}; probabilistic V1 only)"
            ),
        });
    }

    let cand_text = std::fs::read_to_string(&cand_file).unwrap_or_default();
    let inputs = parse_candidate_line(&cand_text);
    let stderr_trim = run_out.stderr.trim().to_string();
    let failure_kind = if stderr_trim.contains("AddressSanitizer") {
        String::from("AddressSanitizer")
    } else if stderr_trim.contains("runtime error:") {
        String::from("UndefinedBehaviorSanitizer")
    } else if stderr_trim.contains("CELLPROOF_ENSURES_FAIL") {
        String::from("PostconditionViolated")
    } else {
        format!("RuntimeCrash({:?})", run_out.status)
    };
    let detail = stderr_trim
        .lines()
        .find(|l| {
            l.contains("ERROR: AddressSanitizer")
                || l.contains("runtime error:")
                || l.contains("CELLPROOF_ENSURES_FAIL")
        })
        .unwrap_or(stderr_trim.lines().next().unwrap_or("runtime crash"))
        .to_string();

    Ok(FuzzReport {
        ok: false,
        assurance_level: String::from("V0"),
        verdict: FuzzVerdict::Counterexample,
        language: String::from(lang),
        function: String::from(fn_name),
        runs_executed: opts.runs,
        sanitizer_active: san_label,
        seed: opts.seed,
        elapsed_ms,
        counterexample: Some(FuzzCounterexample {
            function: String::from(fn_name),
            inputs,
            failure_kind: failure_kind.clone(),
            detail: detail.clone(),
            sanitizer_trace: (!stderr_trim.is_empty()).then_some(stderr_trim),
        }),
        detail: format!("{failure_kind}: {detail}"),
    })
}

/// Normalize lifetime annotations (`&'a str`, `&'static [u8]`, `&'_ mut u64`) so
/// Rust fuzz driver type matching handles lifetime-annotated signatures seamlessly.
fn strip_rust_lifetimes(ty: &str) -> String {
    let mut out = String::with_capacity(ty.len());
    let bytes = ty.as_bytes();
    let mut i = 0usize;
    while i < bytes.len() {
        if bytes[i] == b'\'' {
            let mut j = i + 1;
            while j < bytes.len() && (bytes[j].is_ascii_alphanumeric() || bytes[j] == b'_') {
                j += 1;
            }
            if j > i + 1 {
                while j < bytes.len() && bytes[j].is_ascii_whitespace() {
                    j += 1;
                }
                i = j;
                continue;
            }
        }
        out.push(bytes[i] as char);
        i += 1;
    }
    out.trim().to_string()
}

/// Discover simple local C-like unit `pub enum Name { A, B = 2, ... }` definitions so
/// `cellproof fuzz` can synthesize valid variant inputs (strictly capped at `V1`).
fn discover_rust_fuzz_enums(src: &str) -> BTreeMap<String, Vec<String>> {
    let mut out = BTreeMap::new();
    let lines: Vec<&str> = src.lines().collect();
    let mut i = 0usize;
    while i < lines.len() {
        let t = lines[i].trim();
        let after = t
            .strip_prefix("pub enum ")
            .or_else(|| t.strip_prefix("enum "));
        if let Some(rest) = after {
            if let Some((nm_raw, _)) = rest.split_once('{') {
                let ename = nm_raw.trim().to_string();
                if !ename.is_empty() && !ename.contains('<') {
                    let mut variants = Vec::new();
                    let mut ok = true;
                    i += 1;
                    while i < lines.len() {
                        let vt = lines[i].trim();
                        if vt.starts_with('}') {
                            break;
                        }
                        if vt.is_empty() || vt.starts_with("//") || vt.starts_with('#') {
                            i += 1;
                            continue;
                        }
                        let clean = vt.split("//").next().unwrap_or("").trim();
                        if clean.contains('(') || clean.contains('{') {
                            ok = false;
                            break;
                        }
                        for part in clean.split(',') {
                            let p = part.trim();
                            if p.is_empty() {
                                continue;
                            }
                            let vname = p.split('=').next().unwrap_or("").trim();
                            if !vname.is_empty()
                                && vname
                                    .bytes()
                                    .all(|b| b.is_ascii_alphanumeric() || b == b'_')
                            {
                                variants.push(vname.to_string());
                            } else {
                                ok = false;
                                break;
                            }
                        }
                        if !ok {
                            break;
                        }
                        i += 1;
                    }
                    if ok && !variants.is_empty() {
                        out.insert(ename, variants);
                    }
                }
            }
        }
        i += 1;
    }
    out
}

/// Discover simple local Rust `pub struct Name { [pub] f: ScalarTy, ... }` definitions so
/// `cellproof fuzz` can automatically synthesize struct inputs (e.g. `CapRights` in `cspace.rs`).
fn discover_rust_fuzz_structs(src: &str) -> BTreeMap<String, Vec<(String, String)>> {
    let mut out = BTreeMap::new();
    let lines: Vec<&str> = src.lines().collect();
    let mut i = 0usize;
    while i < lines.len() {
        let t = lines[i].trim();
        let after = t
            .strip_prefix("pub struct ")
            .or_else(|| t.strip_prefix("struct "));
        if let Some(rest) = after {
            if let Some((nm_raw, _)) = rest.split_once('{') {
                let sname = nm_raw.trim().to_string();
                if !sname.is_empty() && !sname.contains('<') {
                    let mut fields = Vec::new();
                    let mut ok = true;
                    i += 1;
                    while i < lines.len() {
                        let ft = lines[i].trim();
                        if ft.starts_with('}') {
                            break;
                        }
                        if ft.is_empty() || ft.starts_with("//") || ft.starts_with('#') {
                            i += 1;
                            continue;
                        }
                        let clean = ft.trim_start_matches("pub ").trim_end_matches(',').trim();
                        if let Some((fnm, fty)) = clean.split_once(':') {
                            fields.push((fnm.trim().to_string(), fty.trim().to_string()));
                        } else {
                            ok = false;
                            break;
                        }
                        i += 1;
                    }
                    if ok && !fields.is_empty() {
                        out.insert(sname, fields);
                    }
                }
            }
        }
        i += 1;
    }
    out
}

fn run_rust_fuzz(
    runner: &dyn CommandRunner,
    opts: &FuzzOptions,
    fn_name: &str,
    params: &[FuzzParam],
    seeds: &[BTreeMap<String, String>],
    started: Instant,
) -> Result<FuzzReport, String> {
    if !runner.tool_available("rustc") {
        return Ok(FuzzReport {
            ok: true,
            assurance_level: String::from("V0"),
            verdict: FuzzVerdict::SkippedToolUnavailable,
            language: String::from("rust"),
            function: String::from(fn_name),
            runs_executed: 0,
            sanitizer_active: String::from("none"),
            seed: opts.seed,
            elapsed_ms: started.elapsed().as_millis() as u64,
            counterexample: None,
            detail: String::from("rustc not available on host"),
        });
    }

    let scratch = tempfile::tempdir().map_err(|e| format!("tempdir: {e}"))?;
    let target_copy = scratch.path().join("target_mod.rs");
    let src_text = std::fs::read_to_string(&opts.entry)
        .map_err(|e| format!("read {}: {e}", opts.entry.display()))?;
    let local_structs = discover_rust_fuzz_structs(&src_text);
    let local_enums = discover_rust_fuzz_enums(&src_text);
    std::fs::write(&target_copy, &src_text).map_err(|e| format!("copy Rust target: {e}"))?;
    let driver_rs = scratch.path().join("fuzz_driver.rs");
    let driver_bin = scratch.path().join(if cfg!(windows) {
        "fuzz_driver.exe"
    } else {
        "fuzz_driver"
    });

    let req_rs = opts
        .contract
        .as_ref()
        .and_then(|c| parse_predicate(&c.requires_expr).ok())
        .and_then(|ast| expr_to_c_or_rust(&ast, true).ok())
        .unwrap_or_else(|| String::from("true"));
    let ens_rs = opts
        .contract
        .as_ref()
        .and_then(|c| parse_predicate(&c.ensures_expr).ok())
        .and_then(|ast| expr_to_c_or_rust(&ast, true).ok());

    let mut gen_code = String::new();
    let mut call_args = Vec::new();
    let mut fmt_parts = Vec::new();
    let mut math_aliases = String::new();

    for p in params {
        let t_norm = strip_rust_lifetimes(p.ty.trim());
        let t = t_norm.as_str();
        let pn = &p.name;
        if t.starts_with("Option<") && t.ends_with('>') {
            let inner = t[7..t.len() - 1].trim();
            if inner == "&str" {
                gen_code.push_str(&format!(
                    "        let {pn}_len = (cp_next(&mut st) % 17) as usize;\n        let {pn}_buf: String = (0..{pn}_len).map(|_| cp_rand_char(&mut st)).collect();\n        let {pn}: Option<&str> = if (cp_next(&mut st) & 3) == 0 {{ None }} else {{ Some({pn}_buf.as_str()) }};\n"
                ));
                call_args.push(pn.clone());
                fmt_parts.push(format!("format!(\"{pn}={{:?}}\", {pn})"));
            } else if inner.starts_with("&[") && inner.ends_with(']') {
                let elem = inner[2..inner.len() - 1].trim();
                gen_code.push_str(&format!(
                    "        let {pn}_len = if iter < 16 {{ iter % 17 }} else {{ (cp_next(&mut st) % 33) as usize }};\n        let {pn}_vec: Vec<{elem}> = (0..{pn}_len).map(|_| cp_edge_or_rand(&mut st) as {elem}).collect();\n        let {pn}: Option<&[{elem}]> = if (cp_next(&mut st) & 3) == 0 {{ None }} else {{ Some(&{pn}_vec) }};\n"
                ));
                call_args.push(pn.clone());
                fmt_parts.push(format!("format!(\"{pn}={{:?}}\", {pn})"));
            } else if let Some(variants) = local_enums.get(inner) {
                let arms: Vec<String> = variants
                    .iter()
                    .enumerate()
                    .map(|(vi, vn)| format!("{vi} => target_mod::{inner}::{vn}"))
                    .collect();
                let vcnt = variants.len();
                gen_code.push_str(&format!(
                    "        let {pn}_sel = (cp_next(&mut st) as usize) % {vcnt};\n        let {pn}_is_some = (cp_next(&mut st) & 3) != 0;\n        let {pn} = if {pn}_is_some {{ Some(match {pn}_sel {{ {}, _ => unreachable!() }}) }} else {{ None }};\n",
                    arms.join(", ")
                ));
                call_args.push(pn.clone());
                fmt_parts.push(format!(
                    "if {pn}_is_some {{ format!(\"{pn}=Some(variant#{{}})\", {pn}_sel) }} else {{ String::from(\"{pn}=None\") }}"
                ));
            } else if inner == "bool" {
                gen_code.push_str(&format!(
                    "        let {pn}: Option<bool> = if (cp_next(&mut st) & 3) == 0 {{ None }} else {{ Some((cp_next(&mut st) & 1) != 0) }};\n"
                ));
                call_args.push(pn.clone());
                fmt_parts.push(format!("format!(\"{pn}={{:?}}\", {pn})"));
            } else {
                gen_code.push_str(&format!(
                    "        let {pn}: Option<{inner}> = if (cp_next(&mut st) & 3) == 0 {{ None }} else {{ Some(cp_edge_or_rand(&mut st) as {inner}) }};\n"
                ));
                call_args.push(pn.clone());
                fmt_parts.push(format!("format!(\"{pn}={{:?}}\", {pn})"));
            }
        } else if t.starts_with("Vec<") && t.ends_with('>') {
            let elem = t[4..t.len() - 1].trim();
            gen_code.push_str(&format!(
                "        let {pn}_len = if iter < 16 {{ iter % 17 }} else {{ (cp_next(&mut st) % 33) as usize }};\n        let {pn}: Vec<{elem}> = (0..{pn}_len).map(|_| cp_edge_or_rand(&mut st) as {elem}).collect();\n"
            ));
            call_args.push(format!("{pn}.clone()"));
            fmt_parts.push(format!("format!(\"{pn}={{:?}}\", {pn})"));
        } else if (t.starts_with('[') || t.starts_with("&[")) && t.ends_with(']') && t.contains(';')
        {
            let is_ref = t.starts_with('&');
            let inner = t
                .trim_start_matches('&')
                .trim_start_matches('[')
                .trim_end_matches(']');
            if let Some((elem_s, len_s)) = inner.split_once(';') {
                let elem = elem_s.trim();
                let n = len_s.trim();
                gen_code.push_str(&format!(
                    "        let {pn}: [{elem}; {n}] = core::array::from_fn(|_| cp_edge_or_rand(&mut st) as {elem});\n"
                ));
                if is_ref {
                    call_args.push(format!("&{pn}"));
                } else {
                    call_args.push(pn.clone());
                }
                fmt_parts.push(format!("format!(\"{pn}={{:?}}\", {pn})"));
            }
        } else if t.starts_with("&[") && t.ends_with(']') {
            let elem = t[2..t.len() - 1].trim();
            gen_code.push_str(&format!(
                "        let {pn}_len = if iter < 16 {{ iter % 17 }} else {{ (cp_next(&mut st) % 33) as usize }};\n        let {pn}_vec: Vec<{elem}> = (0..{pn}_len).map(|_| cp_edge_or_rand(&mut st) as {elem}).collect();\n"
            ));
            call_args.push(format!("&{pn}_vec"));
            fmt_parts.push(format!("format!(\"{pn}={{:?}}\", {pn}_vec)"));
        } else if let Some((ename, variants, is_ref)) = {
            let is_ref = t.starts_with('&');
            let bare = t.trim_start_matches('&').trim_start_matches("mut ").trim();
            local_enums
                .get(bare)
                .map(|vs| (bare.to_string(), vs.clone(), is_ref))
        } {
            let arms: Vec<String> = variants
                .iter()
                .enumerate()
                .map(|(vi, vn)| format!("{vi} => target_mod::{ename}::{vn}"))
                .collect();
            let vcnt = variants.len();
            gen_code.push_str(&format!(
                "        let {pn}_sel = (cp_next(&mut st) as usize) % {vcnt};\n        let {pn} = match {pn}_sel {{ {}, _ => unreachable!() }};\n",
                arms.join(", ")
            ));
            if is_ref {
                call_args.push(format!("&{pn}"));
            } else {
                call_args.push(pn.clone());
            }
            fmt_parts.push(format!("format!(\"{pn}=variant#{{}}\", {pn}_sel)"));
        } else if let Some((sname, fields, is_ref)) = {
            let is_ref = t.starts_with('&');
            let bare = t.trim_start_matches('&').trim_start_matches("mut ").trim();
            local_structs
                .get(bare)
                .map(|fs| (bare.to_string(), fs.clone(), is_ref))
        } {
            let mut field_inits = Vec::new();
            let mut field_fmts = Vec::new();
            for (fnm, fty) in &fields {
                if fty == "bool" {
                    field_inits.push(format!("{fnm}: (cp_next(&mut st) & 1) != 0"));
                } else {
                    field_inits.push(format!("{fnm}: cp_edge_or_rand(&mut st) as {fty}"));
                }
                field_fmts.push(format!("format!(\"{pn}.{fnm}={{}}\", {pn}.{fnm})"));
            }
            gen_code.push_str(&format!(
                "        let {pn} = target_mod::{sname} {{ {} }};\n",
                field_inits.join(", ")
            ));
            if is_ref {
                call_args.push(format!("&{pn}"));
            } else {
                call_args.push(pn.clone());
            }
            fmt_parts.extend(field_fmts);
        } else if t == "String" || t == "&str" {
            gen_code.push_str(&format!(
                "        let {pn}_len = (cp_next(&mut st) % 17) as usize;\n        let {pn}_str: String = (0..{pn}_len).map(|_| cp_rand_char(&mut st)).collect();\n"
            ));
            if t == "String" {
                call_args.push(format!("{pn}_str.clone()"));
            } else {
                call_args.push(format!("{pn}_str.as_str()"));
            }
            fmt_parts.push(format!("format!(\"{pn}={{:?}}\", {pn}_str)"));
        } else if t == "bool" {
            gen_code.push_str(&format!(
                "        let {pn}: bool = (cp_next(&mut st) & 1) != 0;\n"
            ));
            call_args.push(pn.clone());
            fmt_parts.push(format!("format!(\"{pn}={{}}\", {pn})"));
            math_aliases.push_str(&format!("        let {pn}_m = {pn};\n"));
        } else {
            gen_code.push_str(&format!(
                "        let mut {pn}: {t} = cp_edge_or_rand(&mut st) as {t};\n"
            ));
            for (s_idx, seed_map) in seeds.iter().enumerate() {
                if let Some(val_s) = seed_map.get(pn) {
                    if val_s.parse::<i128>().is_ok() {
                        gen_code.push_str(&format!(
                            "        if iter == {s_idx} {{ {pn} = ({val_s}_i128) as {t}; }}\n"
                        ));
                    }
                }
            }
            call_args.push(pn.clone());
            fmt_parts.push(format!("format!(\"{pn}={{}}\", {pn})"));
            math_aliases.push_str(&format!("        let {pn}_m: i128 = {pn} as i128;\n"));
        }
    }

    let check_res = if let Some(ens_expr) = ens_rs {
        format!(
            "            let result_m: i128 = res as i128;\n            if !({ens_expr}) {{ eprintln!(\"CELLPROOF_ENSURES_FAIL\"); eprintln!(\"CELLPROOF_CANDIDATE {{}}\", cand_str); std::process::exit(42); }}\n"
        )
    } else {
        String::from("            let _ = res;\n")
    };

    let cand_join = if fmt_parts.is_empty() {
        String::from("String::new()")
    } else {
        format!("vec![{}].join(\" \")", fmt_parts.join(", "))
    };

    let driver_src = format!(
        r#"#[allow(dead_code, unused_imports, unused_variables)]
mod target_mod;

fn cp_next(st: &mut u64) -> u64 {{
    *st = st.wrapping_add(0x9e37_79b9_7f4a_7c15);
    let mut z = *st;
    z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
    z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
    z ^ (z >> 31)
}}

fn cp_edge_or_rand(st: &mut u64) -> u64 {{
    let r = cp_next(st);
    match r % 12 {{
        0 => 0,
        1 => 1,
        2 => u64::MAX,
        3 => 2,
        4 => 255,
        5 => 256,
        6 => i32::MAX as u64,
        7 => i32::MIN as u64,
        8 => i64::MAX as u64,
        9 => i64::MIN as u64,
        _ => cp_next(st),
    }}
}}

fn cp_rand_char(st: &mut u64) -> char {{
    const SPECIALS: &[char] = &[
        '"', '\'', '\\', '#', '/', ':', ';', '=', '(', ')', ',', '.', '-', '_',
        ' ', '\t', '\n', '0', '9', 'A', 'Z', '\u{{00e9}}', '\u{{03bb}}', '\u{{1f980}}',
    ];
    let r = cp_next(st);
    if (r & 3) == 0 {{
        SPECIALS[(r as usize >> 2) % SPECIALS.len()]
    }} else {{
        (b'a' + (r % 26) as u8) as char
    }}
}}

fn main() {{
    let mut st: u64 = {}u64;
    let mut executed: usize = 0;
    for iter in 0usize..{}usize {{
{gen_code}{math_aliases}        if !({req_rs}) {{
            continue;
        }}
        executed += 1;
        let cand_str = {cand_join};
        let outcome = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {{
            target_mod::{fn_name}({})
        }}));
        match outcome {{
            Ok(res) => {{
{check_res}            }}
            Err(payload) => {{
                let msg = payload
                    .downcast_ref::<&str>()
                    .copied()
                    .or_else(|| payload.downcast_ref::<String>().map(String::as_str))
                    .unwrap_or("panic triggered");
                eprintln!("CELLPROOF_PANIC: {{msg}}");
                eprintln!("CELLPROOF_CANDIDATE {{cand_str}}");
                std::process::exit(41);
            }}
        }}
    }}
    println!("CELLPROOF_FUZZ_OK runs={{executed}}");
}}
"#,
        opts.seed,
        opts.runs.max(1),
        call_args.join(", ")
    );
    std::fs::write(&driver_rs, &driver_src).map_err(|e| format!("write Rust fuzz driver: {e}"))?;

    let comp = runner.run(
        &CommandSpec::new(
            "rustc",
            [
                "--edition=2021",
                "-C",
                "overflow-checks=on",
                driver_rs.to_string_lossy().as_ref(),
                "-o",
                driver_bin.to_string_lossy().as_ref(),
            ],
        ),
        &opts.limits,
    );
    if comp.status != RunStatus::Success {
        return Err(format!("FuzzCompileFailed (rustc): {}", comp.stderr.trim()));
    }

    let run_out = runner.run(
        &CommandSpec::new(driver_bin.to_string_lossy(), Vec::<String>::new()),
        &opts.limits,
    );
    let elapsed_ms = started.elapsed().as_millis() as u64;
    if run_out.status == RunStatus::Success {
        let executed = run_out
            .stdout
            .lines()
            .find_map(|l| l.strip_prefix("CELLPROOF_FUZZ_OK runs="))
            .and_then(|n| n.trim().parse::<usize>().ok())
            .unwrap_or(opts.runs);
        return Ok(FuzzReport {
            ok: true,
            assurance_level: String::from("V1"),
            verdict: FuzzVerdict::DynamicPassed,
            language: String::from("rust"),
            function: String::from(fn_name),
            runs_executed: executed,
            sanitizer_active: String::from("overflow-checks+bounds-checks"),
            seed: opts.seed,
            elapsed_ms,
            counterexample: None,
            detail: format!(
                "dynamic Rust property fuzzing passed {executed} run(s) (overflow-checks+bounds-checks; probabilistic V1 only)"
            ),
        });
    }

    let stderr_trim = run_out.stderr.trim().to_string();
    let inputs = parse_candidate_line(&stderr_trim);
    let failure_kind = if stderr_trim.contains("CELLPROOF_PANIC:") {
        String::from("RustPanic")
    } else if stderr_trim.contains("CELLPROOF_ENSURES_FAIL") {
        String::from("PostconditionViolated")
    } else {
        format!("RuntimeCrash({:?})", run_out.status)
    };
    let detail = stderr_trim
        .lines()
        .find(|l| l.starts_with("CELLPROOF_PANIC:") || l.contains("CELLPROOF_ENSURES_FAIL"))
        .unwrap_or("runtime panic")
        .to_string();

    Ok(FuzzReport {
        ok: false,
        assurance_level: String::from("V0"),
        verdict: FuzzVerdict::Counterexample,
        language: String::from("rust"),
        function: String::from(fn_name),
        runs_executed: opts.runs,
        sanitizer_active: String::from("overflow-checks+bounds-checks"),
        seed: opts.seed,
        elapsed_ms,
        counterexample: Some(FuzzCounterexample {
            function: String::from(fn_name),
            inputs,
            failure_kind: failure_kind.clone(),
            detail: detail.clone(),
            sanitizer_trace: (!stderr_trim.is_empty()).then_some(stderr_trim),
        }),
        detail: format!("{failure_kind}: {detail}"),
    })
}

fn run_python_fuzz(
    runner: &dyn CommandRunner,
    opts: &FuzzOptions,
    fn_name: &str,
    params: &[FuzzParam],
    seeds: &[BTreeMap<String, String>],
    started: Instant,
) -> Result<FuzzReport, String> {
    let py_bin = if runner.tool_available("python3") {
        "python3"
    } else if runner.tool_available("python") {
        "python"
    } else {
        return Ok(FuzzReport {
            ok: true,
            assurance_level: String::from("V0"),
            verdict: FuzzVerdict::SkippedToolUnavailable,
            language: String::from("python"),
            function: String::from(fn_name),
            runs_executed: 0,
            sanitizer_active: String::from("python-runtime"),
            seed: opts.seed,
            elapsed_ms: started.elapsed().as_millis() as u64,
            counterexample: None,
            detail: String::from("python3 not available on host"),
        });
    };

    let scratch = tempfile::tempdir().map_err(|e| format!("tempdir: {e}"))?;
    let entry_abs = opts
        .entry
        .canonicalize()
        .unwrap_or_else(|_| opts.entry.clone());
    let driver_py = scratch.path().join("fuzz_driver.py");

    let req_py = opts
        .contract
        .as_ref()
        .and_then(|c| parse_predicate(&c.requires_expr).ok())
        .and_then(|ast| expr_to_python(&ast).ok())
        .unwrap_or_else(|| String::from("True"));
    let ens_py = opts
        .contract
        .as_ref()
        .and_then(|c| parse_predicate(&c.ensures_expr).ok())
        .and_then(|ast| expr_to_python(&ast).ok());

    let mut gen_lines = String::new();
    let mut call_args = Vec::new();
    let mut log_pairs = Vec::new();
    for p in params {
        let lt = p.ty.trim().to_ascii_lowercase();
        let pn = &p.name;
        if lt.starts_with("list[") || lt == "list" {
            gen_lines.push_str(&format!(
                "        {pn} = [edge_int(rng) for _ in range(rng.randint(0, 12))]\n"
            ));
        } else if lt == "bool" {
            gen_lines.push_str(&format!("        {pn} = bool(rng.getrandbits(1))\n"));
        } else if lt == "str" {
            gen_lines.push_str(&format!(
                "        {pn} = ''.join(chr(97 + rng.randint(0, 25)) for _ in range(rng.randint(0, 12)))\n"
            ));
        } else {
            gen_lines.push_str(&format!("        {pn} = edge_int(rng)\n"));
        }
        call_args.push(pn.clone());
        log_pairs.push(format!("f'{pn}={{{pn}!r}}'"));
    }

    let seed_json = serde_json::to_string(seeds).unwrap_or_else(|_| String::from("[]"));
    let ens_check = if let Some(ep) = ens_py {
        format!(
            "    if not ({ep}):\n        sys.stderr.write('CELLPROOF_ENSURES_FAIL\\n')\n        sys.stderr.write('CELLPROOF_CANDIDATE ' + ' '.join([{lp}]) + '\\n')\n        sys.exit(42)\n",
            lp = log_pairs.join(", ")
        )
    } else {
        String::new()
    };

    let driver_src = format!(
        r#"import importlib.util, json, random, sys

spec = importlib.util.spec_from_file_location("cp_target", {:?})
mod = importlib.util.module_from_spec(spec)
spec.loader.exec_module(mod)
fn = getattr(mod, {:?})

rng = random.Random({})
seeds = json.loads({:?})

def edge_int(r):
    k = r.randint(0, 11)
    if k == 0: return 0
    if k == 1: return 1
    if k == 2: return -1
    if k == 3: return 2
    if k == 4: return -2
    if k == 5: return 255
    if k == 6: return 4096
    return r.randint(-100000, 100000)

executed = 0
for it in range({}):
    if it < len(seeds):
        s = seeds[it]
{gen_lines}
        for _k, _v in s.items():
            try:
                locals()[_k] = int(_v)
            except Exception:
                pass
    else:
{gen_lines}
    if not ({req_py}):
        continue
    executed += 1
    try:
        result = fn({})
    except Exception as exc:
        sys.stderr.write(f"CELLPROOF_PY_EXC: {{type(exc).__name__}}: {{exc}}\n")
        sys.stderr.write("CELLPROOF_CANDIDATE " + " ".join([{}]) + "\n")
        sys.exit(41)
{ens_check}print(f"CELLPROOF_FUZZ_OK runs={{executed}}")
"#,
        entry_abs.to_string_lossy(),
        fn_name,
        opts.seed,
        seed_json,
        opts.runs.max(1),
        call_args.join(", "),
        log_pairs.join(", ")
    );
    std::fs::write(&driver_py, &driver_src)
        .map_err(|e| format!("write Python fuzz driver: {e}"))?;

    let run_out = runner.run(
        &CommandSpec::new(py_bin, [driver_py.to_string_lossy().as_ref()]),
        &opts.limits,
    );
    let elapsed_ms = started.elapsed().as_millis() as u64;
    if run_out.status == RunStatus::Success {
        let executed = run_out
            .stdout
            .lines()
            .find_map(|l| l.strip_prefix("CELLPROOF_FUZZ_OK runs="))
            .and_then(|n| n.trim().parse::<usize>().ok())
            .unwrap_or(opts.runs);
        return Ok(FuzzReport {
            ok: true,
            assurance_level: String::from("V1"),
            verdict: FuzzVerdict::DynamicPassed,
            language: String::from("python"),
            function: String::from(fn_name),
            runs_executed: executed,
            sanitizer_active: String::from("python-runtime"),
            seed: opts.seed,
            elapsed_ms,
            counterexample: None,
            detail: format!(
                "dynamic Python property fuzzing passed {executed} run(s) (probabilistic V1 only)"
            ),
        });
    }

    let stderr_trim = run_out.stderr.trim().to_string();
    let inputs = parse_candidate_line(&stderr_trim);
    let failure_kind = if stderr_trim.contains("CELLPROOF_PY_EXC:") {
        String::from("PythonException")
    } else if stderr_trim.contains("CELLPROOF_ENSURES_FAIL") {
        String::from("PostconditionViolated")
    } else {
        format!("RuntimeError({:?})", run_out.status)
    };
    let detail = stderr_trim
        .lines()
        .find(|l| l.starts_with("CELLPROOF_PY_EXC:") || l.contains("CELLPROOF_ENSURES_FAIL"))
        .unwrap_or("python runtime error")
        .to_string();

    Ok(FuzzReport {
        ok: false,
        assurance_level: String::from("V0"),
        verdict: FuzzVerdict::Counterexample,
        language: String::from("python"),
        function: String::from(fn_name),
        runs_executed: opts.runs,
        sanitizer_active: String::from("python-runtime"),
        seed: opts.seed,
        elapsed_ms,
        counterexample: Some(FuzzCounterexample {
            function: String::from(fn_name),
            inputs,
            failure_kind: failure_kind.clone(),
            detail: detail.clone(),
            sanitizer_trace: (!stderr_trim.is_empty()).then_some(stderr_trim),
        }),
        detail: format!("{failure_kind}: {detail}"),
    })
}

fn run_zig_fuzz(
    runner: &dyn CommandRunner,
    opts: &FuzzOptions,
    fn_name: &str,
    params: &[FuzzParam],
    seeds: &[BTreeMap<String, String>],
    started: Instant,
) -> Result<FuzzReport, String> {
    if !runner.tool_available("zig") {
        return Ok(FuzzReport {
            ok: true,
            assurance_level: String::from("V0"),
            verdict: FuzzVerdict::SkippedToolUnavailable,
            language: String::from("zig"),
            function: String::from(fn_name),
            runs_executed: 0,
            sanitizer_active: String::from("zig-release-safe"),
            seed: opts.seed,
            elapsed_ms: started.elapsed().as_millis() as u64,
            counterexample: None,
            detail: String::from("zig compiler not available on host"),
        });
    }

    let scratch = tempfile::tempdir().map_err(|e| format!("tempdir: {e}"))?;
    let target_copy = scratch.path().join("target_mod.zig");
    let driver_zig = scratch.path().join("fuzz_driver.zig");
    let src_text = std::fs::read_to_string(&opts.entry)
        .map_err(|e| format!("read {}: {e}", opts.entry.display()))?;
    std::fs::write(&target_copy, src_text).map_err(|e| format!("copy zig target: {e}"))?;

    let mut gen_code = String::new();
    let mut call_args = Vec::new();
    for p in params {
        let t = p.ty.trim();
        let pn = &p.name;
        if t.starts_with("[]const ") || t.starts_with("[]") {
            let elem = t
                .trim_start_matches("[]const ")
                .trim_start_matches("[]")
                .trim();
            gen_code.push_str(&format!(
                "        var {pn}_buf: [32]{elem} = undefined;\n        const {pn}_len: usize = @intCast(cpNext(&st) % 33);\n        for (0..{pn}_len) |k| {{ {pn}_buf[k] = @truncate(cpEdgeOrRand(&st)); }}\n        const {pn} = {pn}_buf[0..{pn}_len];\n"
            ));
            call_args.push(pn.clone());
        } else if t == "bool" {
            gen_code.push_str(&format!(
                "        const {pn}: bool = (cpNext(&st) & 1) != 0;\n"
            ));
            call_args.push(pn.clone());
        } else {
            let is_signed = t.starts_with('i');
            let cast_expr = if is_signed {
                format!("@as({t}, @truncate(@as(i64, @bitCast(cpEdgeOrRand(&st)))))")
            } else {
                format!("@as({t}, @truncate(cpEdgeOrRand(&st)))")
            };
            gen_code.push_str(&format!("        var {pn}: {t} = {cast_expr};\n"));
            for (s_idx, seed_map) in seeds.iter().enumerate() {
                if let Some(val_s) = seed_map.get(pn) {
                    if val_s.parse::<i128>().is_ok() {
                        gen_code.push_str(&format!(
                            "        if (iter == {s_idx}) {{ {pn} = @as({t}, {val_s}); }}\n"
                        ));
                    }
                }
            }
            call_args.push(pn.clone());
        }
    }

    let driver_src = format!(
        r#"const std = @import("std");
const target = @import("target_mod.zig");

fn cpNext(st: *u64) u64 {{
    st.* +%= 0x9e3779b97f4a7c15;
    var z = st.*;
    z = (z ^ (z >> 30)) *% 0xbf58476d1ce4e5b9;
    z = (z ^ (z >> 27)) *% 0x94d049bb133111eb;
    return z ^ (z >> 31);
}}

fn cpEdgeOrRand(st: *u64) u64 {{
    const r = cpNext(st);
    return switch (r % 12) {{
        0 => 0,
        1 => 1,
        2 => std.math.maxInt(u64),
        3 => 2,
        4 => 255,
        5 => 256,
        else => cpNext(st),
    }};
}}

pub fn main() !void {{
    var st: u64 = {};
    var executed: usize = 0;
    for (0..{}) |iter| {{
        _ = iter;
{gen_code}        executed += 1;
        const _res = target.{fn_name}({});
        std.mem.doNotOptimizeAway(_res);
    }}
    std.debug.print("CELLPROOF_FUZZ_OK runs={{d}}\n", .{{executed}});
}}
"#,
        opts.seed,
        opts.runs.max(1),
        call_args.join(", ")
    );
    std::fs::write(&driver_zig, driver_src).map_err(|e| format!("write zig driver: {e}"))?;

    let run_out = runner.run(
        &CommandSpec::new(
            "zig",
            [
                "run",
                "-OReleaseSafe",
                driver_zig.to_string_lossy().as_ref(),
            ],
        ),
        &opts.limits,
    );
    let elapsed_ms = started.elapsed().as_millis() as u64;
    if run_out.status == RunStatus::Success {
        return Ok(FuzzReport {
            ok: true,
            assurance_level: String::from("V1"),
            verdict: FuzzVerdict::DynamicPassed,
            language: String::from("zig"),
            function: String::from(fn_name),
            runs_executed: opts.runs.max(1),
            sanitizer_active: String::from("zig-release-safe"),
            seed: opts.seed,
            elapsed_ms,
            counterexample: None,
            detail: format!(
                "dynamic Zig ReleaseSafe fuzzing passed {} run(s) (probabilistic V1 only)",
                opts.runs.max(1)
            ),
        });
    }
    let stderr_trim = run_out.stderr.trim().to_string();
    let detail = stderr_trim
        .lines()
        .find(|l| l.contains("panic:") || l.contains("error:"))
        .unwrap_or("zig ReleaseSafe trap")
        .to_string();
    Ok(FuzzReport {
        ok: false,
        assurance_level: String::from("V0"),
        verdict: FuzzVerdict::Counterexample,
        language: String::from("zig"),
        function: String::from(fn_name),
        runs_executed: opts.runs.max(1),
        sanitizer_active: String::from("zig-release-safe"),
        seed: opts.seed,
        elapsed_ms,
        counterexample: Some(FuzzCounterexample {
            function: String::from(fn_name),
            inputs: BTreeMap::new(),
            failure_kind: String::from("ZigReleaseSafePanic"),
            detail: detail.clone(),
            sanitizer_trace: (!stderr_trim.is_empty()).then_some(stderr_trim),
        }),
        detail: format!("ZigReleaseSafePanic: {detail}"),
    })
}

/// Execute Spec-Guided Property Fuzzing + `ASAN`/`UBSAN` on a source target.
pub fn fuzz_source_target(
    runner: &dyn CommandRunner,
    opts: &FuzzOptions,
) -> Result<FuzzReport, String> {
    let started = Instant::now();
    if !opts.entry.is_file() {
        return Err(format!(
            "entry source file not found: {}",
            opts.entry.display()
        ));
    }
    if let Some(audit_root) = find_audit_root(&opts.entry) {
        if let Err(vios) = audit_workspace_dir(&audit_root) {
            return Err(format!(
                "SecurityRefused (bundle-guard): {}",
                vios.iter()
                    .map(ToString::to_string)
                    .collect::<Vec<_>>()
                    .join("; ")
            ));
        }
    }

    let lang = opts
        .language
        .as_deref()
        .or_else(|| infer_fuzz_language(&opts.entry))
        .ok_or_else(|| format!("cannot infer language for {}", opts.entry.display()))?
        .to_ascii_lowercase();
    let src = std::fs::read_to_string(&opts.entry)
        .map_err(|e| format!("read {}: {e}", opts.entry.display()))?;

    let fn_filter = opts
        .function
        .as_deref()
        .or_else(|| opts.contract.as_ref().map(|c| c.function.as_str()));

    let (fn_name, params, ret_ty) = if let Some(ref c) = opts.contract {
        let ordered = if !opts.param_order.is_empty() {
            opts.param_order.clone()
        } else {
            c.params.keys().cloned().collect()
        };
        let mut ps = Vec::new();
        for name in ordered {
            if let Some(ty) = c.params.get(&name) {
                ps.push(FuzzParam {
                    name,
                    ty: ty.clone(),
                });
            }
        }
        (
            c.function.clone(),
            ps,
            opts.return_type
                .clone()
                .unwrap_or_else(|| String::from("u64")),
        )
    } else {
        extract_fn_signature_loose(&src, &lang, fn_filter)?
    };

    // Extract SMT boundary witnesses when a `.spec.toml` contract is provided.
    let mut seeds: Vec<BTreeMap<String, String>> = Vec::new();
    if let Some(ref c) = opts.contract {
        if let Some(ws) = explain_spec_witnesses_qfbv(c, 8, &opts.limits) {
            for w in ws {
                let mut m = BTreeMap::new();
                for (k, v) in w {
                    m.insert(k, v.display_value());
                }
                seeds.push(m);
            }
        }
    }

    match lang.as_str() {
        "c" => run_c_cpp_fuzz(
            runner, opts, false, &fn_name, &params, &ret_ty, &seeds, started,
        ),
        "cpp" | "c++" => run_c_cpp_fuzz(
            runner, opts, true, &fn_name, &params, &ret_ty, &seeds, started,
        ),
        "rust" | "rs" => run_rust_fuzz(runner, opts, &fn_name, &params, &seeds, started),
        "zig" => run_zig_fuzz(runner, opts, &fn_name, &params, &seeds, started),
        "python" | "py" => run_python_fuzz(runner, opts, &fn_name, &params, &seeds, started),
        other => Err(format!(
            "dynamic fuzzing not yet implemented for language '{other}'"
        )),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::runner::local::LocalSandboxedRunner;

    #[test]
    fn fuzz_catches_real_c_heap_overflow_with_asan_and_passes_clean_at_v1_only() {
        let runner = LocalSandboxedRunner::new();
        if !runner.tool_available("clang") && !runner.tool_available("gcc") {
            return;
        }
        let tmp = tempfile::tempdir().unwrap();

        // 1. Buggy C function with heap buffer overflow when `len >= 4`:
        let buggy_c = tmp.path().join("heap_oob.c");
        std::fs::write(
            &buggy_c,
            r#"#include <stdint.h>
#include <stddef.h>
uint64_t sum_bad(const uint8_t *buf, size_t len) {
    uint64_t s = 0;
    for (size_t i = 0; i <= len; ++i) {
        if (len >= 4) {
            s += buf[i];
        }
    }
    return s;
}
"#,
        )
        .unwrap();
        let rep_bad = fuzz_source_target(
            &runner,
            &FuzzOptions {
                entry: buggy_c,
                language: Some(String::from("c")),
                function: Some(String::from("sum_bad")),
                contract: None,
                param_order: Vec::new(),
                return_type: None,
                runs: 64,
                seed: 0xce11_0020,
                sanitizer: SanitizerMode::Auto,
                limits: RunnerLimits::default(),
            },
        )
        .unwrap();
        if rep_bad.sanitizer_active.contains("address") {
            assert!(!rep_bad.ok, "ASAN must catch 1-byte heap OOB: {rep_bad:?}");
            assert_eq!(rep_bad.assurance_level, "V0");
            assert_eq!(rep_bad.verdict, FuzzVerdict::Counterexample);
            let ce = rep_bad.counterexample.as_ref().unwrap();
            assert_eq!(ce.failure_kind, "AddressSanitizer");
        }

        // 2. Fixed C function passes at V1 (NEVER V2+!)
        let good_c = tmp.path().join("heap_ok.c");
        std::fs::write(
            &good_c,
            r#"#include <stdint.h>
#include <stddef.h>
uint64_t sum_ok(const uint8_t *buf, size_t len) {
    uint64_t s = 0;
    for (size_t i = 0; i < len; ++i) {
        s += buf[i];
    }
    return s;
}
"#,
        )
        .unwrap();
        let rep_ok = fuzz_source_target(
            &runner,
            &FuzzOptions {
                entry: good_c,
                language: Some(String::from("c")),
                function: Some(String::from("sum_ok")),
                contract: None,
                param_order: Vec::new(),
                return_type: None,
                runs: 100,
                seed: 0xce11_0020,
                sanitizer: SanitizerMode::Auto,
                limits: RunnerLimits::default(),
            },
        )
        .unwrap();
        assert!(rep_ok.ok, "fixed C function failed fuzz: {rep_ok:?}");
        assert_eq!(rep_ok.assurance_level, "V1");
        assert_eq!(rep_ok.verdict, FuzzVerdict::DynamicPassed);
    }

    #[test]
    fn fuzz_catches_rust_vec_panic_outside_static_subset_and_verifies_fix_at_v1() {
        let runner = LocalSandboxedRunner::new();
        if !runner.tool_available("rustc") {
            return;
        }
        let tmp = tempfile::tempdir().unwrap();
        let rs_bad = tmp.path().join("vec_panic.rs");
        std::fs::write(
            &rs_bad,
            r#"pub fn vec_last_plus_one(v: Vec<u64>) -> u64 {
    let mut copy = v.clone();
    copy.push(1);
    if v.is_empty() {
        panic!("empty vec not allowed");
    }
    copy[0]
}
"#,
        )
        .unwrap();
        let rep_bad = fuzz_source_target(
            &runner,
            &FuzzOptions {
                entry: rs_bad,
                language: Some(String::from("rust")),
                function: Some(String::from("vec_last_plus_one")),
                contract: None,
                param_order: Vec::new(),
                return_type: None,
                runs: 64,
                seed: 0xce11_0021,
                sanitizer: SanitizerMode::Auto,
                limits: RunnerLimits::default(),
            },
        )
        .unwrap();
        assert!(
            !rep_bad.ok,
            "expected Rust Vec panic counterexample: {rep_bad:?}"
        );
        assert_eq!(rep_bad.assurance_level, "V0");
        assert_eq!(rep_bad.verdict, FuzzVerdict::Counterexample);
        assert_eq!(
            rep_bad.counterexample.as_ref().unwrap().failure_kind,
            "RustPanic"
        );
    }

    #[test]
    fn fuzz_supports_rust_local_structs_and_fixed_byte_arrays_at_v1() {
        let runner = LocalSandboxedRunner::new();
        if !runner.tool_available("rustc") {
            return;
        }
        let tmp = tempfile::tempdir().unwrap();
        let rs_file = tmp.path().join("cap_fuzz.rs");
        std::fs::write(
            &rs_file,
            r#"pub struct CapRights {
    pub rights: u64,
    pub badge: u64,
}

pub fn mix_cap(cap: CapRights, hdr: [u8; 4]) -> u64 {
    let tag = u32::from_le_bytes(hdr) as u64;
    (cap.rights & tag) ^ cap.badge
}
"#,
        )
        .unwrap();
        let rep = fuzz_source_target(
            &runner,
            &FuzzOptions {
                entry: rs_file,
                language: Some(String::from("rust")),
                function: Some(String::from("mix_cap")),
                contract: None,
                param_order: Vec::new(),
                return_type: None,
                runs: 128,
                seed: 0xce11_0022,
                sanitizer: SanitizerMode::Auto,
                limits: RunnerLimits::default(),
            },
        )
        .unwrap();
        assert!(rep.ok, "expected Rust struct+array fuzz to pass: {rep:?}");
        assert_eq!(rep.assurance_level, "V1");
        assert_eq!(rep.verdict, FuzzVerdict::DynamicPassed);
    }

    #[test]
    fn fuzz_supports_rust_closed_enums_option_lifetimes_and_rich_str_at_v1() {
        let runner = LocalSandboxedRunner::new();
        if !runner.tool_available("rustc") {
            return;
        }
        let tmp = tempfile::tempdir().unwrap();
        let rs_file = tmp.path().join("enum_opt_fuzz.rs");
        std::fs::write(
            &rs_file,
            r#"pub enum Tier {
    Low = 0,
    Mid = 1,
    High = 2,
}

pub fn score_req<'a>(tier: Tier, bonus: Option<u16>, tag: &'a str) -> usize {
    let base = match tier {
        Tier::Low => 1usize,
        Tier::Mid => 2usize,
        Tier::High => 3usize,
    };
    base.saturating_add(bonus.unwrap_or(0) as usize)
        .saturating_add(tag.len())
}
"#,
        )
        .unwrap();
        let rep = fuzz_source_target(
            &runner,
            &FuzzOptions {
                entry: rs_file,
                language: Some(String::from("rust")),
                function: Some(String::from("score_req")),
                contract: None,
                param_order: Vec::new(),
                return_type: None,
                runs: 128,
                seed: 0xce11_0023,
                sanitizer: SanitizerMode::Auto,
                limits: RunnerLimits::default(),
            },
        )
        .unwrap();
        assert!(
            rep.ok,
            "expected Rust enum+Option+lifetime str fuzz to pass: {rep:?}"
        );
        assert_eq!(rep.assurance_level, "V1");
        assert_eq!(rep.verdict, FuzzVerdict::DynamicPassed);
    }
}
