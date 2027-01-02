// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Zero-Spec Symbolic Bug Hunter (`cellproof hunt`, `v0.18.0`, `#![forbid(unsafe_code)]`).
//!
//! Automatically walks source files/directories across Rust, Zig, C, C++, Python, and TypeScript
//! without requiring any `.spec.toml` contract and proves absence of panics/UB/overflows/OOB
//! (`VerifiedSafe`, RUP-checked) OR reports concrete crashing counterexample inputs pinned to
//! the exact source line (`BugFound`, 0% false positives via `UnwindInconclusive` /
//! `SkippedUnsupported` separation).

use std::collections::BTreeMap;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::Mutex;
use std::time::Instant;

use cellproof_core::binary::looks_like_binary;
use serde::{Deserialize, Serialize};

use crate::binary_verify::{hunt_binary_bytes, BinaryHuntOptions};
use crate::source_qfbv::{hunt_function_safety_qfbv, inspect_source_functions, HuntSafetyOutcome};

#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub enum FunctionHuntVerdict {
    VerifiedSafe,
    BugFound,
    UnwindInconclusive,
    SkippedUnsupported,
}

#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct BugFinding {
    pub file: String,
    pub line: usize,
    pub function: String,
    pub language: String,
    pub bug_class: String,
    pub message: String,
    pub counterexample_inputs: BTreeMap<String, String>,
}

#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct FunctionHuntReport {
    pub file: String,
    pub function: String,
    pub language: String,
    pub verdict: FunctionHuntVerdict,
    pub elapsed_ms: u64,
    pub detail: String,
    pub finding: Option<BugFinding>,
}

#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct HuntSuiteReport {
    /// `true` iff zero confirmed bugs (`bugs_found == 0`).
    pub ok: bool,
    pub files_scanned: usize,
    pub functions_analyzed: usize,
    pub verified_safe: usize,
    pub bugs_found: usize,
    pub unwind_inconclusive: usize,
    pub skipped_unsupported: usize,
    pub findings: Vec<BugFinding>,
    pub functions: Vec<FunctionHuntReport>,
}

#[derive(Clone, Debug)]
pub struct HuntOptions {
    pub paths: Vec<PathBuf>,
    pub lang_override: Option<String>,
    pub function_filter: Option<String>,
    pub unwind: u32,
    pub timeout_ms: u32,
    pub jobs: Option<usize>,
}

impl Default for HuntOptions {
    fn default() -> Self {
        Self {
            paths: Vec::new(),
            lang_override: None,
            function_filter: None,
            unwind: 16,
            timeout_ms: 8_000,
            jobs: None,
        }
    }
}

pub fn infer_hunt_language(path: &Path) -> Option<&'static str> {
    match path
        .extension()
        .and_then(|e| e.to_str())
        .map(str::to_ascii_lowercase)
        .as_deref()
    {
        Some("rs") => Some("rust"),
        Some("zig") => Some("zig"),
        Some("c") => Some("c"),
        Some("cpp" | "cc" | "cxx") => Some("cpp"),
        Some("py") => Some("python"),
        Some("ts" | "mts" | "cts") => Some("typescript"),
        _ => None,
    }
}

fn should_skip_dir(name: &str) -> bool {
    matches!(
        name,
        ".git"
            | "target"
            | "dist"
            | "node_modules"
            | ".agents"
            | ".cellproof"
            | "zig-cache"
            | "zig-out"
            | ".zig-cache"
            | "__pycache__"
            | ".venv"
            | "venv"
    )
}

fn collect_source_files_recursive(
    path: &Path,
    lang_override: Option<&str>,
    out: &mut Vec<PathBuf>,
) {
    if path.is_file() {
        if lang_override.is_some() || infer_hunt_language(path).is_some() {
            out.push(path.to_path_buf());
        }
        return;
    }
    if !path.is_dir() {
        return;
    }
    let Ok(rd) = std::fs::read_dir(path) else {
        return;
    };
    let mut entries: Vec<PathBuf> = rd.flatten().map(|e| e.path()).collect();
    entries.sort();
    for entry in entries {
        if entry.is_dir() {
            let skip = entry
                .file_name()
                .and_then(|n| n.to_str())
                .is_some_and(should_skip_dir);
            if !skip {
                collect_source_files_recursive(&entry, lang_override, out);
            }
        } else if entry.is_file()
            && (lang_override.is_some() || infer_hunt_language(&entry).is_some())
        {
            out.push(entry);
        }
    }
}

struct HuntWorkItem {
    file: PathBuf,
    file_label: String,
    src_text: String,
    language: String,
    function: String,
}

fn run_single_hunt_item(item: &HuntWorkItem, unwind: u32, timeout_ms: u32) -> FunctionHuntReport {
    let t0 = Instant::now();
    match hunt_function_safety_qfbv(
        &item.file,
        &item.src_text,
        &item.language,
        &item.function,
        unwind,
        timeout_ms,
    ) {
        Ok(HuntSafetyOutcome::VerifiedSafe {
            original_clauses,
            derived_clauses,
        }) => FunctionHuntReport {
            file: item.file_label.clone(),
            function: item.function.clone(),
            language: item.language.clone(),
            verdict: FunctionHuntVerdict::VerifiedSafe,
            elapsed_ms: t0.elapsed().as_millis() as u64,
            detail: format!(
                "proved panic/UB-free across all inputs (rup_checked=true, clauses={original_clauses}, derived={derived_clauses})"
            ),
            finding: None,
        },
        Ok(HuntSafetyOutcome::BugFound {
            line,
            bug_class,
            message,
            inputs,
        }) => {
            let finding = BugFinding {
                file: item.file_label.clone(),
                line,
                function: item.function.clone(),
                language: item.language.clone(),
                bug_class: bug_class.clone(),
                message: message.clone(),
                counterexample_inputs: inputs.clone(),
            };
            FunctionHuntReport {
                file: item.file_label.clone(),
                function: item.function.clone(),
                language: item.language.clone(),
                verdict: FunctionHuntVerdict::BugFound,
                elapsed_ms: t0.elapsed().as_millis() as u64,
                detail: format!("[{bug_class}] {message} at line {line} inputs={inputs:?}"),
                finding: Some(finding),
            }
        }
        Ok(HuntSafetyOutcome::UnwindInconclusive { detail }) => FunctionHuntReport {
            file: item.file_label.clone(),
            function: item.function.clone(),
            language: item.language.clone(),
            verdict: FunctionHuntVerdict::UnwindInconclusive,
            elapsed_ms: t0.elapsed().as_millis() as u64,
            detail,
            finding: None,
        },
        Err(reason) => FunctionHuntReport {
            file: item.file_label.clone(),
            function: item.function.clone(),
            language: item.language.clone(),
            verdict: FunctionHuntVerdict::SkippedUnsupported,
            elapsed_ms: t0.elapsed().as_millis() as u64,
            detail: reason,
            finding: None,
        },
    }
}

/// Run Zero-Spec symbolic safety bug hunting over all source files, directories, or compiled
/// ELF64 / PE32+ / Mach-O 64 binaries in `opts.paths`.
pub fn hunt_source_paths(opts: &HuntOptions) -> Result<HuntSuiteReport, String> {
    if opts.paths.is_empty() {
        return Err(String::from(
            "at least one source file, binary, or directory is required",
        ));
    }
    let mut files = Vec::new();
    let mut binary_files = Vec::new();
    for p in &opts.paths {
        if !p.exists() {
            return Err(format!("path does not exist: {}", p.display()));
        }
        if p.is_file() {
            let force_binary = opts
                .lang_override
                .as_deref()
                .is_some_and(|l| matches!(l.to_ascii_lowercase().as_str(), "binary" | "bin"));
            if force_binary || (opts.lang_override.is_none() && infer_hunt_language(p).is_none()) {
                if let Ok(head) = std::fs::read(p) {
                    if looks_like_binary(&head) {
                        binary_files.push((p.clone(), head));
                        continue;
                    }
                }
            }
        }
        collect_source_files_recursive(p, opts.lang_override.as_deref(), &mut files);
    }
    files.sort();
    files.dedup();

    let mut work_items: Vec<HuntWorkItem> = Vec::new();
    let mut pre_skipped: Vec<FunctionHuntReport> = Vec::new();
    let mut binary_reports: Vec<FunctionHuntReport> = Vec::new();

    for (bin_path, bin_bytes) in &binary_files {
        let label = bin_path.to_string_lossy().replace('\\', "/");
        let b_opts = BinaryHuntOptions {
            function_filter: opts.function_filter.clone(),
            preferred_arch: None,
            unwind: opts.unwind,
            timeout_ms: opts.timeout_ms,
        };
        let rep = hunt_binary_bytes(&label, bin_bytes, &b_opts)?;
        binary_reports.extend(rep.functions);
    }

    for file in &files {
        let Some(lang) = opts
            .lang_override
            .as_deref()
            .or_else(|| infer_hunt_language(file))
        else {
            continue;
        };
        let label = file.to_string_lossy().replace('\\', "/");
        let src_text = std::fs::read_to_string(file)
            .map_err(|e| format!("failed to read {}: {e}", file.display()))?;
        match inspect_source_functions(&src_text, lang) {
            Ok(fns) => {
                // Deduplicate method aliases (`Type::foo` vs `foo`) by preferring qualified name
                let mut seen_short: Vec<String> = Vec::new();
                for f in fns {
                    if let Some(ref filter) = opts.function_filter {
                        if &f.name != filter && !f.name.ends_with(&format!("::{filter}")) {
                            continue;
                        }
                    }
                    if f.name.contains("::") {
                        if let Some((_, short)) = f.name.rsplit_once("::") {
                            seen_short.push(short.to_string());
                        }
                    }
                    work_items.push(HuntWorkItem {
                        file: file.clone(),
                        file_label: label.clone(),
                        src_text: src_text.clone(),
                        language: String::from(lang),
                        function: f.name,
                    });
                }
                work_items.retain(|w| !(w.file_label == label && seen_short.contains(&w.function)));
            }
            Err(reason) => {
                pre_skipped.push(FunctionHuntReport {
                    file: label,
                    function: String::from("<module>"),
                    language: String::from(lang),
                    verdict: FunctionHuntVerdict::SkippedUnsupported,
                    elapsed_ms: 0,
                    detail: reason,
                    finding: None,
                });
            }
        }
    }

    let total_work = work_items.len();
    let workers = opts
        .jobs
        .unwrap_or_else(|| {
            std::thread::available_parallelism()
                .map(|n| n.get().min(8))
                .unwrap_or(4)
        })
        .max(1)
        .min(total_work.max(1));

    let mut reports: Vec<FunctionHuntReport> = if workers > 1 && total_work > 1 {
        let next_idx = AtomicUsize::new(0);
        let slots: Mutex<Vec<Option<FunctionHuntReport>>> = Mutex::new(vec![None; total_work]);
        let items_ref = &work_items;
        let unwind = opts.unwind;
        let timeout_ms = opts.timeout_ms;
        std::thread::scope(|scope| {
            for _ in 0..workers {
                let _ = std::thread::Builder::new()
                    .stack_size(16 * 1024 * 1024)
                    .spawn_scoped(scope, || loop {
                        let idx = next_idx.fetch_add(1, Ordering::Relaxed);
                        if idx >= total_work {
                            break;
                        }
                        let res = run_single_hunt_item(&items_ref[idx], unwind, timeout_ms);
                        slots.lock().unwrap()[idx] = Some(res);
                    });
            }
        });
        slots.into_inner().unwrap().into_iter().flatten().collect()
    } else {
        work_items
            .iter()
            .map(|item| run_single_hunt_item(item, opts.unwind, opts.timeout_ms))
            .collect()
    };

    reports.extend(binary_reports);
    reports.extend(pre_skipped);

    let mut verified_safe = 0usize;
    let mut bugs_found = 0usize;
    let mut unwind_inconclusive = 0usize;
    let mut skipped_unsupported = 0usize;
    let mut findings = Vec::new();

    for r in &reports {
        match r.verdict {
            FunctionHuntVerdict::VerifiedSafe => verified_safe += 1,
            FunctionHuntVerdict::BugFound => {
                bugs_found += 1;
                if let Some(f) = &r.finding {
                    findings.push(f.clone());
                }
            }
            FunctionHuntVerdict::UnwindInconclusive => unwind_inconclusive += 1,
            FunctionHuntVerdict::SkippedUnsupported => skipped_unsupported += 1,
        }
    }

    Ok(HuntSuiteReport {
        ok: bugs_found == 0,
        files_scanned: files.len() + binary_files.len(),
        functions_analyzed: reports.len(),
        verified_safe,
        bugs_found,
        unwind_inconclusive,
        skipped_unsupported,
        findings,
        functions: reports,
    })
}

/// Render a `HuntSuiteReport` as SARIF 2.1.0 JSON for GitHub Code Scanning / IDE ingestion.
pub fn render_hunt_sarif(rep: &HuntSuiteReport) -> String {
    let mut results = Vec::new();
    for f in &rep.findings {
        results.push(serde_json::json!({
            "ruleId": format!("cellproof/hunt/{}", f.bug_class),
            "level": "error",
            "message": {
                "text": format!(
                    "Confirmed bug in `{}` ({}): {} — counterexample inputs={:?}",
                    f.function, f.language, f.message, f.counterexample_inputs
                )
            },
            "locations": [{
                "physicalLocation": {
                    "artifactLocation": { "uri": f.file },
                    "region": { "startLine": f.line.max(1) }
                }
            }]
        }));
    }
    let sarif = serde_json::json!({
        "$schema": "https://json.schemastore.org/sarif-2.1.0.json",
        "version": "2.1.0",
        "runs": [{
            "tool": {
                "driver": {
                    "name": "cellproof-hunt",
                    "version": env!("CARGO_PKG_VERSION"),
                    "informationUri": "https://github.com/dxsl-org/cellproof"
                }
            },
            "results": results
        }]
    });
    serde_json::to_string_pretty(&sarif).unwrap()
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn hunt_finds_bugs_with_exact_lines_proves_safe_fns_and_avoids_false_positives() {
        let tmp = tempfile::tempdir().unwrap();
        let rs_file = tmp.path().join("app.rs");
        std::fs::write(
            &rs_file,
            r#"pub fn safe_saturating(a: u64, b: u64) -> u64 {
    a.saturating_add(b)
}

pub fn buggy_slice_last(s: &[u64]) -> u64 {
    let n = s.len();
    s[n - 1]
}

pub fn buggy_unwrap(x: u64) -> u64 {
    let opt = x.checked_add(10);
    opt.unwrap()
}

pub fn unbounded_safe_loop(n: u64) -> u64 {
    let mut i: u64 = 0;
    while i < n {
        i = i.wrapping_add(1);
    }
    i
}
"#,
        )
        .unwrap();

        let py_file = tmp.path().join("calc.py");
        std::fs::write(
            &py_file,
            r#"def bad_div(a: int, b: int) -> int:
    if a == 42:
        return a // b
    return 0
"#,
        )
        .unwrap();

        let rep = hunt_source_paths(&HuntOptions {
            paths: vec![tmp.path().to_path_buf()],
            lang_override: None,
            function_filter: None,
            unwind: 4,
            timeout_ms: 8_000,
            jobs: Some(2),
        })
        .unwrap();

        assert!(!rep.ok);
        assert_eq!(rep.files_scanned, 2);
        assert!(rep.bugs_found >= 3, "expected >=3 confirmed bugs: {rep:?}");

        let find_fn = |name: &str| {
            rep.functions
                .iter()
                .find(|f| f.function == name)
                .unwrap_or_else(|| panic!("missing function '{name}' in {rep:?}"))
        };

        assert_eq!(
            find_fn("safe_saturating").verdict,
            FunctionHuntVerdict::VerifiedSafe
        );
        assert_eq!(
            find_fn("buggy_slice_last").verdict,
            FunctionHuntVerdict::BugFound
        );
        let slice_bug = find_fn("buggy_slice_last").finding.as_ref().unwrap();
        assert_eq!(
            slice_bug.line, 7,
            "expected line 7 for s[n - 1], got: {slice_bug:?}"
        );
        assert_eq!(
            slice_bug
                .counterexample_inputs
                .get("s.len")
                .map(String::as_str),
            Some("0")
        );

        assert_eq!(
            find_fn("buggy_unwrap").verdict,
            FunctionHuntVerdict::BugFound
        );
        let unwrap_bug = find_fn("buggy_unwrap").finding.as_ref().unwrap();
        assert_eq!(unwrap_bug.bug_class, "UnwrapOnNoneOrErr");
        assert_eq!(unwrap_bug.line, 12);

        // Unbounded loop with wrapping_add has no safety bug within unwind=4 -> MUST NOT report BugFound!
        assert_eq!(
            find_fn("unbounded_safe_loop").verdict,
            FunctionHuntVerdict::UnwindInconclusive
        );

        let py_bug = find_fn("bad_div").finding.as_ref().unwrap();
        assert_eq!(py_bug.bug_class, "DivisionByZero");
        assert_eq!(py_bug.line, 3);
        assert_eq!(
            py_bug.counterexample_inputs.get("b").map(String::as_str),
            Some("0")
        );

        let sarif = render_hunt_sarif(&rep);
        assert!(sarif.contains("cellproof/hunt/UnwrapOnNoneOrErr"));
    }

    #[test]
    fn hunt_self_dogfoods_cellproof_core_with_zero_false_positives() {
        let manifest_dir = PathBuf::from(env!("CARGO_MANIFEST_DIR"));
        let core_src = manifest_dir.parent().unwrap().join("cellproof-core/src");
        assert!(
            core_src.is_dir(),
            "missing cellproof-core/src at {}",
            core_src.display()
        );

        let rep = hunt_source_paths(&HuntOptions {
            paths: vec![core_src],
            lang_override: None,
            function_filter: None,
            unwind: 9,
            timeout_ms: 8_000,
            jobs: Some(4),
        })
        .unwrap();

        assert!(
            rep.ok && rep.bugs_found == 0,
            "self-dogfood found unexpected bugs in cellproof-core: {:?}",
            rep.findings
        );
        assert!(
            !rep.functions.iter().any(|f| f.function == "<module>"),
            "no file in cellproof-core should abort at module lexing"
        );
        assert!(
            rep.verified_safe >= 68,
            "expected >= 68 unique real production functions in cellproof-core proved VerifiedSafe, got {} (analyzed={})",
            rep.verified_safe,
            rep.functions_analyzed
        );
    }
}
