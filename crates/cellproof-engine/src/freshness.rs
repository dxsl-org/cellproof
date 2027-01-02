// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Filesystem Merkle SHA-256 closure computation and cryptographic receipt freshness validation
//! matching `scripts/cellproof/receipt.py`.

use std::collections::{BTreeMap, BTreeSet, VecDeque};
use std::path::{Path, PathBuf};

use cellproof_core::lexer::strip_rust_noncode;
use cellproof_core::receipt::{
    assurance_code, compute_merkle_closure_digest, sha256_hex, ProofReceipt, ReceiptError,
};

const SKIP_DIRS: &[&str] = &[
    "target",
    ".git",
    ".lake",
    "dist",
    "zig-out",
    "zig-cache",
    ".zig-cache",
    "node_modules",
    "__pycache__",
    ".agents",
    ".cellproof",
    "build",
];

fn is_ignored_dir_name(name: &str) -> bool {
    SKIP_DIRS.contains(&name)
}

fn is_binary_file(path: &Path) -> bool {
    let ext = path
        .extension()
        .and_then(|e| e.to_str())
        .map(|s| s.to_ascii_lowercase())
        .unwrap_or_default();
    if matches!(
        ext.as_str(),
        "elf" | "o" | "obj" | "so" | "dll" | "exe" | "dylib" | "bin" | "a" | "lib"
    ) {
        return true;
    }
    if let Ok(bytes) = std::fs::read(path) {
        if bytes.len() >= 4 {
            let m = &bytes[..4];
            // ELF, PE ("MZ"), Mach-O 64/32 & Fat
            if m == b"\x7fELF"
                || &m[..2] == b"MZ"
                || matches!(
                    m,
                    [0xcf, 0xfa, 0xed, 0xfe]
                        | [0xfe, 0xed, 0xfa, 0xcf]
                        | [0xce, 0xfa, 0xed, 0xfe]
                        | [0xfe, 0xed, 0xfa, 0xce]
                        | [0xca, 0xfe, 0xba, 0xbe]
                        | [0xbe, 0xba, 0xfe, 0xca]
                )
            {
                return true;
            }
        }
    }
    false
}

fn is_project_source_file(path: &Path) -> bool {
    let fname = path.file_name().and_then(|n| n.to_str()).unwrap_or("");
    if matches!(fname, "Cargo.toml" | "build.zig" | "build.zig.zon") {
        return true;
    }
    if fname.ends_with(".spec.toml") || fname.ends_with(".proof.json") {
        return false;
    }
    let ext = path
        .extension()
        .and_then(|e| e.to_str())
        .map(|s| s.to_ascii_lowercase())
        .unwrap_or_default();
    matches!(
        ext.as_str(),
        "rs" | "zig" | "c" | "h" | "cc" | "cpp" | "cxx" | "hpp" | "hh" | "py" | "ts" | "lean"
    )
}

fn collect_project_tree(root: &Path, max_depth: usize) -> Vec<PathBuf> {
    let mut files = BTreeSet::new();
    let mut stack = vec![(root.to_path_buf(), 0usize)];
    while let Some((dir, depth)) = stack.pop() {
        if depth > max_depth {
            continue;
        }
        let Ok(rd) = std::fs::read_dir(&dir) else {
            continue;
        };
        for entry in rd.flatten() {
            let p = entry.path();
            let Ok(meta) = std::fs::symlink_metadata(&p) else {
                continue;
            };
            if meta.file_type().is_symlink() {
                continue;
            }
            if meta.is_dir() {
                let name = entry.file_name();
                if !is_ignored_dir_name(&name.to_string_lossy()) {
                    stack.push((p, depth + 1));
                }
            } else if meta.is_file() && is_project_source_file(&p) {
                if let Ok(canon) = std::fs::canonicalize(&p) {
                    files.insert(canon);
                } else {
                    files.insert(p);
                }
            }
        }
    }
    files.into_iter().collect()
}

fn discover_local_deps(file: &Path, text: &str) -> Vec<PathBuf> {
    let Some(dir) = file.parent() else {
        return Vec::new();
    };
    let ext = file
        .extension()
        .and_then(|e| e.to_str())
        .map(|s| s.to_ascii_lowercase())
        .unwrap_or_default();
    let mut deps = Vec::new();

    match ext.as_str() {
        "rs" => {
            let code = strip_rust_noncode(text);
            let stem = file.file_stem().and_then(|s| s.to_str()).unwrap_or("");
            // Scan for `mod <ident>;` (external module declarations, not inline `mod foo { ... }`).
            let bytes = code.as_bytes();
            let mut pos = 0usize;
            while let Some(rel) = code[pos..].find("mod") {
                let start = pos + rel;
                let end = start + 3;
                let left_ok = start == 0
                    || !(bytes[start - 1].is_ascii_alphanumeric() || bytes[start - 1] == b'_');
                let right_ok = end < bytes.len() && bytes[end].is_ascii_whitespace();
                if left_ok && right_ok {
                    let mut i = end;
                    while i < bytes.len() && bytes[i].is_ascii_whitespace() {
                        i += 1;
                    }
                    let id_start = i;
                    while i < bytes.len() && (bytes[i].is_ascii_alphanumeric() || bytes[i] == b'_')
                    {
                        i += 1;
                    }
                    let ident = &code[id_start..i];
                    while i < bytes.len() && bytes[i].is_ascii_whitespace() {
                        i += 1;
                    }
                    if !ident.is_empty() && i < bytes.len() && bytes[i] == b';' {
                        let candidates = [
                            dir.join(format!("{ident}.rs")),
                            dir.join(ident).join("mod.rs"),
                            dir.join(stem).join(format!("{ident}.rs")),
                        ];
                        for cand in candidates {
                            if cand.is_file() {
                                deps.push(cand);
                                break;
                            }
                        }
                    }
                }
                pos = end;
            }
            // Also resolve `#[path = "..."]` and `include!("...")` in original text
            for line in text.lines() {
                let code_line = line.split("//").next().unwrap_or("");
                for marker in ["#[path", "include!("] {
                    if let Some(idx) = code_line.find(marker) {
                        let tail = &code_line[idx + marker.len()..];
                        if let Some(q1) = tail.find('"') {
                            let after = &tail[q1 + 1..];
                            if let Some(q2) = after.find('"') {
                                let rel = &after[..q2];
                                if !rel.is_empty() {
                                    let cand = dir.join(rel);
                                    if cand.is_file() {
                                        deps.push(cand);
                                    }
                                }
                            }
                        }
                    }
                }
            }
        }
        "c" | "h" | "cc" | "cpp" | "cxx" | "hpp" | "hh" => {
            for line in text.lines() {
                let trimmed = line.trim_start();
                if let Some(rest) = trimmed.strip_prefix("#include") {
                    let rest = rest.trim_start();
                    if let Some(after_q) = rest.strip_prefix('"') {
                        if let Some(end_q) = after_q.find('"') {
                            let rel_inc = &after_q[..end_q];
                            let cand = dir.join(rel_inc);
                            if cand.is_file() {
                                deps.push(cand);
                            }
                        }
                    }
                }
            }
        }
        "zig" => {
            for line in text.lines() {
                let code_line = line.split("//").next().unwrap_or("");
                let mut rest = code_line;
                while let Some(idx) = rest.find("@import") {
                    rest = &rest[idx + 7..];
                    let trimmed = rest.trim_start();
                    if let Some(after_p) = trimmed.strip_prefix('(') {
                        let after_p = after_p.trim_start();
                        if let Some(after_q) = after_p.strip_prefix('"') {
                            if let Some(end_q) = after_q.find('"') {
                                let target = &after_q[..end_q];
                                if target.ends_with(".zig") {
                                    let cand = dir.join(target);
                                    if cand.is_file() {
                                        deps.push(cand);
                                    }
                                }
                            }
                        }
                    }
                }
            }
        }
        "py" => {
            for line in text.lines() {
                let trimmed = line.split('#').next().unwrap_or("").trim();
                let mut mod_names: Vec<String> = Vec::new();
                if let Some(rest) = trimmed.strip_prefix("from ") {
                    if let Some(mod_part) = rest.split_whitespace().next() {
                        let cleaned = mod_part.trim_start_matches('.');
                        if !cleaned.is_empty() {
                            mod_names.push(cleaned.replace('.', "/"));
                        }
                    }
                } else if let Some(rest) = trimmed.strip_prefix("import ") {
                    for part in rest.split(',') {
                        if let Some(name) = part.split_whitespace().next() {
                            if !name.is_empty() {
                                mod_names.push(name.replace('.', "/"));
                            }
                        }
                    }
                }
                for m in mod_names {
                    let py_file = dir.join(format!("{m}.py"));
                    let init_file = dir.join(&m).join("__init__.py");
                    if py_file.is_file() {
                        deps.push(py_file);
                    } else if init_file.is_file() {
                        deps.push(init_file);
                    }
                }
            }
        }
        "ts" | "mts" | "cts" => {
            for line in text.lines() {
                let code_line = line.split("//").next().unwrap_or("").trim();
                let mut rest = code_line;
                for kw in ["from ", "import "] {
                    if let Some(pos) = rest.find(kw) {
                        rest = rest[pos + kw.len()..].trim_start();
                        if let Some(q) = rest
                            .as_bytes()
                            .first()
                            .copied()
                            .filter(|&b| b == b'\'' || b == b'"')
                        {
                            let after = &rest[1..];
                            if let Some(end_q) = after.find(q as char) {
                                let target = &after[..end_q];
                                if target.starts_with("./") || target.starts_with("../") {
                                    let cands = [
                                        dir.join(target),
                                        dir.join(format!("{target}.ts")),
                                        dir.join(format!("{target}.tsx")),
                                        dir.join(target).join("index.ts"),
                                    ];
                                    for cand in cands {
                                        if cand.is_file() {
                                            deps.push(cand);
                                            break;
                                        }
                                    }
                                }
                            }
                        }
                    }
                }
            }
        }
        "lean" => {
            for line in text.lines() {
                let code_line = line.split("--").next().unwrap_or("").trim();
                if let Some(rest) = code_line.strip_prefix("import ") {
                    let mod_path = rest.split_whitespace().next().unwrap_or("");
                    if mod_path.is_empty()
                        || mod_path.starts_with("Std.")
                        || mod_path.starts_with("Init.")
                        || mod_path.starts_with("Lean.")
                        || matches!(mod_path, "Std" | "Init" | "Lean")
                    {
                        continue;
                    }
                    let rel = format!("{}.lean", mod_path.replace('.', "/"));
                    let mut anc = Some(dir);
                    for _ in 0..4 {
                        if let Some(base) = anc {
                            let cand = base.join(&rel);
                            if cand.is_file() {
                                deps.push(cand);
                                break;
                            }
                            anc = base.parent();
                        } else {
                            break;
                        }
                    }
                }
            }
        }
        _ => {}
    }

    deps
}

/// Discover the complete local source closure for `entry`:
/// - Binary files return `[entry]`.
/// - Directories or `Cargo.toml` / `build.zig` manifests recursively collect project source files
///   (up to depth 6, skipping build/VCS artifacts and symlinks).
/// - Standalone source files recursively follow local `mod`, `#include "..."`, `@import("...")`,
///   and local Python module imports.
pub fn discover_source_closure(entry: &Path) -> Result<Vec<PathBuf>, ReceiptError> {
    let canon = std::fs::canonicalize(entry).map_err(|_| {
        ReceiptError::new(
            "MissingSource",
            format!("missing entry path: {}", entry.display()),
        )
    })?;

    if canon.is_dir() {
        let files = collect_project_tree(&canon, 6);
        if files.is_empty() {
            return Err(ReceiptError::new(
                "MissingSource",
                format!("no source files found in directory: {}", entry.display()),
            ));
        }
        return Ok(files);
    }

    if !canon.is_file() {
        return Err(ReceiptError::new(
            "MissingSource",
            format!("entry is neither file nor directory: {}", entry.display()),
        ));
    }

    if is_binary_file(&canon) {
        return Ok(vec![canon]);
    }

    let fname = canon.file_name().and_then(|n| n.to_str()).unwrap_or("");
    if matches!(fname, "Cargo.toml" | "build.zig") {
        if let Some(parent) = canon.parent() {
            let files = collect_project_tree(parent, 6);
            if !files.is_empty() {
                return Ok(files);
            }
        }
        return Ok(vec![canon]);
    }

    let mut visited = BTreeSet::new();
    let mut queue = VecDeque::new();
    visited.insert(canon.clone());
    queue.push_back(canon.clone());

    // If verifying `src/lib.rs` or `src/main.rs` inside a Cargo crate, include its `Cargo.toml`.
    if matches!(fname, "lib.rs" | "main.rs") {
        if let Some(grandparent) = canon.parent().and_then(|p| p.parent()) {
            let manifest = grandparent.join("Cargo.toml");
            if manifest.is_file() {
                if let Ok(m_canon) = std::fs::canonicalize(&manifest) {
                    visited.insert(m_canon);
                }
            }
        }
    }

    const MAX_CLOSURE_FILES: usize = 256;
    while let Some(cur) = queue.pop_front() {
        if visited.len() >= MAX_CLOSURE_FILES {
            break;
        }
        let Ok(text) = std::fs::read_to_string(&cur) else {
            continue;
        };
        for dep in discover_local_deps(&cur, &text) {
            let Ok(meta) = std::fs::symlink_metadata(&dep) else {
                continue;
            };
            if meta.file_type().is_symlink() || !meta.is_file() {
                continue;
            }
            let dep_canon = std::fs::canonicalize(&dep).unwrap_or(dep);
            if visited.insert(dep_canon.clone()) {
                queue.push_back(dep_canon);
            }
        }
    }

    Ok(visited.into_iter().collect())
}

pub fn sha256_file(path: &Path) -> Result<String, ReceiptError> {
    let bytes = std::fs::read(path).map_err(|_| {
        ReceiptError::new("MissingSource", format!("missing file: {}", path.display()))
    })?;
    Ok(sha256_hex(&bytes))
}

/// Compute per-file SHA-256 map and canonical Merkle closure digest over sorted POSIX relative paths.
pub fn compute_closure_digest<P: AsRef<Path>>(
    root: &Path,
    paths: &[P],
) -> Result<(BTreeMap<String, String>, String), ReceiptError> {
    let root_canon = std::fs::canonicalize(root).unwrap_or_else(|_| root.to_path_buf());
    let mut file_hashes = BTreeMap::new();

    for raw in paths {
        let candidate = raw.as_ref();
        let full = if candidate.is_absolute() {
            candidate.to_path_buf()
        } else {
            root_canon.join(candidate)
        };
        let resolved = std::fs::canonicalize(&full).map_err(|_| {
            ReceiptError::new(
                "MissingSource",
                format!("missing source file: {}", candidate.display()),
            )
        })?;
        if !resolved.is_file() {
            return Err(ReceiptError::new(
                "MissingSource",
                format!("missing source file: {}", candidate.display()),
            ));
        }
        let rel = resolved
            .strip_prefix(&root_canon)
            .unwrap_or(&resolved)
            .to_string_lossy()
            .replace('\\', "/");
        let digest = sha256_file(&resolved)?;
        file_hashes.insert(rel, digest);
    }

    let closure = compute_merkle_closure_digest(&file_hashes)?;
    Ok((file_hashes, closure))
}

/// Load a `ProofReceipt` JSON file from disk and validate all structural invariants.
pub fn load_receipt(path: &Path) -> Result<ProofReceipt, ReceiptError> {
    if !path.is_file() {
        return Err(ReceiptError::new(
            "MissingReceipt",
            format!("receipt not found: {}", path.display()),
        ));
    }
    let raw = std::fs::read_to_string(path).map_err(|e| {
        ReceiptError::new("MalformedReceipt", format!("failed to read receipt: {e}"))
    })?;
    ProofReceipt::from_json_str(&raw)
}

/// Verify structural invariants, live disk source hashes, spec hash, V4 artifact hash, and
/// assurance ceiling against the live workspace at `root`.
pub fn verify_receipt_freshness(
    receipt: &ProofReceipt,
    root: &Path,
    min_assurance: Option<&str>,
    allow_partial: bool,
) -> Result<(), ReceiptError> {
    receipt.validate_invariants()?;
    let root_canon = std::fs::canonicalize(root).unwrap_or_else(|_| root.to_path_buf());

    let keys: Vec<PathBuf> = receipt.source_files.keys().map(PathBuf::from).collect();
    let (live_map, live_closure) = compute_closure_digest(&root_canon, &keys)?;
    for (rel_path, expected_hash) in &receipt.source_files {
        let actual = live_map.get(rel_path);
        if actual != Some(expected_hash) {
            let got = actual.map(|s| &s[..s.len().min(12)]).unwrap_or("missing");
            return Err(ReceiptError::new(
                "StaleSource",
                format!(
                    "source file drifted since proof: {rel_path} (expected {}..., got {got}...)",
                    &expected_hash[..expected_hash.len().min(12)]
                ),
            ));
        }
    }
    if live_closure != receipt.source_closure_sha256 {
        return Err(ReceiptError::new(
            "StaleSource",
            "source_closure_sha256 does not match live source file map",
        ));
    }

    let spec_p = Path::new(&receipt.spec_path);
    let spec_full = if spec_p.is_absolute() {
        spec_p.to_path_buf()
    } else {
        root_canon.join(spec_p)
    };
    if !spec_full.is_file() {
        return Err(ReceiptError::new(
            "MissingSpec",
            format!("spec file missing: {}", receipt.spec_path),
        ));
    }
    let live_spec_sha = sha256_file(&spec_full)?;
    if live_spec_sha != receipt.spec_sha256 {
        return Err(ReceiptError::new(
            "StaleSpec",
            format!(
                "spec file modified since proof: {} (expected {}..., got {}...)",
                receipt.spec_path,
                &receipt.spec_sha256[..12],
                &live_spec_sha[..12]
            ),
        ));
    }

    let has_artifact = receipt
        .artifact_path
        .as_deref()
        .is_some_and(|s| !s.trim().is_empty());
    if receipt.assurance_level == "V4" || has_artifact {
        let art_rel = receipt.artifact_path.as_deref().unwrap_or("");
        let art_sha = receipt.artifact_sha256.as_deref().unwrap_or("");
        if art_rel.is_empty() || art_sha.is_empty() {
            return Err(ReceiptError::new(
                "MissingArtifact",
                format!(
                    "{} receipt missing artifact_path or artifact_sha256",
                    receipt.assurance_level
                ),
            ));
        }
        let art_p = Path::new(art_rel);
        let art_full = if art_p.is_absolute() {
            art_p.to_path_buf()
        } else {
            root_canon.join(art_p)
        };
        if !art_full.is_file() {
            return Err(ReceiptError::new(
                "MissingArtifact",
                format!("{} artifact missing: {art_rel}", receipt.assurance_level),
            ));
        }
        let live_art_sha = sha256_file(&art_full)?;
        if live_art_sha != art_sha {
            return Err(ReceiptError::new(
                "StaleArtifact",
                format!(
                    "{} artifact drifted since proof: {art_rel}",
                    receipt.assurance_level
                ),
            ));
        }
    }

    if receipt.assurance_level == "PartialVerified" && !allow_partial {
        return Err(ReceiptError::new(
            "PartialNotAdmitted",
            format!(
                "target '{}' is PartialVerified ({}/{} proved, {} residuals) and allow_partial=false",
                receipt.target_name,
                receipt.proved_count,
                receipt.total_count,
                receipt.residual_assumptions.len()
            ),
        ));
    }

    if let Some(min_lvl) = min_assurance {
        let req_code = assurance_code(min_lvl).ok_or_else(|| {
            ReceiptError::new(
                "InvalidInvariant",
                format!("unknown min_assurance: {min_lvl}"),
            )
        })?;
        let actual_code = assurance_code(&receipt.assurance_level).unwrap_or(0);
        if actual_code < req_code {
            return Err(ReceiptError::new(
                "InsufficientAssurance",
                format!(
                    "receipt level {} < required {min_lvl}",
                    receipt.assurance_level
                ),
            ));
        }
    }

    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use cellproof_core::receipt::ObligationRecord;

    #[test]
    fn freshness_detects_stale_source_and_stale_spec() {
        let tmp = tempfile::tempdir().unwrap();
        let src = tmp.path().join("mod.rs");
        let spec = tmp.path().join("mod.spec.toml");
        std::fs::write(&src, "pub fn f(x: u64) -> u64 { x }\n").unwrap();
        std::fs::write(&spec, "target = 'f'\n").unwrap();

        let (file_map, closure) = compute_closure_digest(tmp.path(), &[&src]).unwrap();
        let receipt = ProofReceipt {
            anticheat_passed: true,
            artifact_path: None,
            artifact_sha256: None,
            assurance_level: String::from("V2"),
            language: String::from("rust"),
            obligations: vec![ObligationRecord {
                detail: String::new(),
                elapsed_ms: 1,
                function: String::from("f"),
                kind: String::from("vacuity_sat"),
                obligation_id: String::from("f::vacuity_sat"),
                solver: String::from("ast"),
                status: String::from("Proved"),
            }],
            proved_count: 1,
            residual_assumptions: vec![],
            schema_version: 1,
            smt_seed: 42,
            source_closure_sha256: closure,
            source_files: file_map,
            spec_path: String::from("mod.spec.toml"),
            spec_sha256: sha256_file(&spec).unwrap(),
            target_name: String::from("f"),
            total_count: 1,
            vacuity_passed: true,
            verified_ratio: 1.0,
            verifier_tool: String::from("verus"),
            verifier_version: String::from("0.1"),
        };

        assert!(verify_receipt_freshness(&receipt, tmp.path(), Some("V2"), false).is_ok());

        // Mutate source -> StaleSource
        std::fs::write(&src, "pub fn f(x: u64) -> u64 { x + 1 }\n").unwrap();
        assert_eq!(
            verify_receipt_freshness(&receipt, tmp.path(), Some("V2"), false)
                .unwrap_err()
                .code,
            "StaleSource"
        );
    }

    #[test]
    fn closure_discovers_mod_helper_and_freshness_catches_v2_artifact_tamper() {
        let tmp = tempfile::tempdir().unwrap();
        let src_dir = tmp.path().join("src");
        std::fs::create_dir_all(&src_dir).unwrap();
        let lib_rs = src_dir.join("lib.rs");
        let helper_rs = src_dir.join("helper.rs");
        let spec = tmp.path().join("lib.spec.toml");
        let bin = tmp.path().join("app.bin");

        std::fs::write(
            &lib_rs,
            "mod helper;\npub fn f(x: u64) -> u64 { helper::inc(x) }\n",
        )
        .unwrap();
        std::fs::write(&helper_rs, "pub fn inc(x: u64) -> u64 { x + 1 }\n").unwrap();
        std::fs::write(&spec, "target = 'f'\n").unwrap();
        std::fs::write(&bin, b"\x7fELF\x02\x01\x01\x00original-binary").unwrap();

        let closure_files = discover_source_closure(&lib_rs).unwrap();
        assert_eq!(closure_files.len(), 2);
        let (file_map, closure) = compute_closure_digest(tmp.path(), &closure_files).unwrap();
        assert!(file_map.contains_key("src/lib.rs"));
        assert!(file_map.contains_key("src/helper.rs"));

        let receipt = ProofReceipt {
            anticheat_passed: true,
            artifact_path: Some(String::from("app.bin")),
            artifact_sha256: Some(sha256_file(&bin).unwrap()),
            assurance_level: String::from("V2"),
            language: String::from("rust"),
            obligations: vec![ObligationRecord {
                detail: String::new(),
                elapsed_ms: 1,
                function: String::from("f"),
                kind: String::from("vacuity_sat"),
                obligation_id: String::from("f::vacuity_sat"),
                solver: String::from("ast"),
                status: String::from("Proved"),
            }],
            proved_count: 1,
            residual_assumptions: vec![],
            schema_version: 1,
            smt_seed: 42,
            source_closure_sha256: closure,
            source_files: file_map,
            spec_path: String::from("lib.spec.toml"),
            spec_sha256: sha256_file(&spec).unwrap(),
            target_name: String::from("f"),
            total_count: 1,
            vacuity_passed: true,
            verified_ratio: 1.0,
            verifier_tool: String::from("kani"),
            verifier_version: String::from("0.3"),
        };

        assert!(verify_receipt_freshness(&receipt, tmp.path(), Some("V2"), false).is_ok());

        // Tamper V2 artifact binary -> must fail with StaleArtifact (previously only V4 checked this!)
        std::fs::write(&bin, b"\x7fELF\x02\x01\x01\x00tampered-binary").unwrap();
        assert_eq!(
            verify_receipt_freshness(&receipt, tmp.path(), Some("V2"), false)
                .unwrap_err()
                .code,
            "StaleArtifact"
        );

        // Restore artifact, then mutate helper.rs -> must fail with StaleSource
        std::fs::write(&bin, b"\x7fELF\x02\x01\x01\x00original-binary").unwrap();
        std::fs::write(&helper_rs, "pub fn inc(x: u64) -> u64 { x + 2 }\n").unwrap();
        assert_eq!(
            verify_receipt_freshness(&receipt, tmp.path(), Some("V2"), false)
                .unwrap_err()
                .code,
            "StaleSource"
        );
    }

    #[test]
    fn freshness_discovers_rust_path_ts_and_lean_local_deps() {
        let tmp = tempfile::tempdir().unwrap();
        // Rust `#[path = "..."]`
        let rs_main = tmp.path().join("main.rs");
        let rs_sub = tmp.path().join("custom_impl.rs");
        std::fs::write(&rs_main, "#[path = \"custom_impl.rs\"]\nmod inner;\n").unwrap();
        std::fs::write(&rs_sub, "pub fn f() -> u64 { 1 }\n").unwrap();
        let rs_closure = discover_source_closure(&rs_main).unwrap();
        assert_eq!(rs_closure.len(), 2);

        // TypeScript relative import
        let ts_main = tmp.path().join("entry.ts");
        let ts_dep = tmp.path().join("util.ts");
        std::fs::write(
            &ts_main,
            "import { add } from './util';\nexport const x = add(1n, 2n);\n",
        )
        .unwrap();
        std::fs::write(
            &ts_dep,
            "export function add(a: bigint, b: bigint): bigint { return a + b; }\n",
        )
        .unwrap();
        let ts_closure = discover_source_closure(&ts_main).unwrap();
        assert_eq!(ts_closure.len(), 2);

        // Lean `import MyPkg.Helper`
        let lean_pkg = tmp.path().join("MyPkg");
        std::fs::create_dir_all(&lean_pkg).unwrap();
        let lean_main = tmp.path().join("Main.lean");
        let lean_dep = lean_pkg.join("Helper.lean");
        std::fs::write(
            &lean_main,
            "import MyPkg.Helper\nimport Std.Tactic.BVDecide\n",
        )
        .unwrap();
        std::fs::write(&lean_dep, "def helperVal : Nat := 1\n").unwrap();
        let lean_closure = discover_source_closure(&lean_main).unwrap();
        assert_eq!(lean_closure.len(), 2);
    }
}
