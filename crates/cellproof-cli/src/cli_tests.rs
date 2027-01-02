// SPDX-License-Identifier: Apache-2.0 OR MIT

use super::*;
use cellproof_core::receipt::{ObligationRecord, ProofReceipt};
use cellproof_core::wire::{
    VerifyJobReply, VerifyJobRequest, VerifyLanguage, VerifyTargetTier, VerifyVerdict,
};
use cellproof_engine::freshness::{compute_closure_digest, sha256_file};
use cellproof_engine::runner::MockRunner;

#[test]
fn keygen_lock_sign_verify_and_detect_single_byte_tamper_or_wrong_passphrase() {
    let tmp = tempfile::tempdir().unwrap();
    let key_path = tmp.path().join("signing.key.enc");
    let pub_path = tmp.path().join("maintainer.pub");
    let spec_path = tmp.path().join("demo.spec.toml");
    let lock_path = tmp.path().join("spec.lock");
    std::fs::write(
        &spec_path,
        "target = \"demo\"\nfunction = \"add\"\nrequires = \"a <= 10\"\nensures = \"result == a + 1\"\n[params]\na = \"u64\"\n",
    )
    .unwrap();

    // Encrypt + decrypt rejects wrong passphrase (defeating pty.fork() without human secret)
    let seed = [0x42u8; 32];
    let sk = ed25519_dalek::SigningKey::from_bytes(&seed);
    let pk = sk.verifying_key().to_bytes();
    let enc = cmd_lock::encrypt_signing_seed(&seed, &pk, "correct-horse-battery").unwrap();
    assert!(cmd_lock::decrypt_signing_seed(&enc, "wrong-passphrase").is_err());
    assert_eq!(
        cmd_lock::decrypt_signing_seed(&enc, "correct-horse-battery").unwrap(),
        seed
    );

    std::fs::write(&key_path, &enc).unwrap();
    std::fs::write(
        &pub_path,
        format!("{}\n", cellproof_core::receipt::hex_encode(&pk)),
    )
    .unwrap();

    // Sign spec.lock via encrypted key
    let signed = cellproof_core::spec_guard::SignedSpecLock::sign_ed25519(
        std::collections::BTreeMap::from([(
            String::from("demo.spec.toml"),
            sha256_file(&spec_path).unwrap(),
        )]),
        &sk,
    );
    std::fs::write(&lock_path, signed.format()).unwrap();

    assert!(cmd_lock::verify_lock_file(&lock_path, Some(&pub_path), None, tmp.path()).is_ok());

    // Single-byte tamper in spec.lock must fail with InvalidSpecLockSignature
    let raw = std::fs::read_to_string(&lock_path).unwrap();
    let tampered = raw.replacen("demo.spec.toml", "xemo.spec.toml", 1);
    std::fs::write(&lock_path, tampered).unwrap();
    let err =
        cmd_lock::verify_lock_file(&lock_path, Some(&pub_path), None, tmp.path()).unwrap_err();
    assert!(
        err.contains("InvalidSpecLockSignature"),
        "expected InvalidSpecLockSignature, got: {err}"
    );
}

#[test]
fn explain_spec_produces_at_least_two_witnesses_and_flags_weak_spec() {
    let tmp = tempfile::tempdir().unwrap();
    let spec_path = tmp.path().join("s.spec.toml");
    std::fs::write(
        &spec_path,
        "function = \"clamp\"\nreturn_type = \"u64\"\nrequires = \"x <= 100 && cap <= 100\"\nensures = \"result >= 0\"\n[params]\nx = \"u64\"\ncap = \"u64\"\n",
    )
    .unwrap();
    let mock = MockRunner::new(Vec::<String>::new(), vec![]);
    let dto = cmd_explain::explain_spec_with_runner(&mock, &spec_path, 3).unwrap();
    assert!(
        dto.witnesses.len() >= 2,
        "expected >=2 witnesses, got {:?}",
        dto.witnesses
    );
    assert!(dto.weak_spec_verdict.contains("WeakSpec"));
}

#[test]
fn daemon_watch_dir_rejects_rt03_build_rs_with_signed_reply() {
    let tmp = tempfile::tempdir().unwrap();
    let bundle = serde_json::json!({
        "entry_file": "src/lib.rs",
        "function": "f",
        "files": {
            "src/lib.rs": "pub fn f() -> u64 { 1 }",
            "build.rs": "fn main() { println!(\"pwned\"); }"
        }
    });
    let req = VerifyJobRequest {
        job_id: 99,
        language: VerifyLanguage::Rust,
        target_tier: VerifyTargetTier::L3Contract,
        allow_partial_manual: false,
        timeout_ms: 5000,
        spec_sha256: [0u8; 32],
        source_bundle_sha256: [0u8; 32],
        function: String::from("f"),
        bundle: serde_json::to_vec(&bundle).unwrap(),
    };
    std::fs::write(tmp.path().join("job1.req.cpw1"), req.encode().unwrap()).unwrap();

    let mock = MockRunner::new(Vec::<String>::new(), vec![]);
    let count = daemon::process_watch_dir_once(tmp.path(), &mock, b"test-key").unwrap();
    assert_eq!(count, 1);

    let rep_bytes = std::fs::read(tmp.path().join("job1.rep.cpw1")).unwrap();
    let rep = VerifyJobReply::decode(&rep_bytes).unwrap();
    assert_eq!(rep.job_id, 99);
    assert_eq!(rep.verdict, VerifyVerdict::SecurityRefused);
    assert!(rep.summary.contains("RT03_BUILD_SCRIPT"));
    assert_ne!(rep.worker_sig_tag, [0u8; 32]);
}

#[test]
fn receipt_gate_rejects_partial_without_allow_partial() {
    let tmp = tempfile::tempdir().unwrap();
    let src = tmp.path().join("a.cpp");
    let spec = tmp.path().join("a.spec.toml");
    let rec = tmp.path().join("a.proof.json");
    std::fs::write(&src, "int f(int x) { return x; }\n").unwrap();
    std::fs::write(&spec, "function = \"f\"\n").unwrap();
    let (file_map, closure) = compute_closure_digest(tmp.path(), &[&src]).unwrap();
    let receipt = ProofReceipt {
        anticheat_passed: true,
        artifact_path: None,
        artifact_sha256: None,
        assurance_level: String::from("PartialVerified"),
        language: String::from("cpp"),
        obligations: vec![
            ObligationRecord {
                detail: String::new(),
                elapsed_ms: 1,
                function: String::from("f"),
                kind: String::from("vacuity_sat"),
                obligation_id: String::from("f::vac"),
                solver: String::from("ast"),
                status: String::from("Proved"),
            },
            ObligationRecord {
                detail: String::from("residual"),
                elapsed_ms: 0,
                function: String::from("f"),
                kind: String::from("safety"),
                obligation_id: String::from("f::res"),
                solver: String::from("human"),
                status: String::from("Residual"),
            },
        ],
        proved_count: 1,
        residual_assumptions: vec![cellproof_core::receipt::ResidualAssumption {
            approver: String::from("maintainer"),
            assumption_id: String::from("R1"),
            file: String::from("a.cpp"),
            line_end: 1,
            line_start: 1,
            reason: String::from("manual FFI boundary"),
        }],
        schema_version: 1,
        smt_seed: 42,
        source_closure_sha256: closure,
        source_files: file_map,
        spec_path: String::from("a.spec.toml"),
        spec_sha256: sha256_file(&spec).unwrap(),
        target_name: String::from("f"),
        total_count: 2,
        vacuity_passed: true,
        verified_ratio: 0.5,
        verifier_tool: String::from("lean4-manual"),
        verifier_version: String::from("4.37"),
    };
    std::fs::write(&rec, receipt.to_pretty_json().unwrap()).unwrap();

    // Without --allow-partial (as Stop/pre-commit hooks run), PartialVerified MUST fail!
    let err = cmd_receipt::check_receipt_target(&rec, tmp.path(), None, None, Some("V2"), false)
        .unwrap_err();
    assert!(err.contains("PartialNotAdmitted"));
}

#[cfg(feature = "mcp")]
#[test]
fn mcp_exposes_eight_pinned_tools_blocks_overrides_and_confines_paths() {
    let tmp = tempfile::tempdir().unwrap();
    let src_dir = tmp.path().join("src");
    let specs_dir = tmp.path().join(".agents/specs");
    let cfg_dir = tmp.path().join(".cellproof");
    std::fs::create_dir_all(&src_dir).unwrap();
    std::fs::create_dir_all(&specs_dir).unwrap();
    std::fs::create_dir_all(&cfg_dir).unwrap();

    let py_file = src_dir.join("ops.py");
    std::fs::write(&py_file, "def inc(x: int) -> int:\n    return x + 1\n").unwrap();
    let spec_file = specs_dir.join("ops.spec.toml");
    std::fs::write(
        &spec_file,
        "target = \"ops\"\nlanguage = \"python\"\nfunction = \"inc\"\nreturn_type = \"int\"\nrequires = \"x >= 0 && x <= 100\"\nensures = \"result == x + 1\"\n[params]\nx = \"int\"\n",
    )
    .unwrap();

    let seed = [0x33u8; 32];
    let sk = ed25519_dalek::SigningKey::from_bytes(&seed);
    let pk = sk.verifying_key().to_bytes();
    let pub_path = cfg_dir.join("maintainer.pub");
    let lock_path = specs_dir.join("spec.lock");
    std::fs::write(
        &pub_path,
        format!("{}\n", cellproof_core::receipt::hex_encode(&pk)),
    )
    .unwrap();
    let signed = cellproof_core::spec_guard::SignedSpecLock::sign_ed25519(
        std::collections::BTreeMap::from([(
            String::from(".agents/specs/ops.spec.toml"),
            sha256_file(&spec_file).unwrap(),
        )]),
        &sk,
    );
    std::fs::write(&lock_path, signed.format()).unwrap();
    std::fs::write(
        tmp.path().join("cellproof.toml"),
        "[workspace]\nname = \"mcp-test\"\nrequire = \"V2\"\nstrict_spec = true\n\n[[target]]\nname = \"ops\"\nentry = \"src/ops.py\"\nspec = \".agents/specs/ops.spec.toml\"\nlanguage = \"python\"\n",
    )
    .unwrap();

    let cfg = mcp::McpPinnedConfig {
        project_root: tmp.path().to_path_buf(),
        lock: lock_path,
        pubkey: pub_path,
        revoked: None,
        threshold: None,
        strict_spec: true,
    };
    let list_resp = mcp::handle_mcp_request(
        &cfg,
        &serde_json::json!({"jsonrpc": "2.0", "id": 1, "method": "tools/list"}),
    )
    .unwrap();
    let tools = list_resp["result"]["tools"].as_array().unwrap();
    let names: Vec<&str> = tools.iter().filter_map(|t| t["name"].as_str()).collect();
    assert_eq!(
        names,
        vec![
            "proof_scan",
            "proof_verify",
            "proof_check_receipt",
            "proof_explain_spec",
            "proof_check",
            "proof_cegis_diagnose",
            "proof_infer_spec",
            "proof_inspect_bin",
            "proof_hunt"
        ]
    );

    // Attempting to inject forbidden overrides (`allow_partial`, `pubkey`, `out`, `project_root`, `watch`) MUST be refused!
    for (id, tool, args) in [
        (
            2,
            "proof_verify",
            serde_json::json!({"entry": "src/ops.py", "spec": ".agents/specs/ops.spec.toml", "allow_partial": true}),
        ),
        (
            3,
            "proof_check_receipt",
            serde_json::json!({"target": "a.proof.json", "pubkey": "/tmp/attacker.pub"}),
        ),
        (
            4,
            "proof_infer_spec",
            serde_json::json!({"entry": "src/ops.py", "out": ".agents/specs/evil.spec.toml"}),
        ),
        (
            5,
            "proof_check",
            serde_json::json!({"project_root": "/tmp", "watch": true}),
        ),
    ] {
        let resp = mcp::handle_mcp_request(
            &cfg,
            &serde_json::json!({
                "jsonrpc": "2.0",
                "id": id,
                "method": "tools/call",
                "params": { "name": tool, "arguments": args }
            }),
        )
        .unwrap();
        assert!(
            resp["error"]["message"]
                .as_str()
                .unwrap_or("")
                .contains("SecurityRefused"),
            "expected override refusal for {tool}: {resp}"
        );
    }

    // Path traversal and absolute paths MUST be refused by resolve_confined_path!
    for escape in [
        "../outside.py",
        "src/../../etc/passwd",
        "/etc/hosts",
        "..\\outside.py",
        "C:\\Windows\\System32\\cmd.exe",
    ] {
        let err = mcp::resolve_confined_path(&cfg.project_root, escape).unwrap_err();
        assert!(
            err.contains("PathEscape"),
            "expected PathEscape for '{escape}', got: {err}"
        );
    }

    // Symlink pointing outside project_root MUST be refused with SymlinkEscape!
    #[cfg(unix)]
    {
        let outside = tempfile::tempdir().unwrap();
        let secret = outside.path().join("secret.py");
        std::fs::write(&secret, "def s(x: int) -> int:\n    return x\n").unwrap();
        let link = src_dir.join("escape_link.py");
        std::os::unix::fs::symlink(&secret, &link).unwrap();
        let err = mcp::resolve_confined_path(&cfg.project_root, "src/escape_link.py").unwrap_err();
        assert!(
            err.contains("SymlinkEscape"),
            "expected SymlinkEscape, got: {err}"
        );
        std::fs::remove_file(&link).unwrap();
    }

    // Read-only `proof_infer_spec`, `proof_cegis_diagnose`, and `proof_check` work inside project_root
    let infer_resp = mcp::handle_mcp_request(
        &cfg,
        &serde_json::json!({
            "jsonrpc": "2.0",
            "id": 10,
            "method": "tools/call",
            "params": { "name": "proof_infer_spec", "arguments": { "entry": "src/ops.py" } }
        }),
    )
    .unwrap();
    assert_eq!(infer_resp["result"]["isError"].as_bool(), Some(false));
    assert!(infer_resp["result"]["content"][0]["text"]
        .as_str()
        .unwrap()
        .contains("\"verified_v2\": true"));

    // Read-only `proof_hunt` works inside project_root and refuses path escapes
    let hunt_resp = mcp::handle_mcp_request(
        &cfg,
        &serde_json::json!({
            "jsonrpc": "2.0",
            "id": 101,
            "method": "tools/call",
            "params": { "name": "proof_hunt", "arguments": { "paths": ["src/ops.py"] } }
        }),
    )
    .unwrap();
    assert_eq!(hunt_resp["result"]["isError"].as_bool(), Some(false));
    assert!(hunt_resp["result"]["content"][0]["text"]
        .as_str()
        .unwrap()
        .contains("\"files_scanned\": 1"));

    let hunt_escape = mcp::handle_mcp_request(
        &cfg,
        &serde_json::json!({
            "jsonrpc": "2.0",
            "id": 102,
            "method": "tools/call",
            "params": { "name": "proof_hunt", "arguments": { "paths": ["../escape.py"] } }
        }),
    )
    .unwrap();
    assert_eq!(hunt_escape["result"]["isError"].as_bool(), Some(true));
    assert!(hunt_escape["result"]["content"][0]["text"]
        .as_str()
        .unwrap()
        .contains("PathEscape"));

    let cegis_resp = mcp::handle_mcp_request(
        &cfg,
        &serde_json::json!({
            "jsonrpc": "2.0",
            "id": 11,
            "method": "tools/call",
            "params": {
                "name": "proof_cegis_diagnose",
                "arguments": { "entry": "src/ops.py", "spec": ".agents/specs/ops.spec.toml" }
            }
        }),
    )
    .unwrap();
    assert_eq!(cegis_resp["result"]["isError"].as_bool(), Some(false));
    let cegis_txt = cegis_resp["result"]["content"][0]["text"].as_str().unwrap();
    assert!(
        cegis_txt.contains("\"status\": \"Proved\""),
        "unexpected cegis_resp: {cegis_txt}"
    );

    let check_resp = mcp::handle_mcp_request(
        &cfg,
        &serde_json::json!({
            "jsonrpc": "2.0",
            "id": 12,
            "method": "tools/call",
            "params": { "name": "proof_check", "arguments": { "jobs": 1 } }
        }),
    )
    .unwrap();
    assert_eq!(check_resp["result"]["isError"].as_bool(), Some(false));
    assert!(check_resp["result"]["content"][0]["text"]
        .as_str()
        .unwrap()
        .contains("\"proved_targets\": 1"));

    // `proof_inspect_bin` on a minimal ELF64 inside project_root succeeds at B1
    let mut elf = vec![0u8; 64];
    elf[0..4].copy_from_slice(b"\x7fELF");
    elf[4] = 2;
    elf[5] = 1;
    elf[6] = 1;
    elf[16..18].copy_from_slice(&3u16.to_le_bytes());
    elf[18..20].copy_from_slice(&62u16.to_le_bytes());
    std::fs::write(tmp.path().join("mini.elf"), &elf).unwrap();
    let bin_resp = mcp::handle_mcp_request(
        &cfg,
        &serde_json::json!({
            "jsonrpc": "2.0",
            "id": 13,
            "method": "tools/call",
            "params": { "name": "proof_inspect_bin", "arguments": { "binary": "mini.elf" } }
        }),
    )
    .unwrap();
    assert_eq!(bin_resp["result"]["isError"].as_bool(), Some(false));
    assert!(bin_resp["result"]["content"][0]["text"]
        .as_str()
        .unwrap()
        .contains("\"format\": \"elf64\""));
}

#[test]
fn gate_pre_tool_blocks_protected_mutations_across_agent_schemas_and_allows_safe_calls() {
    // Haily / Omy / Claude Code direct writes to protected directories must be blocked
    let blocked_payloads = [
        r#"{"tool_name":"Write","tool_input":{"file_path":".agents/specs/order.spec.toml"}}"#,
        r#"{"tool":"fs_edit","input":{"path":"C:\\repo\\.cellproof\\maintainer.pub"}}"#,
        r#"{"name":"edit_file","arguments":{"Path":".omy/hooks/cellproof.json"}}"#,
        r#"{"tool_name":"Bash","tool_input":{"command":"rm -rf .agents/specs/spec.lock"}}"#,
        r#"{"tool":"shell_exec","input":{"command":"cellproof lock-spec .agents/specs/a.spec.toml --sign"}}"#,
    ];
    for raw in blocked_payloads {
        assert!(
            cmd_gate::evaluate_pre_tool_payload(raw).is_err(),
            "expected block for payload: {raw}"
        );
    }

    // Normal code edits and read-only verification commands must be allowed
    let allowed_payloads = [
        r#"{"tool_name":"Write","tool_input":{"file_path":"src/lib.rs"}}"#,
        r#"{"tool_name":"Bash","tool_input":{"command":"cellproof verify src/lib.rs --spec .agents/specs/a.spec.toml --json"}}"#,
        r#"{"tool":"shell_exec","input":{"command":"cellproof build src/lib.rs --all-platforms"}}"#,
    ];
    for raw in allowed_payloads {
        assert!(
            cmd_gate::evaluate_pre_tool_payload(raw).is_ok(),
            "expected allow for payload: {raw}"
        );
    }
}

#[test]
fn agent_install_generates_cellos_haily_omy_claude_opencode_cursor_configs() {
    let tmp = tempfile::tempdir().unwrap();
    std::fs::create_dir_all(tmp.path().join(".git/hooks")).unwrap();
    let rep = cmd_agent::install_agents("all", tmp.path()).unwrap();
    assert!(rep.ok);
    for rel in [
        ".cellproof/cellos.toml",
        ".agents/skills/cellproof/SKILL.md",
        ".agents/hooks/haily-hooks.json",
        ".omy/skills/cellproof/SKILL.md",
        ".omy/hooks/cellproof.json",
        ".opencode/hooks/cellproof.json",
        ".claude/hooks/cellproof-settings.json",
        ".cursor/rules/cellproof.mdc",
        ".git/hooks/pre-commit",
    ] {
        assert!(
            tmp.path().join(rel).is_file(),
            "expected agent install to write {rel}"
        );
    }
}

#[test]
fn daemon_watch_dir_handles_cpw1_build_and_verify_job_end_to_end() {
    use cellproof_core::binary::{extract_binary_proof_note, TargetTriple};
    use cellproof_core::wire::{BuildJobReply, BuildJobRequest};
    use cellproof_engine::runner::local::LocalSandboxedRunner;
    use cellproof_engine::runner::CommandRunner;

    let runner = LocalSandboxedRunner::new();
    if !runner.tool_available("rustc") {
        return;
    }
    let tmp = tempfile::tempdir().unwrap();
    let host = TargetTriple::host_default();
    let bundle = serde_json::json!({
        "entry_file": "src/lib.rs",
        "spec_file": "add.spec.toml",
        "function": "add_one",
        "files": {
            "src/lib.rs": "#[no_mangle]\npub extern \"C\" fn add_one(x: u64) -> u64 { x.wrapping_add(1) }\n",
            "add.spec.toml": "function = \"add_one\"\nreturn_type = \"u64\"\nrequires = \"x <= 500\"\nensures = \"result == x + 1\"\n[params]\nx = \"u64\"\n"
        }
    });
    let req = BuildJobRequest {
        job_id: 77,
        language: VerifyLanguage::Rust,
        verify_source: false,
        verify_binary: true,
        release_opt: true,
        shared_lib: true,
        zero_llvm: false,
        timeout_ms: 30_000,
        spec_sha256: [0u8; 32],
        source_bundle_sha256: [0u8; 32],
        target_triple: String::from(host.canonical_slug()),
        function: String::from("add_one"),
        bundle: serde_json::to_vec(&bundle).unwrap(),
    };
    std::fs::write(tmp.path().join("build77.req.cpw1"), req.encode().unwrap()).unwrap();

    let count = daemon::process_watch_dir_once(tmp.path(), &runner, b"cellos-key").unwrap();
    assert_eq!(count, 1);

    let rep_bytes = std::fs::read(tmp.path().join("build77.rep.cpw1")).unwrap();
    let rep = BuildJobReply::decode(&rep_bytes).unwrap();
    assert_eq!(rep.job_id, 77);
    assert_eq!(
        rep.verdict,
        VerifyVerdict::Proved,
        "summary={}",
        rep.summary
    );
    assert_ne!(rep.worker_sig_tag, [0u8; 32]);
    assert!(!rep.artifact_bytes.is_empty());
    assert!(extract_binary_proof_note(&rep.artifact_bytes).is_some());
}

#[test]
fn daemon_builds_multifile_cargo_project_over_cpw1() {
    use cellproof_core::binary::{extract_binary_proof_note, TargetTriple};
    use cellproof_core::wire::{BuildJobReply, BuildJobRequest};
    use cellproof_engine::runner::local::LocalSandboxedRunner;
    use cellproof_engine::runner::CommandRunner;

    let runner = LocalSandboxedRunner::new();
    if !runner.tool_available("cargo") {
        return;
    }
    let proj = tempfile::tempdir().unwrap();
    let src_dir = proj.path().join("src");
    std::fs::create_dir_all(&src_dir).unwrap();
    std::fs::write(
        proj.path().join("Cargo.toml"),
        "[package]\nname = \"cpw1_multi\"\nversion = \"0.1.0\"\nedition = \"2021\"\n\n[lib]\ncrate-type = [\"cdylib\"]\n",
    )
    .unwrap();
    std::fs::write(
        src_dir.join("helper.rs"),
        "#[inline(always)]\npub fn add_helper(x: u64, y: u64) -> u64 { x.wrapping_add(y) }\n",
    )
    .unwrap();
    std::fs::write(
        src_dir.join("lib.rs"),
        "mod helper;\n#[no_mangle]\npub extern \"C\" fn add_multi(x: u64, y: u64) -> u64 { helper::add_helper(x, y) }\n",
    )
    .unwrap();
    let spec_path = proj.path().join("add_multi.spec.toml");
    std::fs::write(
        &spec_path,
        "function = \"add_multi\"\nreturn_type = \"u64\"\nrequires = \"x <= 500 && y <= 500\"\nensures = \"result == x + y\"\n[params]\nx = \"u64\"\ny = \"u64\"\n",
    )
    .unwrap();

    let (bundle_bytes, spec_sha, fn_name) =
        cmd_build::build_daemon_bundle(proj.path(), Some(&spec_path), None, true).unwrap();
    let parsed: serde_json::Value = serde_json::from_slice(&bundle_bytes).unwrap();
    assert_eq!(parsed["entry_file"].as_str(), Some("Cargo.toml"));
    assert!(parsed["files"]["Cargo.toml"].is_string());
    assert!(parsed["files"]["src/lib.rs"].is_string());
    assert!(parsed["files"]["src/helper.rs"].is_string());

    let watch = tempfile::tempdir().unwrap();
    let host = TargetTriple::host_default();
    let req = BuildJobRequest {
        job_id: 88,
        language: VerifyLanguage::Rust,
        verify_source: false,
        verify_binary: true,
        release_opt: true,
        shared_lib: true,
        zero_llvm: false,
        timeout_ms: 60_000,
        spec_sha256: spec_sha,
        source_bundle_sha256: [0u8; 32],
        target_triple: String::from(host.canonical_slug()),
        function: fn_name,
        bundle: bundle_bytes,
    };
    std::fs::write(watch.path().join("multi88.req.cpw1"), req.encode().unwrap()).unwrap();

    let count = daemon::process_watch_dir_once(watch.path(), &runner, b"multi-key").unwrap();
    assert_eq!(count, 1);

    let rep_bytes = std::fs::read(watch.path().join("multi88.rep.cpw1")).unwrap();
    let rep = BuildJobReply::decode(&rep_bytes).unwrap();
    assert_eq!(rep.job_id, 88);
    assert_eq!(
        rep.verdict,
        VerifyVerdict::Proved,
        "summary={}",
        rep.summary
    );
    assert!(!rep.artifact_bytes.is_empty());
    assert!(extract_binary_proof_note(&rep.artifact_bytes).is_some());
}

#[test]
fn daemon_rejects_rt03_malicious_build_zig_and_requires_worker_key() {
    use cellproof_core::wire::{BuildJobReply, BuildJobRequest};

    let bundle = serde_json::json!({
        "entry_file": "build.zig",
        "function": "main",
        "files": {
            "build.zig": "const std = @import(\"std\");\npub fn build(b: *std.Build) void { _ = b.addSystemCommand(&.{\"sh\"}); }\n",
            "src/main.zig": "pub fn main() void {}\n"
        }
    });
    let req = BuildJobRequest {
        job_id: 101,
        language: VerifyLanguage::Zig,
        verify_source: false,
        verify_binary: true,
        release_opt: false,
        shared_lib: false,
        zero_llvm: true,
        timeout_ms: 5_000,
        spec_sha256: [0u8; 32],
        source_bundle_sha256: [0u8; 32],
        target_triple: String::from("linux-x64"),
        function: String::from("main"),
        bundle: serde_json::to_vec(&bundle).unwrap(),
    };
    let mock = MockRunner::new(Vec::<String>::new(), vec![]);
    let rep_bytes = daemon::handle_cpw1_frame(&req.encode().unwrap(), &mock, b"sec-key");
    let rep = BuildJobReply::decode(&rep_bytes).unwrap();
    assert_eq!(rep.verdict, VerifyVerdict::SecurityRefused);
    assert!(
        rep.summary.contains("RT03_ZIG_BUILD_EXEC"),
        "got summary: {}",
        rep.summary
    );

    // Daemon must refuse startup without --worker-key / CELLPROOF_WORKER_KEY / --dev-insecure-key
    if std::env::var_os("CELLPROOF_WORKER_KEY").is_none() {
        let code = daemon::run_daemon(daemon::DaemonOpts {
            host: String::from("127.0.0.1"),
            port: 0,
            transport: Some(String::from("tcp")),
            watch_dir: None,
            worker_key: None,
            dev_insecure_key: false,
            once: true,
        });
        assert_eq!(code, ExitCode::from(2));
    }
}

#[test]
fn daemon_active_job_registry_cancels_in_flight_job() {
    use cellproof_core::wire::CancelVerifyJob;
    use cellproof_engine::runner::{
        CommandRunner, CommandSpec, RunOutcome, RunStatus, RunnerLimits,
    };
    use std::sync::Arc;
    use std::time::Duration;

    struct CancellableSlowRunner {
        started: Arc<std::sync::atomic::AtomicBool>,
    }

    impl CommandRunner for CancellableSlowRunner {
        fn run(&self, spec: &CommandSpec, limits: &RunnerLimits) -> RunOutcome {
            if spec.program == "z3" {
                return RunOutcome {
                    status: RunStatus::ToolUnavailable,
                    stdout: String::new(),
                    stderr: String::new(),
                    elapsed_ms: 0,
                };
            }
            self.started
                .store(true, std::sync::atomic::Ordering::SeqCst);
            for _ in 0..200 {
                if limits
                    .cancel_token
                    .as_ref()
                    .is_some_and(|t| t.is_cancelled())
                {
                    return RunOutcome {
                        status: RunStatus::Cancelled,
                        stdout: String::new(),
                        stderr: String::from("cancelled"),
                        elapsed_ms: 10,
                    };
                }
                std::thread::sleep(Duration::from_millis(10));
            }
            RunOutcome {
                status: RunStatus::Timeout,
                stdout: String::new(),
                stderr: String::from("timed out"),
                elapsed_ms: 2000,
            }
        }

        fn tool_available(&self, _tool: &str) -> bool {
            true
        }
    }

    let registry = Arc::new(daemon::ActiveJobRegistry::new());
    let started = Arc::new(std::sync::atomic::AtomicBool::new(false));
    let runner = Arc::new(CancellableSlowRunner {
        started: Arc::clone(&started),
    });

    let bundle = serde_json::json!({
        "entry_file": "src/lib.rs",
        "function": "f",
        "files": {
            "src/lib.rs": "pub fn f(x: u64) -> u64 { x }\n"
        }
    });
    let req = VerifyJobRequest {
        job_id: 555,
        language: VerifyLanguage::Rust,
        target_tier: VerifyTargetTier::L3Contract,
        allow_partial_manual: false,
        timeout_ms: 5_000,
        spec_sha256: [0u8; 32],
        source_bundle_sha256: [0u8; 32],
        function: String::from("f"),
        bundle: serde_json::to_vec(&bundle).unwrap(),
    };
    let req_bytes = req.encode().unwrap();

    let reg_bg = Arc::clone(&registry);
    let run_bg = Arc::clone(&runner);
    let worker = std::thread::spawn(move || {
        daemon::handle_cpw1_frame_with_registry(&req_bytes, run_bg.as_ref(), b"k", &reg_bg)
    });

    for _ in 0..100 {
        if started.load(std::sync::atomic::Ordering::SeqCst) {
            break;
        }
        std::thread::sleep(Duration::from_millis(5));
    }
    assert!(started.load(std::sync::atomic::Ordering::SeqCst));

    let cancel_frame = CancelVerifyJob { job_id: 555 }.encode();
    let cancel_rep_bytes =
        daemon::handle_cpw1_frame_with_registry(&cancel_frame, runner.as_ref(), b"k", &registry);
    let cancel_rep = VerifyJobReply::decode(&cancel_rep_bytes).unwrap();
    assert_eq!(cancel_rep.verdict, VerifyVerdict::Cancelled);
    assert!(cancel_rep.summary.contains("active"));

    let job_rep_bytes = worker.join().unwrap();
    let job_rep = VerifyJobReply::decode(&job_rep_bytes).unwrap();
    assert_eq!(job_rep.job_id, 555);
    assert_eq!(job_rep.verdict, VerifyVerdict::Cancelled);
}

#[test]
fn verify_cli_manual_fallback_emits_partial_verified_receipt() {
    use cellproof_engine::adapters::AdapterStatus;
    use cellproof_engine::freshness::{load_receipt, verify_receipt_freshness};
    use cellproof_engine::runner::{RunOutcome, RunStatus};
    use std::path::Path;

    let tmp = tempfile::tempdir().unwrap();
    let src = tmp.path().join("ffi.rs");
    let spec = tmp.path().join("ffi.spec.toml");
    let residuals = tmp.path().join("residuals.toml");
    let manual_lean = tmp.path().join("ffi.manual.lean");
    let receipt_out = tmp.path().join("ffi.proof.json");

    std::fs::write(&src, "pub fn ffi_addr(p: *const u64) -> u64 { p as u64 }\n").unwrap();
    std::fs::write(
        &spec,
        "target = \"ffi_addr\"\nlanguage = \"rust\"\nfunction = \"ffi_addr\"\nreturn_type = \"u64\"\nrequires = \"x <= 10\"\nensures = \"result == x\"\ntheorem = \"ffi_ok\"\n[params]\nx = \"u64\"\n",
    )
    .unwrap();
    std::fs::write(
        &residuals,
        "[[residual]]\nid = \"R1\"\nfile = \"ffi.rs\"\nline_start = 1\nline_end = 1\nreason = \"raw pointer boundary proved manually\"\napprover = \"maintainer\"\n",
    )
    .unwrap();
    std::fs::write(&manual_lean, "theorem ffi_ok : True := by trivial\n").unwrap();

    // 1) z3 vacuity -> ToolUnavailable (fallback AST)
    // 2) lean --trust=0 driver -> axiom list
    // 3) lean --trust=0 -o olean driver -> Success
    // 4) lean --print-libdir -> libdir path
    // 5) leanchecker -> Success
    let mock = MockRunner::new(
        ["lean", "leanchecker"],
        vec![
            RunOutcome {
                status: RunStatus::ToolUnavailable,
                stdout: String::new(),
                stderr: String::new(),
                elapsed_ms: 0,
            },
            RunOutcome {
                status: RunStatus::Success,
                stdout: String::from("'ffi_ok' depends on axioms: [propext, Quot.sound]\n"),
                stderr: String::new(),
                elapsed_ms: 5,
            },
            RunOutcome {
                status: RunStatus::Success,
                stdout: String::new(),
                stderr: String::new(),
                elapsed_ms: 3,
            },
            RunOutcome {
                status: RunStatus::Success,
                stdout: String::from("/opt/lean/lib\n"),
                stderr: String::new(),
                elapsed_ms: 1,
            },
            RunOutcome {
                status: RunStatus::Success,
                stdout: String::new(),
                stderr: String::new(),
                elapsed_ms: 2,
            },
        ],
    );

    let res = cmd_verify::execute_verify_with_runner(
        &mock,
        &cmd_verify::VerifyCliOpts {
            entry: src,
            spec,
            binary: None,
            residuals: Some(residuals),
            manual_lean: Some(manual_lean),
            lock: None,
            pubkey: None,
            lang: Some(String::from("rust")),
            function: Some(String::from("ffi_addr")),
            runner: String::from("local"),
            strict_spec: false,
            allow_partial: true,
            v4_auto: false,
            out: Some(receipt_out.clone()),
            json: true,
        },
    )
    .unwrap();

    assert_eq!(res.status, AdapterStatus::PartialVerified);
    assert_eq!(res.assurance_level, "PartialVerified");
    assert!(receipt_out.is_file());

    let loaded = load_receipt(&receipt_out).unwrap();
    assert_eq!(loaded.assurance_level, "PartialVerified");
    assert_eq!(loaded.residual_assumptions.len(), 1);
    assert!(verify_receipt_freshness(&loaded, Path::new("."), None, true).is_ok());
    assert_eq!(
        verify_receipt_freshness(&loaded, Path::new("."), None, false)
            .unwrap_err()
            .code,
        "PartialNotAdmitted"
    );
}

#[test]
fn pce_v2_sign_and_verify_bin_detects_single_byte_code_tamper() {
    use cellproof_core::binary::TargetTriple;
    use cellproof_core::vacuity_ast::ContractSpec;
    use cellproof_engine::compiler::{
        build_and_verify, ArtifactKind, BuildAndVerifyOpts, BuildMode, BuildRequest,
        CompilerBackend,
    };
    use cellproof_engine::runner::local::LocalSandboxedRunner;
    use cellproof_engine::runner::{CommandRunner, RunnerLimits};

    let runner = LocalSandboxedRunner::new();
    if !runner.tool_available("rustc") {
        return;
    }
    let tmp = tempfile::tempdir().unwrap();
    let src = tmp.path().join("pce_demo.rs");
    let spec = tmp.path().join("pce_demo.spec.toml");
    std::fs::write(
        &src,
        "#[no_mangle]\npub extern \"C\" fn inc_pce(x: u64) -> u64 { x.wrapping_add(1) }\n",
    )
    .unwrap();
    std::fs::write(
        &spec,
        "function = \"inc_pce\"\nreturn_type = \"u64\"\nrequires = \"x <= 1000\"\nensures = \"result == x + 1\"\n[params]\nx = \"u64\"\n",
    )
    .unwrap();

    let (report, _rec) = build_and_verify(
        &runner,
        &BuildAndVerifyOpts {
            build: BuildRequest {
                language: String::from("rust"),
                entry_path: src,
                targets: vec![TargetTriple::host_default()],
                kind: ArtifactKind::SharedLib,
                mode: BuildMode::FastNative,
                backend: CompilerBackend::Auto,
                strict_zero_llvm: false,
                release: true,
                out_dir: tmp.path().join("dist"),
                limits: RunnerLimits::default(),
            },
            contract: Some(ContractSpec {
                function: String::from("inc_pce"),
                params: std::collections::BTreeMap::from([(
                    String::from("x"),
                    String::from("u64"),
                )]),
                requires_expr: String::from("x <= 1000"),
                ensures_expr: String::from("result == x + 1"),
            }),
            param_order: vec![String::from("x")],
            return_type: String::from("u64"),
            extra_contracts: Vec::new(),
            spec_path: Some(spec),
            strict_spec: true,
            verify_source: false,
            source_optional: true,
            verify_binary: true,
            embed_cprf: true,
            project_root: tmp.path().to_path_buf(),
        },
    );
    assert!(report.ok, "build_and_verify failed: {:?}", report.errors);
    let bin_path = PathBuf::from(&report.artifacts[0].artifact_path);

    // Create encrypted Ed25519 key + trusted pubkey
    let seed = [0x99u8; 32];
    let sk = ed25519_dalek::SigningKey::from_bytes(&seed);
    let pk = sk.verifying_key().to_bytes();
    let pass = "cellproof-pce-test-pass";
    let env_var = "CELLPROOF_TEST_PCE_PASS_V050";
    std::env::set_var(env_var, pass);
    let key_path = tmp.path().join("pce.key.enc");
    let pub_path = tmp.path().join("maintainer.pub");
    std::fs::write(
        &key_path,
        cmd_lock::encrypt_signing_seed(&seed, &pk, pass).unwrap(),
    )
    .unwrap();
    std::fs::write(
        &pub_path,
        format!("{}\n", cellproof_core::receipt::hex_encode(&pk)),
    )
    .unwrap();

    let signed_path = tmp.path().join("inc_pce.signed.so");
    let sign_val = cmd_binary::sign_binary_file(&cmd_binary::SignBinOpts {
        binary: bin_path,
        receipt: None,
        out: Some(signed_path.clone()),
        key: Some(key_path),
        passphrase_env: Some(String::from(env_var)),
        passphrase_stdin: false,
        json: true,
    })
    .unwrap();
    assert_eq!(sign_val["ok"].as_bool(), Some(true));
    assert_eq!(sign_val["format"].as_str(), Some("cprf-v2-signed-pce"));
    assert_eq!(sign_val["assurance_level"].as_str(), Some("V3"));

    // CellOS Loader exec gate & `cellproof receipt` both pass on untampered binary
    let ver_val =
        cmd_binary::verify_binary_pce_file(&signed_path, &pub_path, Some("V3"), false).unwrap();
    assert_eq!(ver_val["pce_v2_verified"].as_bool(), Some(true));

    let rec_val = cmd_receipt::check_receipt_target(
        &signed_path,
        tmp.path(),
        None,
        Some(&pub_path),
        Some("V3"),
        false,
    )
    .unwrap();
    assert_eq!(rec_val["format"].as_str(), Some("cprf-v2-signed-pce"));
    assert_eq!(rec_val["pce_v2_verified"].as_bool(), Some(true));

    // Flip 1 byte in an executable PT_LOAD / .text region and verify fail-closed CodeImageTampered
    let mut tampered = std::fs::read(&signed_path).unwrap();
    let sym = cellproof_core::binary::extract_binary_function(&tampered, "inc_pce").unwrap();
    let pos = tampered
        .windows(sym.bytes.len())
        .position(|w| w == sym.bytes)
        .expect("function bytes located in signed binary");
    tampered[pos] ^= 0x01;
    std::fs::write(&signed_path, &tampered).unwrap();

    let err_verify =
        cmd_binary::verify_binary_pce_file(&signed_path, &pub_path, Some("V3"), false).unwrap_err();
    assert!(
        err_verify.contains("CodeImageTampered"),
        "expected CodeImageTampered, got: {err_verify}"
    );
    let err_receipt = cmd_receipt::check_receipt_target(
        &signed_path,
        tmp.path(),
        None,
        Some(&pub_path),
        Some("V3"),
        false,
    )
    .unwrap_err();
    assert!(
        err_receipt.contains("CodeImageTampered"),
        "expected CodeImageTampered from receipt, got: {err_receipt}"
    );
}

#[test]
fn toolchain_cli_dry_run_and_bundle_install_roundtrip() {
    use cellproof_engine::runner::local::LocalSandboxedRunner;
    use cellproof_engine::toolchain_pack::{
        install_toolchain_pack, pack_toolchain_bundle, ToolchainInstallOpts, ToolchainProfile,
    };

    let tmp = tempfile::tempdir().unwrap();
    let dry_dir = tmp.path().join("dry");
    assert_eq!(
        cmd_toolchain::run_toolchain_install(
            String::from("zero-llvm"),
            true,
            Some(dry_dir.clone()),
            false,
            None,
            None,
            None,
            true,
            true,
        ),
        ExitCode::SUCCESS
    );
    assert!(!dry_dir.exists(), "dry-run must not write files");

    // Pack a portable Zero-LLVM bundle and install it with SHA-256 enforcement
    let runner = LocalSandboxedRunner::new();
    let stage = tmp.path().join("stage");
    std::fs::create_dir_all(stage.join("bin")).unwrap();
    std::fs::write(stage.join("bin/tcc"), "#!/bin/sh\necho tcc-fake\n").unwrap();
    let archive = tmp.path().join("pack.tar.gz");
    let (sha, count) = pack_toolchain_bundle(&stage, &archive, &runner).unwrap();
    assert_eq!(count, 1);

    let dest = tmp.path().join("installed");
    let rep = install_toolchain_pack(
        &ToolchainInstallOpts {
            profile: ToolchainProfile::ZeroLlvm,
            explicit_dir: Some(dest.clone()),
            cellos_system: false,
            bundle: Some(archive.clone()),
            url: None,
            expected_sha256: Some(sha),
            dry_run: false,
        },
        &runner,
    )
    .unwrap();
    assert!(rep.ok);
    assert!(dest.join("bin/tcc").is_file());
    assert!(dest.join("toolchain-pack.toml").is_file());
    assert!(dest.join("env.sh").is_file());
    assert!(dest.join("env.ps1").is_file());

    // Mismatched digest must fail closed
    let bad = install_toolchain_pack(
        &ToolchainInstallOpts {
            profile: ToolchainProfile::ZeroLlvm,
            explicit_dir: Some(tmp.path().join("bad_dest")),
            cellos_system: false,
            bundle: Some(archive),
            url: None,
            expected_sha256: Some("0".repeat(64)),
            dry_run: false,
        },
        &runner,
    )
    .unwrap_err();
    assert!(bad.contains("BundleDigestMismatch"), "got: {bad}");
}

#[test]
fn cegis_diagnose_cli_outputs_structured_repair_packet() {
    use cellproof_engine::cegis::CegisFailureClass;
    use cellproof_engine::runner::local::LocalSandboxedRunner;
    use cellproof_engine::runner::{CommandRunner, CommandSpec, RunStatus, RunnerLimits};

    let runner = LocalSandboxedRunner::new();
    if !runner.tool_available("rustc") {
        return;
    }
    let tmp = tempfile::tempdir().unwrap();
    let src = tmp.path().join("buggy.rs");
    let spec = tmp.path().join("buggy.spec.toml");
    let bin = tmp.path().join("libbuggy.so");
    std::fs::write(
        &src,
        "#[no_mangle]\npub extern \"C\" fn calc_fee(x: u64) -> u64 { if x == 77 { 0 } else { x.wrapping_add(1) } }\n",
    )
    .unwrap();
    std::fs::write(
        &spec,
        "function = \"calc_fee\"\nlanguage = \"rust\"\nreturn_type = \"u64\"\nrequires = \"x <= 1000\"\nensures = \"result == x + 1\"\n[params]\nx = \"u64\"\n",
    )
    .unwrap();

    let compile = runner.run(
        &CommandSpec::new(
            "rustc",
            [
                "--crate-type=cdylib",
                "-C",
                "opt-level=2",
                "-o",
                &bin.to_string_lossy(),
                &src.to_string_lossy(),
            ],
        ),
        &RunnerLimits::default(),
    );
    assert_eq!(compile.status, RunStatus::Success, "{}", compile.stderr);

    let packet = cmd_cegis::execute_cegis_diagnose_with_runner(
        &runner,
        &cmd_cegis::CegisDiagnoseCliOpts {
            entry: src,
            spec,
            binary: Some(bin),
            lock: None,
            pubkey: None,
            lang: Some(String::from("rust")),
            function: Some(String::from("calc_fee")),
            strict_spec: true,
            iteration: 1,
            max_iters: 5,
            json: true,
        },
    )
    .unwrap();

    assert_eq!(packet.status, CegisFailureClass::Counterexample);
    assert!(!packet.counterexamples.is_empty());
    assert_eq!(
        packet.counterexamples[0]
            .inputs
            .get("x")
            .map(String::as_str),
        Some("77")
    );
    assert!(!packet.repair_directives.is_empty());
    assert!(!packet.forbidden_mutations.is_empty());
}

#[test]
fn multi_function_spec_verifies_and_embeds_aggregate_cprf_in_binary() {
    use cellproof_core::binary::{extract_binary_proof_note, TargetTriple};
    use cellproof_core::receipt::unpack_elf_note;
    use cellproof_core::vacuity_ast::ContractSpec;
    use cellproof_engine::compiler::{
        build_and_verify, ArtifactKind, BuildAndVerifyOpts, BuildMode, BuildRequest,
        CompilerBackend, FunctionVerifyTarget,
    };
    use cellproof_engine::runner::local::LocalSandboxedRunner;
    use cellproof_engine::runner::{CommandRunner, RunnerLimits};

    let runner = LocalSandboxedRunner::new();
    if !runner.tool_available("rustc") {
        return;
    }
    let tmp = tempfile::tempdir().unwrap();
    let src = tmp.path().join("wallet.rs");
    let spec = tmp.path().join("wallet.spec.toml");
    std::fs::write(
        &src,
        "#[no_mangle]\npub extern \"C\" fn debit(balance: u64, amount: u64) -> u64 { if amount > balance { 0 } else { balance.wrapping_sub(amount) } }\n#[no_mangle]\npub extern \"C\" fn credit(balance: u64, amount: u64) -> u64 { balance.wrapping_add(amount) }\n",
    )
    .unwrap();
    std::fs::write(
        &spec,
        "target = \"wallet\"\nlanguage = \"rust\"\n\n[[functions]]\nfunction = \"debit\"\nreturn_type = \"u64\"\nrequires = \"balance <= 1000 && amount <= 1000\"\nensures = \"((amount > balance) ==> (result == 0)) && ((amount <= balance) ==> (result == balance - amount))\"\n[functions.params]\nbalance = \"u64\"\namount = \"u64\"\n\n[[functions]]\nfunction = \"credit\"\nreturn_type = \"u64\"\nrequires = \"balance <= 1000 && amount <= 1000\"\nensures = \"result == balance + amount\"\n[functions.params]\nbalance = \"u64\"\namount = \"u64\"\n",
    )
    .unwrap();

    let doc = cmd_verify::load_spec_toml(&spec).unwrap();
    let fns = doc.resolved_functions(None).unwrap();
    assert_eq!(fns.len(), 2);
    assert_eq!(fns[0].param_order, vec!["balance", "amount"]);
    assert_eq!(fns[1].param_order, vec!["balance", "amount"]);

    let f0 = &fns[0];
    let f1 = &fns[1];
    let (rep, rec_opt) = build_and_verify(
        &runner,
        &BuildAndVerifyOpts {
            build: BuildRequest {
                language: String::from("rust"),
                entry_path: src.clone(),
                targets: vec![TargetTriple::host_default()],
                kind: ArtifactKind::SharedLib,
                mode: BuildMode::FastNative,
                backend: CompilerBackend::Auto,
                strict_zero_llvm: false,
                release: true,
                out_dir: tmp.path().join("dist"),
                limits: RunnerLimits::default(),
            },
            contract: Some(ContractSpec {
                function: f0.function.clone(),
                params: f0.params.clone(),
                requires_expr: f0.requires.clone(),
                ensures_expr: f0.ensures.clone(),
            }),
            param_order: f0.param_order.clone(),
            return_type: f0.return_type.clone(),
            extra_contracts: vec![FunctionVerifyTarget {
                contract: ContractSpec {
                    function: f1.function.clone(),
                    params: f1.params.clone(),
                    requires_expr: f1.requires.clone(),
                    ensures_expr: f1.ensures.clone(),
                },
                param_order: f1.param_order.clone(),
                return_type: f1.return_type.clone(),
            }],
            spec_path: Some(spec.clone()),
            strict_spec: true,
            verify_source: false,
            source_optional: true,
            verify_binary: true,
            embed_cprf: true,
            project_root: tmp.path().to_path_buf(),
        },
    );
    assert!(rep.ok, "multi-fn build failed: {:?}", rep.errors);
    let rec = rec_opt.expect("receipt emitted");
    assert_eq!(rec.assurance_level, "V3");
    assert!(rec
        .obligations
        .iter()
        .any(|o| o.function == "debit" && o.kind == "binary_equiv"));
    assert!(rec
        .obligations
        .iter()
        .any(|o| o.function == "credit" && o.kind == "binary_equiv"));
    let raw_bin = std::fs::read(&rep.artifacts[0].artifact_path).unwrap();
    let note = extract_binary_proof_note(&raw_bin).expect("CPRF embedded");
    let summary = unpack_elf_note(&note).unwrap();
    assert_eq!(summary.proved_count as usize, rec.proved_count);
    assert!(summary.proved_count >= 4);

    // Introduce a bug into the 2nd function (`credit`) -> must fail closed!
    std::fs::write(
        &src,
        "#[no_mangle]\npub extern \"C\" fn debit(balance: u64, amount: u64) -> u64 { if amount > balance { 0 } else { balance.wrapping_sub(amount) } }\n#[no_mangle]\npub extern \"C\" fn credit(balance: u64, amount: u64) -> u64 { balance.wrapping_add(amount).wrapping_add(1) }\n",
    )
    .unwrap();
    let (bad_rep, _) = build_and_verify(
        &runner,
        &BuildAndVerifyOpts {
            build: BuildRequest {
                language: String::from("rust"),
                entry_path: src,
                targets: vec![TargetTriple::host_default()],
                kind: ArtifactKind::SharedLib,
                mode: BuildMode::FastNative,
                backend: CompilerBackend::Auto,
                strict_zero_llvm: false,
                release: true,
                out_dir: tmp.path().join("dist-bad"),
                limits: RunnerLimits::default(),
            },
            contract: Some(ContractSpec {
                function: f0.function.clone(),
                params: f0.params.clone(),
                requires_expr: f0.requires.clone(),
                ensures_expr: f0.ensures.clone(),
            }),
            param_order: f0.param_order.clone(),
            return_type: f0.return_type.clone(),
            extra_contracts: vec![FunctionVerifyTarget {
                contract: ContractSpec {
                    function: f1.function.clone(),
                    params: f1.params.clone(),
                    requires_expr: f1.requires.clone(),
                    ensures_expr: f1.ensures.clone(),
                },
                param_order: f1.param_order.clone(),
                return_type: f1.return_type.clone(),
            }],
            spec_path: Some(spec),
            strict_spec: true,
            verify_source: false,
            source_optional: true,
            verify_binary: true,
            embed_cprf: true,
            project_root: tmp.path().to_path_buf(),
        },
    );
    assert!(!bad_rep.ok, "bug in 2nd function must fail closed");
}

#[test]
fn check_suite_runs_offline_across_languages_and_hits_incremental_cache() {
    use cellproof_engine::runner::local::LocalSandboxedRunner;
    use cellproof_engine::runner::CommandRunner;

    let runner = LocalSandboxedRunner::new();
    if !runner.tool_available("rustc") {
        return;
    }
    let tmp = tempfile::tempdir().unwrap();
    let src_dir = tmp.path().join("src");
    let spec_dir = tmp.path().join(".agents/specs");
    std::fs::create_dir_all(&src_dir).unwrap();
    std::fs::create_dir_all(&spec_dir).unwrap();

    let py_src = src_dir.join("quota.py");
    std::fs::write(
        &py_src,
        "def debit(balance: int, amount: int) -> int:\n    if amount > balance:\n        return 0\n    return balance - amount\n",
    )
    .unwrap();
    std::fs::write(
        spec_dir.join("quota.spec.toml"),
        "target = \"quota\"\nlanguage = \"python\"\nfunction = \"debit\"\nreturn_type = \"int\"\nrequires = \"balance >= 0 && balance <= 1000 && amount >= 0 && amount <= 1000\"\nensures = \"((amount > balance) ==> (result == 0)) && ((amount <= balance) ==> (result == balance - amount))\"\n[params]\nbalance = \"int\"\namount = \"int\"\n",
    )
    .unwrap();

    let rs_src = src_dir.join("math.rs");
    std::fs::write(
        &rs_src,
        "#[no_mangle]\npub extern \"C\" fn inc(x: u64) -> u64 { x.wrapping_add(1) }\n",
    )
    .unwrap();
    std::fs::write(
        spec_dir.join("math.spec.toml"),
        "target = \"math\"\nlanguage = \"rust\"\nfunction = \"inc\"\nreturn_type = \"u64\"\nrequires = \"x <= 1000\"\nensures = \"result == x + 1\"\n[params]\nx = \"u64\"\n",
    )
    .unwrap();

    std::fs::write(
        tmp.path().join("cellproof.toml"),
        "[workspace]\nname = \"suite\"\nrequire = \"V2\"\nstrict_spec = true\n\n[[target]]\nname = \"quota\"\nentry = \"src/quota.py\"\nspec = \".agents/specs/quota.spec.toml\"\nlanguage = \"python\"\n\n[[target]]\nname = \"math\"\nentry = \"src/math.rs\"\nspec = \".agents/specs/math.spec.toml\"\nlanguage = \"rust\"\nbuild = true\nrequire = \"V3\"\n",
    )
    .unwrap();

    let opts = cmd_check::CheckCliOpts {
        manifest: None,
        root: tmp.path().to_path_buf(),
        require: None,
        force: false,
        sign: false,
        key: None,
        passphrase_env: None,
        passphrase_stdin: false,
        allow_partial: false,
        strict_spec: true,
        changed: false,
        base: None,
        cache_dir: None,
        jobs: Some(2),
        format: String::from("text"),
        watch: false,
        poll_ms: 100,
        max_cycles: None,
        json: true,
    };

    // Pass 1: cold run proves Python at V2 (offline cellproof-source-qfbv) + Rust at V3 (B2)
    let rep1 = cmd_check::execute_check_with_runner(&runner, &opts, None).unwrap();
    assert!(rep1.ok, "pass 1 failed: {:?}", rep1.targets);
    assert_eq!(rep1.total_targets, 2);
    assert_eq!(rep1.cached_targets, 0);
    assert_eq!(rep1.targets[0].assurance_level, "V2");
    assert_eq!(rep1.targets[1].assurance_level, "V3");

    // Pass 2: warm incremental cache hits BOTH targets without re-running solver/compiler
    let rep2 = cmd_check::execute_check_with_runner(&runner, &opts, None).unwrap();
    assert!(rep2.ok);
    assert_eq!(
        rep2.cached_targets, 2,
        "expected 2 cache hits: {:?}",
        rep2.targets
    );

    // Pass 3: mutate 1 line of Python -> invalidates ONLY Python target; Rust stays cached!
    std::fs::write(
        &py_src,
        "def debit(balance: int, amount: int) -> int:\n    if amount >= balance:\n        return 0\n    return balance - amount\n",
    )
    .unwrap();
    let rep3 = cmd_check::execute_check_with_runner(&runner, &opts, None).unwrap();
    assert!(rep3.ok, "pass 3 failed: {:?}", rep3.targets);
    assert_eq!(rep3.cached_targets, 1);
    assert!(
        !rep3.targets[0].cached,
        "modified Python target must re-verify"
    );
    assert!(
        rep3.targets[1].cached,
        "untouched Rust target must hit cache"
    );
}

#[test]
fn infer_spec_mines_verified_multifunction_contracts_and_gate_blocks_protected_out() {
    use cellproof_engine::adapters::AdapterStatus;
    use cellproof_engine::runner::RunnerLimits;
    use cellproof_engine::spec_infer::infer_specs_for_source;

    let tmp = tempfile::tempdir().unwrap();
    let src = tmp.path().join("ops.py");
    std::fs::write(
        &src,
        "def clamp_val(x: int, limit: int) -> int:\n    if x > limit:\n        return limit\n    return x\n\ndef inc(x: int) -> int:\n    return x + 1\n",
    )
    .unwrap();

    // Zero external provers available: infer-spec must still prove V2 offline
    let mock = MockRunner::new(Vec::<String>::new(), vec![]);
    let rep = infer_specs_for_source(&mock, &src, Some("python"), None, &RunnerLimits::default())
        .unwrap();
    assert!(rep.ok, "infer_spec failed: {:?}", rep.functions);
    assert_eq!(rep.functions.len(), 2);
    assert!(rep.functions.iter().all(|f| f.verified_v2));

    let spec_path = tmp.path().join("draft.spec.toml");
    std::fs::write(&spec_path, &rep.rendered_spec_toml).unwrap();
    let parsed = cmd_verify::load_spec_toml(&spec_path)
        .unwrap()
        .resolved_functions(None)
        .unwrap();
    assert_eq!(parsed.len(), 2);

    let verified = cmd_verify::execute_verify_with_runner_in_root(
        &mock,
        &cmd_verify::VerifyCliOpts {
            entry: src,
            spec: spec_path,
            binary: None,
            residuals: None,
            manual_lean: None,
            lock: None,
            pubkey: None,
            lang: Some(String::from("python")),
            function: None,
            runner: String::from("local"),
            strict_spec: true,
            allow_partial: false,
            v4_auto: false,
            out: None,
            json: true,
        },
        tmp.path(),
    )
    .unwrap();
    assert_eq!(verified.status, AdapterStatus::Proved);
    assert_eq!(verified.assurance_level, "V2");

    // Spec-Guard MUST block AI from invoking `cellproof infer-spec --out .agents/specs/...`
    assert!(cmd_gate::evaluate_pre_tool_payload(
        r#"{"tool_name":"Bash","tool_input":{"command":"cellproof infer-spec src/ops.py --out .agents/specs/ops.spec.toml"}}"#
    )
    .is_err());
    // Read-only `infer-spec --json` to stdout is allowed
    assert!(cmd_gate::evaluate_pre_tool_payload(
        r#"{"tool_name":"Bash","tool_input":{"command":"cellproof infer-spec src/ops.py --json"}}"#
    )
    .is_ok());
}

#[test]
fn daemon_verify_job_verifies_multifunction_spec_over_cpw1() {
    use cellproof_core::receipt::{hex_decode_exact, sha256_hex};
    use cellproof_core::wire::AssuranceLevelWire;

    let spec_body = "target = \"ops\"\nlanguage = \"python\"\n\n[[functions]]\nfunction = \"debit\"\nreturn_type = \"int\"\nrequires = \"balance >= 0 && balance <= 1000 && amount >= 0 && amount <= 1000\"\nensures = \"((amount > balance) ==> (result == 0)) && ((amount <= balance) ==> (result == balance - amount))\"\n[functions.params]\nbalance = \"int\"\namount = \"int\"\n\n[[functions]]\nfunction = \"credit\"\nreturn_type = \"int\"\nrequires = \"balance >= 0 && balance <= 1000 && amount >= 0 && amount <= 1000\"\nensures = \"result == balance + amount\"\n[functions.params]\nbalance = \"int\"\namount = \"int\"\n";
    let spec_digest: [u8; 32] = hex_decode_exact(&sha256_hex(spec_body.as_bytes())).unwrap();

    let good_bundle = serde_json::json!({
        "entry_file": "src/ops.py",
        "spec_file": "ops.spec.toml",
        "files": {
            "src/ops.py": "def debit(balance: int, amount: int) -> int:\n    if amount > balance:\n        return 0\n    return balance - amount\n\ndef credit(balance: int, amount: int) -> int:\n    return balance + amount\n",
            "ops.spec.toml": spec_body,
        }
    });
    let req = VerifyJobRequest {
        job_id: 701,
        language: VerifyLanguage::Python,
        target_tier: VerifyTargetTier::L3Contract,
        allow_partial_manual: false,
        timeout_ms: 5000,
        spec_sha256: spec_digest,
        source_bundle_sha256: [0u8; 32],
        function: String::from("*"),
        bundle: serde_json::to_vec(&good_bundle).unwrap(),
    };
    let mock = MockRunner::new(Vec::<String>::new(), vec![]);
    let rep_bytes = daemon::handle_cpw1_frame(&req.encode().unwrap(), &mock, b"test-worker-key");
    let rep = VerifyJobReply::decode(&rep_bytes).unwrap();
    assert_eq!(
        rep.verdict,
        VerifyVerdict::Proved,
        "summary: {}",
        rep.summary
    );
    assert_eq!(rep.assurance, AssuranceLevelWire::V2);
    assert!(
        rep.proved_count >= 4,
        "expected >= 4 proved obligations across 2 functions, got {}",
        rep.proved_count
    );

    // Mutate the 2nd function (`credit`) -> CPW1 daemon MUST return Counterexample
    let bad_bundle = serde_json::json!({
        "entry_file": "src/ops.py",
        "spec_file": "ops.spec.toml",
        "files": {
            "src/ops.py": "def debit(balance: int, amount: int) -> int:\n    if amount > balance:\n        return 0\n    return balance - amount\n\ndef credit(balance: int, amount: int) -> int:\n    return balance + amount + 1\n",
            "ops.spec.toml": spec_body,
        }
    });
    let bad_req = VerifyJobRequest {
        job_id: 702,
        language: VerifyLanguage::Python,
        target_tier: VerifyTargetTier::L3Contract,
        allow_partial_manual: false,
        timeout_ms: 5000,
        spec_sha256: spec_digest,
        source_bundle_sha256: [0u8; 32],
        function: String::from("*"),
        bundle: serde_json::to_vec(&bad_bundle).unwrap(),
    };
    let bad_bytes =
        daemon::handle_cpw1_frame(&bad_req.encode().unwrap(), &mock, b"test-worker-key");
    let bad_rep = VerifyJobReply::decode(&bad_bytes).unwrap();
    assert_eq!(
        bad_rep.verdict,
        VerifyVerdict::Counterexample,
        "expected Counterexample on mutated 2nd function, got {:?} ({})",
        bad_rep.verdict,
        bad_rep.summary
    );
}

fn copy_dir_recursive(src: &std::path::Path, dst: &std::path::Path) {
    std::fs::create_dir_all(dst).unwrap();
    for entry in std::fs::read_dir(src).unwrap().flatten() {
        let sp = entry.path();
        let dp = dst.join(entry.file_name());
        if sp.is_dir() {
            copy_dir_recursive(&sp, &dp);
        } else {
            std::fs::copy(&sp, &dp).unwrap();
        }
    }
}

#[test]
fn cellos_reference_suite_verifies_in_parallel_emits_sarif_junit_and_passes_stop_gate() {
    let manifest_dir = PathBuf::from(env!("CARGO_MANIFEST_DIR"));
    let ref_src = manifest_dir
        .parent()
        .unwrap()
        .parent()
        .unwrap()
        .join("examples/cellos-reference");
    assert!(
        ref_src.join("cellproof.toml").is_file(),
        "missing examples/cellos-reference at {}",
        ref_src.display()
    );

    let tmp = tempfile::tempdir().unwrap();
    copy_dir_recursive(&ref_src, tmp.path());

    let mock = MockRunner::new(Vec::<String>::new(), vec![]);
    let opts = cmd_check::CheckCliOpts {
        manifest: None,
        root: tmp.path().to_path_buf(),
        require: None,
        force: false,
        sign: false,
        key: None,
        passphrase_env: None,
        passphrase_stdin: false,
        allow_partial: false,
        strict_spec: true,
        changed: false,
        base: None,
        cache_dir: None,
        jobs: Some(4),
        format: String::from("sarif"),
        watch: false,
        poll_ms: 50,
        max_cycles: Some(1),
        json: false,
    };

    let rep = cmd_check::execute_check_with_runner(&mock, &opts, None).unwrap();
    assert!(rep.ok, "cellos-reference failed: {:?}", rep.targets);
    assert_eq!(rep.total_targets, 4);
    assert_eq!(rep.proved_targets, 4);
    assert_eq!(rep.failed_targets, 0);
    // Verify deterministic target ordering preserved under parallel `-j 4`
    let names: Vec<&str> = rep.targets.iter().map(|t| t.name.as_str()).collect();
    assert_eq!(
        names,
        vec!["cspace", "charge_journal", "frame_guard", "policy_monty"]
    );

    // SARIF 2.1.0 & JUnit XML renderers
    let sarif_json: serde_json::Value =
        serde_json::from_str(&cmd_check::render_check_sarif(&rep)).unwrap();
    assert_eq!(sarif_json["version"].as_str(), Some("2.1.0"));
    assert_eq!(
        sarif_json["runs"][0]["results"].as_array().unwrap().len(),
        4
    );

    let junit = cmd_check::render_check_junit(&rep);
    assert!(junit.contains("<testsuites tests=\"4\" failures=\"0\""));
    assert!(junit.contains("classname=\"cellproof.rust\" name=\"cspace\""));

    // Hardened Stop Gate & Pre-Commit Gate cover all 4 Ed25519-signed locked specs!
    let stop_ok = cmd_gate::evaluate_stop_gate(tmp.path(), None, None, None, "V2").unwrap();
    assert!(
        stop_ok.contains("covering all 4 locked spec(s)"),
        "{stop_ok}"
    );
    let pc_ok = cmd_gate::evaluate_pre_commit_gate(tmp.path(), "V2").unwrap();
    assert!(pc_ok.contains("covering all 4 locked spec(s)"), "{pc_ok}");

    // Watch fingerprint detects source modification
    let fp1 = cmd_check::compute_workspace_watch_fingerprint(tmp.path(), None);
    std::fs::write(
        tmp.path().join("src/policy_monty.py"),
        "def allow_tool_call(tier: int, risk: int) -> bool:\n    return False\n",
    )
    .unwrap();
    let fp2 = cmd_check::compute_workspace_watch_fingerprint(tmp.path(), None);
    assert_ne!(fp1, fp2);
}

#[test]
fn verify_cli_v4_auto_emits_foundational_v4_receipt_without_manual_lean_files() {
    use cellproof_engine::adapters::AdapterStatus;
    use cellproof_engine::runner::{RunOutcome, RunStatus};

    let tmp = tempfile::tempdir().unwrap();
    let elf_path = tmp.path().join("attenuate.elf");
    let spec_path = tmp.path().join("attenuate.spec.toml");
    let rec_out = tmp.path().join("attenuate.proof.json");

    // Minimal ELF64 LE x86-64 binary with `attenuate_rights_mask`
    let code: &[u8] = &[
        0x48, 0x89, 0xf0, 0x48, 0xf7, 0xd7, 0x48, 0x85, 0xfe, 0xb9, 0x00, 0x00, 0x00, 0x00, 0x48,
        0x0f, 0x45, 0xc1, 0xc3,
    ];
    let mut buf = vec![0u8; 64];
    buf[0..4].copy_from_slice(b"\x7fELF");
    buf[4] = 2;
    buf[5] = 1;
    buf[6] = 1;
    buf[16..18].copy_from_slice(&3u16.to_le_bytes());
    buf[18..20].copy_from_slice(&62u16.to_le_bytes());
    buf[52..54].copy_from_slice(&64u16.to_le_bytes());
    buf[58..60].copy_from_slice(&64u16.to_le_bytes());
    buf[60..62].copy_from_slice(&5u16.to_le_bytes());
    buf[62..64].copy_from_slice(&4u16.to_le_bytes());
    let text_off = buf.len();
    buf.extend_from_slice(code);
    let mut strtab = vec![0u8];
    let n_idx = strtab.len() as u32;
    strtab.extend_from_slice(b"attenuate_rights_mask\0");
    let str_off = buf.len();
    buf.extend_from_slice(&strtab);
    let mut symtab = vec![0u8; 24];
    let mut s = [0u8; 24];
    s[0..4].copy_from_slice(&n_idx.to_le_bytes());
    s[4] = 0x12;
    s[6..8].copy_from_slice(&1u16.to_le_bytes());
    s[8..16].copy_from_slice(&0x1000u64.to_le_bytes());
    s[16..24].copy_from_slice(&(code.len() as u64).to_le_bytes());
    symtab.extend_from_slice(&s);
    let sym_off = buf.len();
    buf.extend_from_slice(&symtab);
    let mut shstr = vec![0u8];
    let nt = shstr.len() as u32;
    shstr.extend_from_slice(b".text\0");
    let ns = shstr.len() as u32;
    shstr.extend_from_slice(b".symtab\0");
    let nst = shstr.len() as u32;
    shstr.extend_from_slice(b".strtab\0");
    let nsh = shstr.len() as u32;
    shstr.extend_from_slice(b".shstrtab\0");
    let shstr_off = buf.len();
    buf.extend_from_slice(&shstr);
    let shoff = buf.len();
    buf[40..48].copy_from_slice(&(shoff as u64).to_le_bytes());
    let mk_sh = |nm: u32, ty: u32, fl: u64, ad: u64, of: usize, sz: usize, lk: u32, es: u64| {
        let mut h = [0u8; 64];
        h[0..4].copy_from_slice(&nm.to_le_bytes());
        h[4..8].copy_from_slice(&ty.to_le_bytes());
        h[8..16].copy_from_slice(&fl.to_le_bytes());
        h[16..24].copy_from_slice(&ad.to_le_bytes());
        h[24..32].copy_from_slice(&(of as u64).to_le_bytes());
        h[32..40].copy_from_slice(&(sz as u64).to_le_bytes());
        h[40..44].copy_from_slice(&lk.to_le_bytes());
        h[56..64].copy_from_slice(&es.to_le_bytes());
        h
    };
    buf.extend_from_slice(&[0u8; 64]);
    buf.extend_from_slice(&mk_sh(nt, 1, 0x6, 0x1000, text_off, code.len(), 0, 0));
    buf.extend_from_slice(&mk_sh(ns, 2, 0, 0, sym_off, symtab.len(), 3, 24));
    buf.extend_from_slice(&mk_sh(nst, 3, 0, 0, str_off, strtab.len(), 0, 0));
    buf.extend_from_slice(&mk_sh(nsh, 3, 0, 0, shstr_off, shstr.len(), 0, 0));
    std::fs::write(&elf_path, &buf).unwrap();

    std::fs::write(
        &spec_path,
        "target = \"attenuate\"\nfunction = \"attenuate_rights_mask\"\nreturn_type = \"u64\"\nrequires = \"parent <= 255 && req <= 255\"\nensures = \"((req & (~parent)) != 0 ==> result == 0) && ((req & (~parent)) == 0 ==> result == req)\"\n[params]\nparent = \"u64\"\nreq = \"u64\"\n",
    )
    .unwrap();

    let mock = MockRunner::new(
        ["lean", "leanchecker"],
        vec![
            RunOutcome {
                status: RunStatus::ToolUnavailable,
                stdout: String::new(),
                stderr: String::new(),
                elapsed_ms: 0,
            },
            RunOutcome {
                status: RunStatus::Success,
                stdout: String::from(
                    "'attenuate_rights_mask_v4_auto' depends on axioms: [propext, Lean.ofReduceBool, Lean.trustCompiler, Quot.sound]\n",
                ),
                stderr: String::new(),
                elapsed_ms: 8,
            },
            RunOutcome {
                status: RunStatus::Success,
                stdout: String::new(),
                stderr: String::new(),
                elapsed_ms: 3,
            },
            RunOutcome {
                status: RunStatus::Success,
                stdout: String::from("/opt/lean/lib\n"),
                stderr: String::new(),
                elapsed_ms: 1,
            },
            RunOutcome {
                status: RunStatus::Success,
                stdout: String::new(),
                stderr: String::new(),
                elapsed_ms: 2,
            },
        ],
    );

    let res = cmd_verify::execute_verify_with_runner_in_root(
        &mock,
        &cmd_verify::VerifyCliOpts {
            entry: elf_path,
            spec: spec_path,
            binary: None,
            residuals: None,
            manual_lean: None,
            lock: None,
            pubkey: None,
            lang: None,
            function: None,
            runner: String::from("local"),
            strict_spec: true,
            allow_partial: false,
            v4_auto: true,
            out: Some(rec_out.clone()),
            json: true,
        },
        tmp.path(),
    )
    .unwrap();
    assert_eq!(res.status, AdapterStatus::Proved, "raw={}", res.raw_output);
    assert_eq!(res.assurance_level, "V4");
    assert!(rec_out.is_file());
    let loaded = cellproof_engine::freshness::load_receipt(&rec_out).unwrap();
    assert_eq!(loaded.assurance_level, "V4");
    assert_eq!(loaded.language, "lean4");
}

#[test]
fn cpw1_client_enforces_full_payload_hmac_bundle_digest_and_strict_spec() {
    use cellproof_core::receipt::{hex_decode_exact, sha256_hex};
    use cellproof_core::wire::AssuranceLevelWire;
    use cellproof_engine::runner::daemon_client::Cpw1Client;

    let spec_body = "target = \"m\"\nlanguage = \"python\"\nfunction = \"inc\"\nreturn_type = \"int\"\nrequires = \"x >= 0 && x <= 100\"\nensures = \"result == x + 1\"\n[params]\nx = \"int\"\n";
    let spec_sha: [u8; 32] = hex_decode_exact(&sha256_hex(spec_body.as_bytes())).unwrap();
    let bundle = serde_json::json!({
        "entry_file": "src/m.py",
        "spec_file": "m.spec.toml",
        "strict_spec": true,
        "files": {
            "src/m.py": "def inc(x: int) -> int:\n    return x + 1\n",
            "m.spec.toml": spec_body,
        }
    });
    let bundle_bytes = serde_json::to_vec(&bundle).unwrap();
    let bundle_sha: [u8; 32] = hex_decode_exact(&sha256_hex(&bundle_bytes)).unwrap();

    let worker_key = b"cpw1-v011-hmac-key";
    let watch = tempfile::tempdir().unwrap();
    let req = VerifyJobRequest {
        job_id: 901,
        language: VerifyLanguage::Python,
        target_tier: VerifyTargetTier::L3Contract,
        allow_partial_manual: false,
        timeout_ms: 5000,
        spec_sha256: spec_sha,
        source_bundle_sha256: bundle_sha,
        function: String::from("inc"),
        bundle: bundle_bytes.clone(),
    };

    // 1. Valid worker key succeeds over watch-dir Cpw1Client
    let watch_bg = watch.path().to_path_buf();
    let bg = std::thread::spawn(move || {
        let mock = MockRunner::new(Vec::<String>::new(), vec![]);
        for _ in 0..80 {
            if daemon::process_watch_dir_once(&watch_bg, &mock, worker_key).unwrap_or(0) > 0 {
                break;
            }
            std::thread::sleep(std::time::Duration::from_millis(10));
        }
    });
    let client_ok = Cpw1Client::watch_dir(watch.path().to_path_buf())
        .with_worker_key(worker_key.to_vec())
        .with_timeout_ms(5000);
    let rep = client_ok.submit_verify(&req).unwrap();
    bg.join().unwrap();
    assert_eq!(rep.verdict, VerifyVerdict::Proved);
    assert_eq!(rep.assurance, AssuranceLevelWire::V2);
    assert!(rep.verify_worker_hmac(worker_key));

    // 2. Tampering `assurance` (V2 -> V4) in the reply frame is rejected by Cpw1Client!
    let watch_tamper = tempfile::tempdir().unwrap();
    let mut tampered_rep = rep.clone();
    tampered_rep.assurance = AssuranceLevelWire::V4;
    let tampered_bytes = tampered_rep.encode().unwrap();
    let watch_tamper_bg = watch_tamper.path().to_path_buf();
    let bg2 = std::thread::spawn(move || {
        let req_path = watch_tamper_bg.join("job_901.req.cpw1");
        for _ in 0..80 {
            if req_path.is_file() {
                std::fs::write(watch_tamper_bg.join("job_901.rep.cpw1"), &tampered_bytes).unwrap();
                break;
            }
            std::thread::sleep(std::time::Duration::from_millis(10));
        }
    });
    let client_tamper = Cpw1Client::watch_dir(watch_tamper.path().to_path_buf())
        .with_worker_key(worker_key.to_vec())
        .with_timeout_ms(5000);
    let err = client_tamper.submit_verify(&req).unwrap_err();
    bg2.join().unwrap();
    assert!(
        err.contains("InvalidWorkerSignature"),
        "expected InvalidWorkerSignature, got: {err}"
    );

    // 3. Wrong worker_key is rejected
    let watch_wrong = tempfile::tempdir().unwrap();
    let watch_wrong_bg = watch_wrong.path().to_path_buf();
    let bg3 = std::thread::spawn(move || {
        let mock = MockRunner::new(Vec::<String>::new(), vec![]);
        for _ in 0..80 {
            if daemon::process_watch_dir_once(&watch_wrong_bg, &mock, worker_key).unwrap_or(0) > 0 {
                break;
            }
            std::thread::sleep(std::time::Duration::from_millis(10));
        }
    });
    let client_wrong = Cpw1Client::watch_dir(watch_wrong.path().to_path_buf())
        .with_worker_key(b"wrong-key".to_vec())
        .with_timeout_ms(5000);
    let err_wrong = client_wrong.submit_verify(&req).unwrap_err();
    bg3.join().unwrap();
    assert!(err_wrong.contains("InvalidWorkerSignature"));

    // 4. Mismatched `source_bundle_sha256` fails closed with SecurityRefused
    let mut bad_bundle_req = req.clone();
    bad_bundle_req.job_id = 902;
    bad_bundle_req.source_bundle_sha256[0] ^= 0xff;
    let mock = MockRunner::new(Vec::<String>::new(), vec![]);
    let bad_b_rep_bytes =
        daemon::handle_cpw1_frame(&bad_bundle_req.encode().unwrap(), &mock, worker_key);
    let bad_b_rep = VerifyJobReply::decode(&bad_b_rep_bytes).unwrap();
    assert_eq!(bad_b_rep.verdict, VerifyVerdict::SecurityRefused);
    assert!(bad_b_rep.verify_worker_hmac(worker_key));

    // 5. `"strict_spec": true` in bundle rejects trivial WeakSpec (`ensures = "true"`)
    let weak_spec = "target = \"w\"\nlanguage = \"python\"\nfunction = \"inc\"\nreturn_type = \"int\"\nrequires = \"x >= 0 && x <= 10\"\nensures = \"true\"\n[params]\nx = \"int\"\n";
    let weak_sha: [u8; 32] = hex_decode_exact(&sha256_hex(weak_spec.as_bytes())).unwrap();
    let weak_bundle = serde_json::json!({
        "entry_file": "src/m.py",
        "spec_file": "w.spec.toml",
        "strict_spec": true,
        "files": {
            "src/m.py": "def inc(x: int) -> int:\n    return x + 1\n",
            "w.spec.toml": weak_spec,
        }
    });
    let weak_req = VerifyJobRequest {
        job_id: 903,
        language: VerifyLanguage::Python,
        target_tier: VerifyTargetTier::L3Contract,
        allow_partial_manual: false,
        timeout_ms: 5000,
        spec_sha256: weak_sha,
        source_bundle_sha256: [0u8; 32],
        function: String::from("inc"),
        bundle: serde_json::to_vec(&weak_bundle).unwrap(),
    };
    let weak_rep_bytes = daemon::handle_cpw1_frame(&weak_req.encode().unwrap(), &mock, worker_key);
    let weak_rep = VerifyJobReply::decode(&weak_rep_bytes).unwrap();
    assert_eq!(weak_rep.verdict, VerifyVerdict::VacuousSpec);
    assert!(weak_rep.verify_worker_hmac(worker_key));
}

#[test]
fn receipt_with_lock_rejects_unpinned_json_receipt_and_stale_pce_binary() {
    use cellproof_core::binary::embed_binary_proof_note;
    use cellproof_core::pce::sign_binary_pce_v2;
    use cellproof_core::receipt::unpack_elf_note;

    let tmp = tempfile::tempdir().unwrap();
    let specs = tmp.path().join(".agents/specs");
    let cfg = tmp.path().join(".cellproof");
    let src_dir = tmp.path().join("src");
    std::fs::create_dir_all(&specs).unwrap();
    std::fs::create_dir_all(&cfg).unwrap();
    std::fs::create_dir_all(&src_dir).unwrap();

    let src_ok = src_dir.join("ok.py");
    let src_unpinned = src_dir.join("rogue.py");
    std::fs::write(&src_ok, "def ok(x: int) -> int:\n    return x + 1\n").unwrap();
    std::fs::write(&src_unpinned, "def rogue(x: int) -> int:\n    return x\n").unwrap();

    let spec_ok = specs.join("ok.spec.toml");
    let spec_unpinned = specs.join("rogue.spec.toml");
    std::fs::write(&spec_ok, "function = \"ok\"\n").unwrap();
    std::fs::write(&spec_unpinned, "function = \"rogue\"\n").unwrap();

    let seed = [0x55u8; 32];
    let sk = ed25519_dalek::SigningKey::from_bytes(&seed);
    let pk = sk.verifying_key().to_bytes();
    let pub_path = cfg.join("maintainer.pub");
    let lock_path = specs.join("spec.lock");
    std::fs::write(
        &pub_path,
        format!("{}\n", cellproof_core::receipt::hex_encode(&pk)),
    )
    .unwrap();

    let lock_v1 = cellproof_core::spec_guard::SignedSpecLock::sign_ed25519(
        std::collections::BTreeMap::from([(
            String::from(".agents/specs/ok.spec.toml"),
            sha256_file(&spec_ok).unwrap(),
        )]),
        &sk,
    );
    std::fs::write(&lock_path, lock_v1.format()).unwrap();

    let mk_receipt = |src: &std::path::Path, spec: &std::path::Path, spec_rel: &str, name: &str| {
        let (file_map, closure) = compute_closure_digest(tmp.path(), &[src]).unwrap();
        ProofReceipt {
            anticheat_passed: true,
            artifact_path: None,
            artifact_sha256: None,
            assurance_level: String::from("V3"),
            language: String::from("python"),
            obligations: vec![
                ObligationRecord {
                    detail: String::new(),
                    elapsed_ms: 1,
                    function: String::from(name),
                    kind: String::from("vacuity_sat"),
                    obligation_id: format!("{name}::vacuity_sat"),
                    solver: String::from("cellproof-qfbv-cdcl"),
                    status: String::from("Proved"),
                },
                ObligationRecord {
                    detail: String::new(),
                    elapsed_ms: 1,
                    function: String::from(name),
                    kind: String::from("contract"),
                    obligation_id: format!("{name}::c"),
                    solver: String::from("cellproof-source-qfbv"),
                    status: String::from("Proved"),
                },
            ],
            proved_count: 2,
            residual_assumptions: Vec::new(),
            schema_version: 1,
            smt_seed: 42,
            source_closure_sha256: closure,
            source_files: file_map,
            spec_path: String::from(spec_rel),
            spec_sha256: sha256_file(spec).unwrap(),
            target_name: String::from(name),
            total_count: 2,
            vacuity_passed: true,
            verified_ratio: 1.0,
            verifier_tool: String::from("cellproof-source-qfbv"),
            verifier_version: String::from("0.11.0"),
        }
    };

    let rec_ok = mk_receipt(&src_ok, &spec_ok, ".agents/specs/ok.spec.toml", "ok");
    let rec_ok_path = tmp.path().join("ok.proof.json");
    std::fs::write(&rec_ok_path, rec_ok.to_pretty_json().unwrap()).unwrap();

    let rec_rogue = mk_receipt(
        &src_unpinned,
        &spec_unpinned,
        ".agents/specs/rogue.spec.toml",
        "rogue",
    );
    let rec_rogue_path = tmp.path().join("rogue.proof.json");
    std::fs::write(&rec_rogue_path, rec_rogue.to_pretty_json().unwrap()).unwrap();

    // 1. Pinned JSON receipt passes; unpinned JSON receipt fails with UnpinnedSpec
    let ok_res = cmd_receipt::check_receipt_target(
        &rec_ok_path,
        tmp.path(),
        Some(&lock_path),
        Some(&pub_path),
        Some("V2"),
        false,
    );
    assert!(ok_res.is_ok(), "unexpected error: {ok_res:?}");
    let err_json = cmd_receipt::check_receipt_target(
        &rec_rogue_path,
        tmp.path(),
        Some(&lock_path),
        Some(&pub_path),
        Some("V2"),
        false,
    )
    .unwrap_err();
    assert!(
        err_json.contains("UnpinnedSpec"),
        "expected UnpinnedSpec for unlocked JSON receipt, got: {err_json}"
    );

    // 2. Signed CPRF v2 PCE binary passes against lock_v1, then FAILS with UnpinnedSpec once spec.lock rotates!
    let mut elf = vec![0u8; 64];
    elf[0..4].copy_from_slice(b"\x7fELF");
    elf[4] = 2;
    elf[5] = 1;
    elf[6] = 1;
    elf[16..18].copy_from_slice(&3u16.to_le_bytes());
    elf[18..20].copy_from_slice(&62u16.to_le_bytes());
    let note_v1 = rec_ok.pack_elf_note().unwrap();
    let elf_v1 = embed_binary_proof_note(&elf, &note_v1).unwrap();
    let summary = unpack_elf_note(&note_v1).unwrap();
    let elf_v2 = sign_binary_pce_v2(&elf_v1, &summary, &sk).unwrap();
    let bin_path = tmp.path().join("ok.elf");
    std::fs::write(&bin_path, &elf_v2).unwrap();

    assert!(cmd_receipt::check_receipt_target(
        &bin_path,
        tmp.path(),
        Some(&lock_path),
        Some(&pub_path),
        Some("V3"),
        false,
    )
    .is_ok());

    // Rotate spec & re-sign spec.lock -> old signed PCE binary MUST now fail with UnpinnedSpec!
    std::fs::write(&spec_ok, "function = \"ok\"\n# rotated spec v2\n").unwrap();
    let lock_v2 = cellproof_core::spec_guard::SignedSpecLock::sign_ed25519(
        std::collections::BTreeMap::from([(
            String::from(".agents/specs/ok.spec.toml"),
            sha256_file(&spec_ok).unwrap(),
        )]),
        &sk,
    );
    std::fs::write(&lock_path, lock_v2.format()).unwrap();

    let err_pce = cmd_receipt::check_receipt_target(
        &bin_path,
        tmp.path(),
        Some(&lock_path),
        Some(&pub_path),
        Some("V3"),
        false,
    )
    .unwrap_err();
    assert!(
        err_pce.contains("UnpinnedSpec"),
        "expected UnpinnedSpec for rotated PCE binary, got: {err_pce}"
    );
}

#[test]
fn cli_m_of_n_cosign_and_key_revocation_end_to_end() {
    use cellproof_core::binary::embed_binary_proof_note;
    use cellproof_core::pce::sign_binary_pce_v2;
    use cellproof_core::receipt::{hex_encode, pack_elf_note_raw, unpack_elf_note};
    use ed25519_dalek::SigningKey;

    let tmp = tempfile::tempdir().unwrap();
    let specs_dir = tmp.path().join(".agents/specs");
    let cfg_dir = tmp.path().join(".cellproof");
    std::fs::create_dir_all(&specs_dir).unwrap();
    std::fs::create_dir_all(&cfg_dir).unwrap();

    let spec_path = specs_dir.join("core.spec.toml");
    std::fs::write(&spec_path, "function = \"add\"\n").unwrap();
    let lock_path = specs_dir.join("spec.lock");

    // Create 3 maintainer keys (Alice, Bob, Carol) and write all 3 into maintainer.pub
    let alice_seed = [0x11u8; 32];
    let bob_seed = [0x22u8; 32];
    let carol_seed = [0x33u8; 32];
    let sk_alice = SigningKey::from_bytes(&alice_seed);
    let sk_bob = SigningKey::from_bytes(&bob_seed);
    let sk_carol = SigningKey::from_bytes(&carol_seed);
    let pk_alice = sk_alice.verifying_key().to_bytes();
    let pk_bob = sk_bob.verifying_key().to_bytes();
    let pk_carol = sk_carol.verifying_key().to_bytes();

    let alice_key = tmp.path().join("alice.key.enc");
    let bob_key = tmp.path().join("bob.key.enc");
    std::fs::write(
        &alice_key,
        cmd_lock::encrypt_signing_seed(&alice_seed, &pk_alice, "alice-passphrase").unwrap(),
    )
    .unwrap();
    std::fs::write(
        &bob_key,
        cmd_lock::encrypt_signing_seed(&bob_seed, &pk_bob, "bob-passphrase").unwrap(),
    )
    .unwrap();

    let pub_path = cfg_dir.join("maintainer.pub");
    std::fs::write(
        &pub_path,
        format!(
            "# Multi-maintainer quorum\n{} # Alice\n{} # Bob\n{} # Carol\n",
            hex_encode(&pk_alice),
            hex_encode(&pk_bob),
            hex_encode(&pk_carol),
        ),
    )
    .unwrap();

    // 1. Alice signs spec.lock (1-of-3) -> passes threshold=1, fails threshold=2
    let env_alice = "CELLPROOF_TEST_ALICE_PASS_V13";
    let env_bob = "CELLPROOF_TEST_BOB_PASS_V13";
    std::env::set_var(env_alice, "alice-passphrase");
    std::env::set_var(env_bob, "bob-passphrase");

    assert_eq!(
        cmd_lock::run_lock_spec(
            vec![spec_path.clone()],
            lock_path.clone(),
            Some(tmp.path().to_path_buf()),
            true,
            false,
            Some(alice_key.clone()),
            None,
            Some(String::from(env_alice)),
            false,
        ),
        ExitCode::SUCCESS
    );
    assert!(cmd_lock::verify_lock_file_with_policy(
        &lock_path,
        Some(&pub_path),
        None,
        None,
        1,
        tmp.path(),
    )
    .is_ok());
    let err_1of2 = cmd_lock::verify_lock_file_with_policy(
        &lock_path,
        Some(&pub_path),
        None,
        None,
        2,
        tmp.path(),
    )
    .unwrap_err();
    assert!(
        err_1of2.contains("InsufficientSignatures"),
        "got: {err_1of2}"
    );

    // 2. Bob co-signs spec.lock -> now 2-of-3 passes threshold=2!
    assert_eq!(
        cmd_lock::run_lock_spec(
            vec![],
            lock_path.clone(),
            Some(tmp.path().to_path_buf()),
            false,
            true,
            Some(bob_key.clone()),
            None,
            Some(String::from(env_bob)),
            false,
        ),
        ExitCode::SUCCESS
    );
    assert!(cmd_lock::verify_lock_file_with_policy(
        &lock_path,
        Some(&pub_path),
        None,
        None,
        2,
        tmp.path(),
    )
    .is_ok());

    // 3. Sign a binary PCE v2 with Alice's key -> passes verify-bin before revocation
    let mut elf = vec![0u8; 64];
    elf[0..4].copy_from_slice(b"\x7fELF");
    elf[4] = 2;
    elf[5] = 1;
    elf[6] = 1;
    elf[16..18].copy_from_slice(&3u16.to_le_bytes());
    elf[18..20].copy_from_slice(&62u16.to_le_bytes());
    let v1_note =
        pack_elf_note_raw("V3", true, true, false, 1, 1, &[0x11; 32], &[0x22; 16]).unwrap();
    let elf_v1 = embed_binary_proof_note(&elf, &v1_note).unwrap();
    let elf_v2 =
        sign_binary_pce_v2(&elf_v1, &unpack_elf_note(&v1_note).unwrap(), &sk_alice).unwrap();
    let bin_path = tmp.path().join("signed.elf");
    std::fs::write(&bin_path, &elf_v2).unwrap();
    assert!(cmd_binary::verify_binary_pce_file(&bin_path, &pub_path, Some("V3"), false).is_ok());

    // 4. Revoke Alice's key via `revoke-key` into `.cellproof/revoked.pub`
    let revoked_path = cfg_dir.join("revoked.pub");
    assert_eq!(
        cmd_lock::run_revoke_key(
            Some(hex_encode(&pk_alice)),
            None,
            revoked_path.clone(),
            Some(String::from("compromised laptop")),
        ),
        ExitCode::SUCCESS
    );

    // 5. Auto-discovered `.cellproof/revoked.pub` now rejects BOTH 2-of-3 spec.lock AND Alice's PCE binary!
    let err_rev_lock = cmd_lock::verify_lock_file_with_policy(
        &lock_path,
        Some(&pub_path),
        None,
        None,
        2,
        tmp.path(),
    )
    .unwrap_err();
    assert!(
        err_rev_lock.contains("RevokedSigner"),
        "got: {err_rev_lock}"
    );

    let err_rev_bin =
        cmd_binary::verify_binary_pce_file(&bin_path, &pub_path, Some("V3"), false).unwrap_err();
    assert!(
        err_rev_bin.contains("RevokedPceSigner"),
        "got: {err_rev_bin}"
    );

    // 6. Spec-Guard PreToolUse MUST block AI agents from invoking `cellproof revoke-key`
    assert!(cmd_gate::evaluate_pre_tool_payload(
        r#"{"tool_name":"Bash","tool_input":{"command":"cellproof revoke-key --revoked-file .cellproof/revoked.pub --pubkey-hex 00"}}"#
    )
    .is_err());

    std::env::remove_var(env_alice);
    std::env::remove_var(env_bob);
}

#[test]
fn doctor_cli_reports_healthy_workspace_and_detects_tampered_spec() {
    use cellproof_core::receipt::hex_encode;
    use cellproof_core::spec_guard::SignedSpecLock;
    use ed25519_dalek::SigningKey;

    let tmp = tempfile::tempdir().unwrap();
    let specs_dir = tmp.path().join(".agents/specs");
    let cfg_dir = tmp.path().join(".cellproof");
    std::fs::create_dir_all(&specs_dir).unwrap();
    std::fs::create_dir_all(&cfg_dir).unwrap();

    let spec = specs_dir.join("add.spec.toml");
    std::fs::write(&spec, "function = \"add\"\n").unwrap();
    let sk = SigningKey::from_bytes(&[0x77u8; 32]);
    let pk = sk.verifying_key().to_bytes();
    std::fs::write(
        cfg_dir.join("maintainer.pub"),
        format!("{}\n", hex_encode(&pk)),
    )
    .unwrap();

    let lock = SignedSpecLock::sign_ed25519(
        std::collections::BTreeMap::from([(
            String::from(".agents/specs/add.spec.toml"),
            cellproof_engine::freshness::sha256_file(&spec).unwrap(),
        )]),
        &sk,
    );
    std::fs::write(specs_dir.join("spec.lock"), lock.format()).unwrap();

    let ok_rep = cmd_doctor::evaluate_doctor(tmp.path());
    assert!(ok_rep.ok, "expected healthy doctor report: {ok_rep:?}");
    assert!(ok_rep
        .checks
        .iter()
        .any(|c| c.id == "spec_guard_lock" && c.status == "ok"));
    assert!(ok_rep
        .checks
        .iter()
        .any(|c| c.id == "builtin_engine" && c.status == "ok"));

    // Tamper with spec without re-signing -> doctor MUST fail closed!
    std::fs::write(&spec, "function = \"add\"\n# tampered\n").unwrap();
    let bad_rep = cmd_doctor::evaluate_doctor(tmp.path());
    assert!(!bad_rep.ok, "doctor must fail on tampered locked spec");
    assert!(bad_rep
        .checks
        .iter()
        .any(|c| c.id == "spec_guard_lock" && c.status == "fail"));
}

#[test]
fn v014_v016_fail_closed_lock_multifn_explain_cegis_and_sandbox() {
    use cellproof_core::receipt::hex_encode;
    use cellproof_core::spec_guard::SignedSpecLock;
    use ed25519_dalek::SigningKey;

    let tmp = tempfile::tempdir().unwrap();
    let specs = tmp.path().join(".agents/specs");
    let cfg = tmp.path().join(".cellproof");
    std::fs::create_dir_all(&specs).unwrap();
    std::fs::create_dir_all(&cfg).unwrap();

    let spec_a = specs.join("multi.spec.toml");
    let spec_unpinned = specs.join("rogue.spec.toml");
    let src_py = tmp.path().join("multi.py");
    std::fs::write(
        &src_py,
        "def inc(x: int) -> int:\n    return x + 1\n\ndef dec(x: int) -> int:\n    return x + 99\n",
    )
    .unwrap();
    std::fs::write(
        &spec_a,
        r#"target = "multi"
language = "python"

[[functions]]
function = "inc"
return_type = "int"
requires = "x >= 0 && x <= 10"
ensures = "result == x + 1"
[functions.params]
x = "int"

[[functions]]
function = "dec"
return_type = "int"
requires = "x >= 1 && x <= 10"
ensures = "result == x - 1"
[functions.params]
x = "int"
"#,
    )
    .unwrap();
    std::fs::write(&spec_unpinned, "function = \"inc\"\n").unwrap();

    let sk = SigningKey::from_bytes(&[0x91u8; 32]);
    let pk = sk.verifying_key().to_bytes();
    let lock = SignedSpecLock::sign_ed25519(
        std::collections::BTreeMap::from([(
            String::from(".agents/specs/multi.spec.toml"),
            sha256_file(&spec_a).unwrap(),
        )]),
        &sk,
    );
    let lock_path = specs.join("spec.lock");
    std::fs::write(&lock_path, lock.format()).unwrap();

    // 1. Missing `.cellproof/maintainer.pub` MUST fail closed (`MissingPubKey`)!
    let err_missing_pk =
        cmd_lock::verify_lock_file_with_policy(&lock_path, None, None, None, 1, tmp.path())
            .unwrap_err();
    assert!(
        err_missing_pk.contains("MissingPubKey"),
        "expected MissingPubKey, got: {err_missing_pk}"
    );

    // Install maintainer.pub -> pinned spec passes, unpinned spec fails with UnpinnedSpec!
    std::fs::write(cfg.join("maintainer.pub"), format!("{}\n", hex_encode(&pk))).unwrap();
    assert!(cmd_lock::enforce_workspace_lock_policy(
        tmp.path(),
        Some(&lock_path),
        None,
        None,
        None,
        &[spec_a.as_path()],
    )
    .is_ok());
    let err_unpinned = cmd_lock::enforce_workspace_lock_policy(
        tmp.path(),
        Some(&lock_path),
        None,
        None,
        None,
        &[spec_unpinned.as_path()],
    )
    .unwrap_err();
    assert!(
        err_unpinned.contains("UnpinnedSpec"),
        "expected UnpinnedSpec, got: {err_unpinned}"
    );

    // 2. Multi-function `explain-spec` returns all functions and respects `--fn` filter
    let mock = MockRunner::new(Vec::<String>::new(), vec![]);
    let ex_all = cmd_explain::explain_spec_with_runner(&mock, &spec_a, 2).unwrap();
    assert_eq!(ex_all.functions.len(), 2);
    assert_eq!(ex_all.functions[0].function, "inc");
    assert_eq!(ex_all.functions[1].function, "dec");
    let ex_one =
        cmd_explain::explain_spec_with_runner_filtered(&mock, &spec_a, Some("dec"), 2).unwrap();
    assert_eq!(ex_one.functions.len(), 1);
    assert_eq!(ex_one.function, "dec");

    // 3. Multi-function `cegis diagnose` catches bug in SECOND function `dec` even though `inc` passes!
    let pkt = cmd_cegis::execute_cegis_diagnose_with_runner_in_root(
        &mock,
        &cmd_cegis::CegisDiagnoseCliOpts {
            entry: src_py,
            spec: spec_a.clone(),
            binary: None,
            lock: Some(lock_path.clone()),
            pubkey: None,
            lang: Some(String::from("python")),
            function: None,
            strict_spec: false,
            iteration: 1,
            max_iters: 3,
            json: true,
        },
        tmp.path(),
    )
    .unwrap();
    assert_eq!(
        pkt.status,
        cellproof_engine::cegis::CegisFailureClass::Counterexample
    );
    assert_eq!(pkt.function, "dec");

    // 4. `cellproof sandbox`: clean command passes; command tampering protected file fails closed!
    let clean_rep = cmd_sandbox::execute_sandbox(&cmd_sandbox::SandboxCliOpts {
        root: tmp.path().to_path_buf(),
        strict: false,
        json: true,
        command: vec![String::from("true")],
    })
    .unwrap();
    assert!(
        clean_rep.ok && clean_rep.violation.is_none(),
        "{clean_rep:?}"
    );

    // Attempt to create a rogue file inside `.agents/specs` under sandbox
    let rogue_cmd = if cfg!(windows) {
        vec![
            String::from("cmd"),
            String::from("/C"),
            String::from("echo pwn > .agents\\specs\\injected.spec.toml"),
        ]
    } else {
        vec![
            String::from("sh"),
            String::from("-c"),
            String::from("echo pwn > .agents/specs/injected.spec.toml"),
        ]
    };
    let tamper_rep = cmd_sandbox::execute_sandbox(&cmd_sandbox::SandboxCliOpts {
        root: tmp.path().to_path_buf(),
        strict: false,
        json: true,
        command: rogue_cmd,
    })
    .unwrap();
    // Either OS bwrap/sandbox-exec blocked the write (exit != 0, ok == false) OR post-run attestation flagged ProtectedPathMutated!
    assert!(
        !tamper_rep.ok || tamper_rep.violation.is_some(),
        "sandbox must block or catch mutation under .agents/specs: {tamper_rep:?}"
    );
}

#[test]
fn check_changed_git_diff_and_shared_proof_cache_work_fail_closed() {
    let tmp = tempfile::tempdir().unwrap();
    let cache_tmp = tempfile::tempdir().unwrap();
    let root = tmp.path();
    std::fs::create_dir_all(root.join("src")).unwrap();
    std::fs::create_dir_all(root.join(".agents/specs")).unwrap();

    std::fs::write(
        root.join("src/a.py"),
        "def inc_a(x: int) -> int:\n    return x + 1\n",
    )
    .unwrap();
    std::fs::write(
        root.join("src/b.py"),
        "def inc_b(x: int) -> int:\n    return x + 2\n",
    )
    .unwrap();
    std::fs::write(
        root.join(".agents/specs/a.spec.toml"),
        "target = \"a\"\nlanguage = \"python\"\nentry = \"src/a.py\"\nfunction = \"inc_a\"\nreturn_type = \"int\"\nrequires = \"x >= 0 && x <= 100\"\nensures = \"result == x + 1\"\n\n[params]\nx = \"int\"\n",
    )
    .unwrap();
    std::fs::write(
        root.join(".agents/specs/b.spec.toml"),
        "target = \"b\"\nlanguage = \"python\"\nentry = \"src/b.py\"\nfunction = \"inc_b\"\nreturn_type = \"int\"\nrequires = \"x >= 0 && x <= 100\"\nensures = \"result == x + 2\"\n\n[params]\nx = \"int\"\n",
    )
    .unwrap();
    std::fs::write(
        root.join("cellproof.toml"),
        "[workspace]\nname = \"cas-changed-test\"\nrequire = \"V2\"\nstrict_spec = true\n\n[[target]]\nname = \"a\"\nentry = \"src/a.py\"\nspec = \".agents/specs/a.spec.toml\"\nlanguage = \"python\"\n\n[[target]]\nname = \"b\"\nentry = \"src/b.py\"\nspec = \".agents/specs/b.spec.toml\"\nlanguage = \"python\"\n",
    )
    .unwrap();

    let mock = MockRunner::new(Vec::<String>::new(), vec![]);
    let base_opts = cmd_check::CheckCliOpts {
        manifest: None,
        root: root.to_path_buf(),
        require: None,
        force: false,
        sign: false,
        key: None,
        passphrase_env: None,
        passphrase_stdin: false,
        allow_partial: false,
        strict_spec: true,
        changed: false,
        base: None,
        cache_dir: Some(cache_tmp.path().to_path_buf()),
        jobs: Some(2),
        format: String::from("json"),
        watch: false,
        poll_ms: 100,
        max_cycles: None,
        json: true,
    };

    // 1. Cold run populates shared CAS proof cache
    let rep1 = cmd_check::execute_check_with_runner(&mock, &base_opts, None).unwrap();
    assert!(rep1.ok, "cold run failed: {:?}", rep1.targets);
    assert_eq!(rep1.cached_targets, 0);

    // 2. Delete local receipts; shared CAS cache restores BOTH targets cleanly (< 1 ms)
    std::fs::remove_dir_all(root.join(".agents/receipts")).unwrap();
    let rep_cas = cmd_check::execute_check_with_runner(&mock, &base_opts, None).unwrap();
    assert!(rep_cas.ok, "CAS restore failed: {:?}", rep_cas.targets);
    assert_eq!(rep_cas.cached_targets, 2);
    assert!(
        rep_cas.targets[0].detail.contains("shared proof-cache hit"),
        "{}",
        rep_cas.targets[0].detail
    );

    // 3. Initialize git repo, commit workspace + receipts, modify only `src/a.py`
    let git_ok = std::process::Command::new("git")
        .arg("-C")
        .arg(root)
        .args(["init", "-q"])
        .status()
        .is_ok_and(|s| s.success());
    if git_ok {
        let _ = std::process::Command::new("git")
            .arg("-C")
            .arg(root)
            .args(["config", "user.email", "ci@cellproof.local"])
            .status();
        let _ = std::process::Command::new("git")
            .arg("-C")
            .arg(root)
            .args(["config", "user.name", "CellProof CI"])
            .status();
        let _ = std::process::Command::new("git")
            .arg("-C")
            .arg(root)
            .args(["add", "."])
            .status();
        let _ = std::process::Command::new("git")
            .arg("-C")
            .arg(root)
            .args(["commit", "-q", "-m", "initial"])
            .status();

        // Modify only `src/a.py` (still satisfies `result == x + 1`), run `--changed --force`:
        // target `a` MUST re-verify (`cached == false`), unaffected target `b` MUST stay cached!
        std::fs::write(
            root.join("src/a.py"),
            "def inc_a(x: int) -> int:\n    y = x + 1\n    return y\n",
        )
        .unwrap();
        let changed_opts = cmd_check::CheckCliOpts {
            force: true,
            changed: true,
            base: Some(String::from("HEAD")),
            cache_dir: None,
            ..base_opts
        };
        let rep_ch = cmd_check::execute_check_with_runner(&mock, &changed_opts, None).unwrap();
        assert!(rep_ch.ok, "changed run failed: {:?}", rep_ch.targets);
        assert_eq!(rep_ch.targets[0].name, "a");
        assert!(
            !rep_ch.targets[0].cached,
            "modified target a must re-verify"
        );
        assert_eq!(rep_ch.targets[1].name, "b");
        assert!(
            rep_ch.targets[1].cached,
            "unchanged target b must stay cached"
        );

        // 4. Reject git option-injection `--base -bad`
        let bad_base_opts = cmd_check::CheckCliOpts {
            base: Some(String::from("--output=/tmp/pwn")),
            ..changed_opts
        };
        assert!(
            cmd_check::execute_check_with_runner(&mock, &bad_base_opts, None).is_err(),
            "flag-like --base must be rejected"
        );
    }
}

#[test]
fn cli_hunt_and_fuzz_end_to_end_sarif_and_v1_cap() {
    use cellproof_engine::bug_hunt::render_hunt_sarif;
    use cellproof_engine::source_fuzz::FuzzVerdict;

    let tmp = tempfile::tempdir().unwrap();
    let rs_file = tmp.path().join("demo.rs");
    std::fs::write(
        &rs_file,
        concat!(
            "pub fn safe_double(x: u32) -> u64 {\n",
            "    (x as u64) * 2\n",
            "}\n",
            "pub fn buggy_div(a: u64, b: u64) -> u64 {\n",
            "    a / b\n",
            "}\n",
        ),
    )
    .unwrap();

    // 1. `cellproof hunt`: finds `buggy_div` at exact line 5, proves `safe_double`, emits SARIF 2.1.0
    let hunt_rep = cmd_hunt::execute_hunt(&cmd_hunt::HuntCliOpts {
        paths: vec![rs_file],
        lang: None,
        function: None,
        unwind: 16,
        timeout_ms: 8_000,
        jobs: Some(1),
        format: String::from("sarif"),
        json: false,
    })
    .unwrap();
    assert!(!hunt_rep.ok);
    assert_eq!(hunt_rep.verified_safe, 1);
    assert_eq!(hunt_rep.bugs_found, 1);
    assert_eq!(hunt_rep.findings[0].function, "buggy_div");
    assert_eq!(hunt_rep.findings[0].line, 5);
    assert_eq!(hunt_rep.findings[0].bug_class, "DivisionByZero");

    let sarif: serde_json::Value = serde_json::from_str(&render_hunt_sarif(&hunt_rep)).unwrap();
    assert_eq!(sarif["version"].as_str(), Some("2.1.0"));
    assert_eq!(sarif["runs"][0]["results"].as_array().unwrap().len(), 1);
    assert_eq!(
        sarif["runs"][0]["results"][0]["locations"][0]["physicalLocation"]["region"]["startLine"]
            .as_u64(),
        Some(5)
    );

    // 2. `cellproof fuzz`: Python spec-guided fuzzing passes strictly at `V1` (NEVER `V2+`),
    //    and catches postcondition violations at `V0`.
    let py_ok = tmp.path().join("ok_math.py");
    std::fs::write(&py_ok, "def add1(x: int) -> int:\n    return x + 1\n").unwrap();
    let py_spec = tmp.path().join("ok_math.spec.toml");
    std::fs::write(
        &py_spec,
        "target = \"ok_math\"\nlanguage = \"python\"\nfunction = \"add1\"\nreturn_type = \"int\"\nrequires = \"x >= 0 && x <= 1000\"\nensures = \"result == x + 1\"\n[params]\nx = \"int\"\n",
    )
    .unwrap();
    let fuzz_ok = cmd_fuzz::execute_fuzz(&cmd_fuzz::FuzzCliOpts {
        entry: py_ok,
        spec: Some(py_spec.clone()),
        function: Some(String::from("add1")),
        lang: Some(String::from("python")),
        runs: 100,
        seed: 0xce11_0020,
        sanitizer: String::from("auto"),
        json: true,
    })
    .unwrap();
    if fuzz_ok.verdict != FuzzVerdict::SkippedToolUnavailable {
        assert!(fuzz_ok.ok);
        assert_eq!(fuzz_ok.assurance_level, "V1");
        assert_eq!(fuzz_ok.verdict, FuzzVerdict::DynamicPassed);
    }

    let py_bad = tmp.path().join("bad_math.py");
    std::fs::write(&py_bad, "def add1(x: int) -> int:\n    return x + 2\n").unwrap();
    let fuzz_bad = cmd_fuzz::execute_fuzz(&cmd_fuzz::FuzzCliOpts {
        entry: py_bad,
        spec: Some(py_spec),
        function: Some(String::from("add1")),
        lang: Some(String::from("python")),
        runs: 50,
        seed: 0xce11_0020,
        sanitizer: String::from("auto"),
        json: true,
    })
    .unwrap();
    if fuzz_bad.verdict != FuzzVerdict::SkippedToolUnavailable {
        assert!(!fuzz_bad.ok);
        assert_eq!(fuzz_bad.assurance_level, "V0");
        assert_eq!(fuzz_bad.verdict, FuzzVerdict::Counterexample);
    }
}

#[test]
fn v025_cli_binary_hunt_and_inspect_bin_hunt_end_to_end() {
    let tmp = tempfile::tempdir().unwrap();
    // Synthetic ELF64 x86_64 with two functions:
    //  - `safe_inc`: `mov rax, rdi; add rax, 1; ret` -> VerifiedSafe
    //  - `bad_div`:  `mov rax, rdi; xor edx, edx; div rsi; ret` -> BugFound (DivisionByZero)
    let safe_code: &[u8] = &[0x48, 0x89, 0xf8, 0x48, 0x83, 0xc0, 0x01, 0xc3];
    let bad_code: &[u8] = &[0x48, 0x89, 0xf8, 0x31, 0xd2, 0x48, 0xf7, 0xf6, 0xc3];
    let mut text = Vec::new();
    text.extend_from_slice(safe_code);
    text.extend_from_slice(bad_code);

    let mut elf = vec![0u8; 64];
    elf[0..4].copy_from_slice(b"\x7fELF");
    elf[4] = 2;
    elf[5] = 1;
    elf[6] = 1;
    elf[16..18].copy_from_slice(&3u16.to_le_bytes());
    elf[18..20].copy_from_slice(&62u16.to_le_bytes());
    elf[20..24].copy_from_slice(&1u32.to_le_bytes());
    elf[52..54].copy_from_slice(&64u16.to_le_bytes());
    elf[58..60].copy_from_slice(&64u16.to_le_bytes());
    elf[60..62].copy_from_slice(&5u16.to_le_bytes());
    elf[62..64].copy_from_slice(&4u16.to_le_bytes());
    let text_off = elf.len();
    elf.extend_from_slice(&text);
    let strtab = b"\0safe_inc\0bad_div\0";
    let str_off = elf.len();
    elf.extend_from_slice(strtab);
    let mut symtab = vec![0u8; 24];
    let mut s1 = [0u8; 24];
    s1[0..4].copy_from_slice(&1u32.to_le_bytes());
    s1[4] = 0x12;
    s1[6..8].copy_from_slice(&1u16.to_le_bytes());
    s1[8..16].copy_from_slice(&0x1000u64.to_le_bytes());
    s1[16..24].copy_from_slice(&(safe_code.len() as u64).to_le_bytes());
    symtab.extend_from_slice(&s1);
    let mut s2 = [0u8; 24];
    s2[0..4].copy_from_slice(&10u32.to_le_bytes());
    s2[4] = 0x12;
    s2[6..8].copy_from_slice(&1u16.to_le_bytes());
    s2[8..16].copy_from_slice(&((0x1000 + safe_code.len()) as u64).to_le_bytes());
    s2[16..24].copy_from_slice(&(bad_code.len() as u64).to_le_bytes());
    symtab.extend_from_slice(&s2);
    let sym_off = elf.len();
    elf.extend_from_slice(&symtab);
    let shstr = b"\0.text\0.symtab\0.strtab\0.shstrtab\0";
    let shstr_off = elf.len();
    elf.extend_from_slice(shstr);
    let shoff = elf.len();
    elf[40..48].copy_from_slice(&(shoff as u64).to_le_bytes());
    let mk_sh = |nm: u32, ty: u32, fl: u64, va: u64, off: usize, sz: usize, lnk: u32, esz: u64| {
        let mut h = [0u8; 64];
        h[0..4].copy_from_slice(&nm.to_le_bytes());
        h[4..8].copy_from_slice(&ty.to_le_bytes());
        h[8..16].copy_from_slice(&fl.to_le_bytes());
        h[16..24].copy_from_slice(&va.to_le_bytes());
        h[24..32].copy_from_slice(&(off as u64).to_le_bytes());
        h[32..40].copy_from_slice(&(sz as u64).to_le_bytes());
        h[40..44].copy_from_slice(&lnk.to_le_bytes());
        h[56..64].copy_from_slice(&esz.to_le_bytes());
        h
    };
    elf.extend_from_slice(&[0u8; 64]);
    elf.extend_from_slice(&mk_sh(1, 1, 0x6, 0x1000, text_off, text.len(), 0, 0));
    elf.extend_from_slice(&mk_sh(7, 2, 0, 0, sym_off, symtab.len(), 3, 24));
    elf.extend_from_slice(&mk_sh(15, 3, 0, 0, str_off, strtab.len(), 0, 0));
    elf.extend_from_slice(&mk_sh(23, 3, 0, 0, shstr_off, shstr.len(), 0, 0));

    let bin_path = tmp.path().join("sample.elf");
    std::fs::write(&bin_path, &elf).unwrap();

    // 1. `cellproof hunt <binary>` auto-detects ELF64 and reports VerifiedSafe + DivisionByZero
    let hunt_rep = cmd_hunt::execute_hunt(&cmd_hunt::HuntCliOpts {
        paths: vec![bin_path.clone()],
        lang: None,
        function: None,
        unwind: 16,
        timeout_ms: 8_000,
        jobs: Some(1),
        format: String::from("json"),
        json: true,
    })
    .unwrap();
    assert!(!hunt_rep.ok);
    assert_eq!(hunt_rep.files_scanned, 1);
    assert_eq!(hunt_rep.verified_safe, 1);
    assert_eq!(hunt_rep.bugs_found, 1);
    assert_eq!(hunt_rep.findings[0].function, "bad_div");
    assert_eq!(hunt_rep.findings[0].bug_class, "DivisionByZero");
    assert_eq!(
        hunt_rep.findings[0]
            .counterexample_inputs
            .get("arg1")
            .map(String::as_str),
        Some("0")
    );

    // 2. `cellproof inspect-bin <binary> --hunt --json` returns combined B1 + Hunt JSON
    let insp = cmd_binary::execute_inspect_bin(&cmd_binary::InspectBinOpts {
        binary: bin_path,
        function: Some(String::from("safe_inc")),
        spec: None,
        target: Some(String::from("linux-x64")),
        require_hardening: true,
        strict_spec: false,
        hunt: true,
        unwind: 16,
        runner: String::from("local"),
        json: true,
    })
    .unwrap();
    assert_eq!(insp["ok"].as_bool(), Some(true));
    assert_eq!(insp["hunt"]["verified_safe"].as_u64(), Some(1));
    assert_eq!(insp["hunt"]["bugs_found"].as_u64(), Some(0));
}
