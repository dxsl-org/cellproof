// SPDX-License-Identifier: Apache-2.0 OR MIT
//! `cellproof doctor`: One-command workspace security, Spec-Guard, receipt coverage,
//! agent hook, and toolchain diagnostic check.

use std::path::{Path, PathBuf};
use std::process::ExitCode;

use serde::Serialize;

use crate::cmd_check::CellProofManifest;
use crate::cmd_gate::evaluate_stop_gate;
use crate::cmd_lock::{read_revoked_pubkeys, read_trusted_pubkeys, verify_lock_file_with_policy};
use crate::cmd_toolchain::collect_toolchain_status;

#[derive(Clone, Debug, Serialize)]
pub struct DoctorCheck {
    pub id: &'static str,
    pub status: &'static str, // "ok" | "warn" | "fail"
    pub summary: String,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub remediation: Option<String>,
}

#[derive(Clone, Debug, Serialize)]
pub struct DoctorReport {
    pub ok: bool,
    pub version: &'static str,
    pub root: String,
    pub checks: Vec<DoctorCheck>,
}

pub fn evaluate_doctor(root: &Path) -> DoctorReport {
    let mut checks = Vec::new();

    // 1. Workspace manifest / spec discovery
    let manifest_path = root.join("cellproof.toml");
    let mut parsed_manifest: Option<CellProofManifest> = None;
    let mut lock_threshold = 1usize;
    let mut min_require = String::from("V2");
    if manifest_path.is_file() {
        match std::fs::read_to_string(&manifest_path)
            .map_err(|e| format!("cannot read cellproof.toml: {e}"))
            .and_then(|s| {
                toml::from_str::<CellProofManifest>(&s)
                    .map_err(|e| format!("invalid cellproof.toml: {e}"))
            }) {
            Ok(m) => {
                lock_threshold = m.workspace.threshold.unwrap_or(1).max(1);
                if let Some(r) = &m.workspace.require {
                    min_require = r.clone();
                }
                checks.push(DoctorCheck {
                    id: "workspace_config",
                    status: "ok",
                    summary: format!(
                        "cellproof.toml valid ({} target(s), require={}, threshold={})",
                        m.targets.len(),
                        min_require,
                        lock_threshold
                    ),
                    remediation: None,
                });
                parsed_manifest = Some(m);
            }
            Err(err) => {
                checks.push(DoctorCheck {
                    id: "workspace_config",
                    status: "fail",
                    summary: err,
                    remediation: Some(String::from("Fix TOML syntax in cellproof.toml")),
                });
            }
        }
    } else if root.join(".agents/specs").is_dir() {
        let count = std::fs::read_dir(root.join(".agents/specs"))
            .ok()
            .into_iter()
            .flatten()
            .flatten()
            .filter(|e| {
                e.path()
                    .file_name()
                    .and_then(|n| n.to_str())
                    .is_some_and(|n| n.ends_with(".spec.toml"))
            })
            .count();
        checks.push(DoctorCheck {
            id: "workspace_config",
            status: if count > 0 { "ok" } else { "warn" },
            summary: format!("no cellproof.toml; found {count} spec(s) in .agents/specs/"),
            remediation: (count == 0)
                .then(|| String::from("Run `cellproof init <lang>` to scaffold a workspace")),
        });
    } else {
        checks.push(DoctorCheck {
            id: "workspace_config",
            status: "warn",
            summary: String::from("no cellproof.toml or .agents/specs/ found"),
            remediation: Some(String::from(
                "Run `cellproof init <rust|zig|c|cpp|python|typescript>`",
            )),
        });
    }

    // 2. Spec-Guard lock, multi-maintainer keys, and revocation list
    let lock_path = parsed_manifest
        .as_ref()
        .and_then(|m| m.workspace.lock.as_deref())
        .map(|p| {
            if p.is_absolute() {
                p.to_path_buf()
            } else {
                root.join(p)
            }
        })
        .unwrap_or_else(|| root.join(".agents/specs/spec.lock"));
    let pubkey_path = parsed_manifest
        .as_ref()
        .and_then(|m| m.workspace.pubkey.as_deref())
        .map(|p| {
            if p.is_absolute() {
                p.to_path_buf()
            } else {
                root.join(p)
            }
        })
        .unwrap_or_else(|| root.join(".cellproof/maintainer.pub"));
    let revoked_explicit = parsed_manifest
        .as_ref()
        .and_then(|m| m.workspace.revoked.as_deref())
        .map(|p| {
            if p.is_absolute() {
                p.to_path_buf()
            } else {
                root.join(p)
            }
        });

    if lock_path.is_file() {
        if !pubkey_path.is_file() {
            checks.push(DoctorCheck {
                id: "spec_guard_lock",
                status: "fail",
                summary: format!(
                    "{} exists without trusted {}",
                    lock_path.display(),
                    pubkey_path.display()
                ),
                remediation: Some(String::from(
                    "Commit `.cellproof/maintainer.pub` generated by `cellproof keygen`",
                )),
            });
        } else {
            let trusted_n = read_trusted_pubkeys(&pubkey_path)
                .map(|v| v.len())
                .unwrap_or(0);
            let revoked_n =
                read_revoked_pubkeys(revoked_explicit.as_deref(), Some(&pubkey_path), root)
                    .map(|v| v.len())
                    .unwrap_or(0);
            match verify_lock_file_with_policy(
                &lock_path,
                Some(&pubkey_path),
                None,
                revoked_explicit.as_deref(),
                lock_threshold,
                root,
            ) {
                Ok(entries) => checks.push(DoctorCheck {
                    id: "spec_guard_lock",
                    status: "ok",
                    summary: format!(
                        "spec.lock verified ({} spec(s), {trusted_n} trusted key(s), {revoked_n} revoked, threshold={lock_threshold})",
                        entries.len()
                    ),
                    remediation: None,
                }),
                Err(err) => checks.push(DoctorCheck {
                    id: "spec_guard_lock",
                    status: "fail",
                    summary: err,
                    remediation: Some(String::from(
                        "Re-sign specs with `cellproof lock-spec --sign` (and `--cosign` for M-of-N quorum)",
                    )),
                }),
            }
        }
    } else {
        checks.push(DoctorCheck {
            id: "spec_guard_lock",
            status: "warn",
            summary: String::from("no signed .agents/specs/spec.lock found"),
            remediation: Some(String::from(
                "Run `cellproof keygen` and `cellproof lock-spec --sign .agents/specs/*.spec.toml`",
            )),
        });
    }

    // 3. Receipt freshness & 1-to-1 locked spec coverage
    if lock_path.is_file() && pubkey_path.is_file() {
        let receipts_dir = parsed_manifest
            .as_ref()
            .and_then(|m| m.workspace.receipts_dir.as_deref())
            .map(|p| {
                if p.is_absolute() {
                    p.to_path_buf()
                } else {
                    root.join(p)
                }
            });
        match evaluate_stop_gate(
            root,
            Some(&lock_path),
            Some(&pubkey_path),
            receipts_dir.as_deref(),
            &min_require,
        ) {
            Ok(msg) => checks.push(DoctorCheck {
                id: "receipt_coverage",
                status: "ok",
                summary: msg,
                remediation: None,
            }),
            Err(err) => checks.push(DoctorCheck {
                id: "receipt_coverage",
                status: "warn",
                summary: err,
                remediation: Some(String::from(
                    "Run `cellproof check` to refresh ProofReceipts for all locked specs",
                )),
            }),
        }
    } else {
        checks.push(DoctorCheck {
            id: "receipt_coverage",
            status: "warn",
            summary: String::from("skipped 1-to-1 coverage check (no active signed spec.lock)"),
            remediation: None,
        });
    }

    // 4. Agent & Git Spec-Guard hooks (aligned with `cellproof agent install`)
    let mut installed_hooks = Vec::new();
    let hook_groups: &[(&str, &[&str])] = &[
        ("git-pre-commit", &[".git/hooks/pre-commit"]),
        ("haily", &[".agents/hooks/haily-hooks.json"]),
        (
            "claude",
            &[
                ".claude/settings.json",
                ".claude/hooks/cellproof-settings.json",
            ],
        ),
        (
            "cursor",
            &[".cursor/hooks.json", ".cursor/rules/cellproof.mdc"],
        ),
        ("omy", &[".omy/hooks/cellproof.json", ".omy/hooks.json"]),
        (
            "opencode",
            &[
                ".opencode/hooks/cellproof.json",
                ".opencode/plugins/cellproof-spec-guard.js",
            ],
        ),
        (
            "cellos",
            &[
                ".cellproof/cellos.toml",
                ".cellproof/cellos-spec-guard.toml",
            ],
        ),
    ];
    for (label, candidates) in hook_groups {
        if candidates.iter().any(|rel| root.join(rel).is_file()) {
            installed_hooks.push(*label);
        }
    }
    if installed_hooks.is_empty() {
        checks.push(DoctorCheck {
            id: "agent_hooks",
            status: "warn",
            summary: String::from("no Spec-Guard agent or git hooks detected in workspace"),
            remediation: Some(String::from(
                "Run `cellproof agent install --target all` to install cross-platform Spec-Guard hooks",
            )),
        });
    } else {
        checks.push(DoctorCheck {
            id: "agent_hooks",
            status: "ok",
            summary: format!("detected hooks: {}", installed_hooks.join(", ")),
            remediation: None,
        });
    }

    // 5. Built-in Zero-External-Tool Verification Engine
    checks.push(DoctorCheck {
        id: "builtin_engine",
        status: "ok",
        summary: String::from(
            "cellproof-qfbv-cdcl+rup (independent RUP checker), cellproof-source-qfbv (V2), cellproof-binary-b2 (V3 68-bit) ready",
        ),
        remediation: None,
    });

    // 6. External compilers & provers
    let tc = collect_toolchain_status();
    let avail_compilers: Vec<&str> = tc
        .zero_llvm_tools
        .iter()
        .chain(tc.compilers.iter())
        .filter(|t| t.available)
        .map(|t| t.name)
        .collect();
    let avail_verifiers: Vec<&str> = tc
        .verifiers
        .iter()
        .filter(|t| t.available)
        .map(|t| t.name)
        .collect();
    checks.push(DoctorCheck {
        id: "external_toolchains",
        status: "ok",
        summary: format!(
            "host={}, compilers=[{}], external_provers=[{}]",
            tc.host_target,
            if avail_compilers.is_empty() {
                String::from("none")
            } else {
                avail_compilers.join(", ")
            },
            if avail_verifiers.is_empty() {
                String::from("none; offline V2/V3 built-in active")
            } else {
                avail_verifiers.join(", ")
            }
        ),
        remediation: None,
    });

    let ok = !checks.iter().any(|c| c.status == "fail");
    DoctorReport {
        ok,
        version: env!("CARGO_PKG_VERSION"),
        root: root.to_string_lossy().replace('\\', "/"),
        checks,
    }
}

pub fn run_doctor(root: PathBuf, as_json: bool) -> ExitCode {
    let report = evaluate_doctor(&root);
    if as_json {
        println!("{}", serde_json::to_string_pretty(&report).unwrap());
    } else {
        println!("CellProof Doctor v{} ({})", report.version, report.root);
        for c in &report.checks {
            let tag = match c.status {
                "ok" => "OK  ",
                "warn" => "WARN",
                _ => "FAIL",
            };
            println!("  [{tag}] {:<20} {}", c.id, c.summary);
            if let Some(rem) = &c.remediation {
                println!("         -> {rem}");
            }
        }
    }
    if report.ok {
        ExitCode::SUCCESS
    } else {
        ExitCode::from(1)
    }
}
