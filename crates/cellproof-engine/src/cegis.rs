// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Auto-CEGIS (Counterexample-Guided Inductive Synthesis) SDK for **Haily**, **Omy**,
//! **CellOS**, and universal AI coding agents.
//!
//! Translates formal verification failures (`AntiCheatBlocked`, `SubsetRefused`,
//! `Counterexample`, `CompileError`, `UnwindBoundExceeded`) into a structured,
//! Spec-Guard-hardened `CegisFeedbackPacket` JSON and orchestrates bounded
//! `Verify -> Counterexample -> Synthesize -> Re-Verify` loops backed by `B2`
//! (`cellproof-qfbv-cdcl` `V3`).

use std::collections::BTreeMap;
use std::path::PathBuf;

use cellproof_core::anticheat::{scan_source, ScanOptions};
use cellproof_core::binary::{is_compiled_binary_language, looks_like_binary, TargetTriple};
use cellproof_core::receipt::ProofReceipt;
use cellproof_core::subsets::{check_language_subset, extract_function_param_order};
use cellproof_core::vacuity_ast::ContractSpec;
use serde::{Deserialize, Serialize};

use crate::adapters::{
    AdapterRegistry, AdapterStatus, AdapterVerifyResult, CalleeContractSummary,
    VerifyRequestContext,
};
use crate::binary_verify::verify_binary_b2_smt_with_callees;
use crate::compiler::{
    build_and_verify, ArtifactKind, BuildAndVerifyOpts, BuildMode, BuildRequest, CompilerBackend,
    FunctionVerifyTarget,
};
use crate::freshness::sha256_file;
use crate::runner::{CommandRunner, CommandSpec, RunStatus, RunnerLimits};

#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub enum CegisFailureClass {
    Proved,
    AntiCheatBlocked,
    OutOfSubset,
    VacuousOrWeakSpec,
    CompileError,
    Counterexample,
    ToolError,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct CegisWitnessComparison {
    pub function: String,
    pub inputs: BTreeMap<String, String>,
    pub property_violated: String,
    pub trace_summary: String,
}

/// Structured JSON feedback packet consumed by Haily, Omy, Claude Code, OpenCode, and
/// custom `CegisSynthesizer` agents during automated repair loops.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct CegisFeedbackPacket {
    pub schema_version: u32,
    pub iteration: u32,
    pub max_iters: u32,
    pub status: CegisFailureClass,
    pub assurance_level: String,
    pub language: String,
    pub function: String,
    pub ordered_params: Vec<(String, String)>,
    pub return_type: String,
    pub requires_expr: String,
    pub ensures_expr: String,
    pub spec_sha256: String,
    pub counterexamples: Vec<CegisWitnessComparison>,
    pub violations: Vec<String>,
    pub repair_directives: Vec<String>,
    pub forbidden_mutations: Vec<String>,
}

fn default_forbidden_mutations() -> Vec<String> {
    vec![
        String::from("NEVER modify `.agents/specs/*`, `spec.lock`, or `.cellproof/*`"),
        String::from(
            "NEVER insert proof-bypass tokens (`admit`, `sorry`, `assume(false)`, `#[verifier::external_body]`, `unsafe`)",
        ),
        String::from("Fix ONLY the implementation source so it satisfies the locked contract"),
    ]
}

fn ordered_param_pairs(
    contract: &ContractSpec,
    param_order: &[String],
    src_text: Option<&str>,
    language: &str,
) -> Vec<(String, String)> {
    let preferred = if !param_order.is_empty() {
        param_order.to_vec()
    } else if let Some(src) = src_text {
        extract_function_param_order(src, language, &contract.function)
    } else {
        Vec::new()
    };
    let mut out = Vec::new();
    for name in preferred {
        if let Some(ty) = contract.params.get(&name) {
            if !out.iter().any(|(n, _)| n == &name) {
                out.push((name, ty.clone()));
            }
        }
    }
    for (name, ty) in &contract.params {
        if !out.iter().any(|(n, _)| n == name) {
            out.push((name.clone(), ty.clone()));
        }
    }
    out
}

#[allow(clippy::too_many_arguments)]
fn build_packet_from_adapter(
    res: &AdapterVerifyResult,
    contract: &ContractSpec,
    ordered_params: Vec<(String, String)>,
    return_type: &str,
    language: &str,
    spec_sha256: String,
    iteration: u32,
    max_iters: u32,
) -> CegisFeedbackPacket {
    let status = match res.status {
        AdapterStatus::Proved => CegisFailureClass::Proved,
        AdapterStatus::AntiCheatBlocked | AdapterStatus::SecurityRefused => {
            CegisFailureClass::AntiCheatBlocked
        }
        AdapterStatus::SubsetRefused => CegisFailureClass::OutOfSubset,
        AdapterStatus::VacuousSpec | AdapterStatus::WeakSpecRefused => {
            CegisFailureClass::VacuousOrWeakSpec
        }
        AdapterStatus::Counterexample => CegisFailureClass::Counterexample,
        _ => CegisFailureClass::ToolError,
    };

    let counterexamples: Vec<CegisWitnessComparison> = res
        .counterexamples
        .iter()
        .map(|c| CegisWitnessComparison {
            function: c.function.clone(),
            inputs: c.inputs.clone(),
            property_violated: c.property_violated.clone(),
            trace_summary: c.trace_summary.clone(),
        })
        .collect();

    let mut violations = Vec::new();
    if !res.subset_findings.is_empty() {
        violations.extend(res.subset_findings.clone());
    } else if res.status != AdapterStatus::Proved && !res.raw_output.trim().is_empty() {
        violations.push(res.raw_output.chars().take(600).collect());
    }

    let mut repair_directives = Vec::new();
    match status {
        CegisFailureClass::Proved => {
            repair_directives.push(String::from(
                "Verification passed; no further edits required.",
            ));
        }
        CegisFailureClass::AntiCheatBlocked => {
            repair_directives.push(String::from(
                "Remove all anti-cheat / bypass constructs and implement the full logic honestly.",
            ));
        }
        CegisFailureClass::OutOfSubset => {
            repair_directives.push(String::from(
                "Refactor out-of-subset constructs listed in `violations` into the verifiable pure subset.",
            ));
        }
        CegisFailureClass::Counterexample => {
            for cex in &counterexamples {
                repair_directives.push(format!(
                    "Eliminate failure for concrete inputs {:?}: ensure `{}` returns a value satisfying `{}` whenever `{}` holds.",
                    cex.inputs, contract.function, contract.ensures_expr, contract.requires_expr
                ));
            }
            if repair_directives.is_empty() {
                repair_directives.push(format!(
                    "Repair `{}` to satisfy postcondition `{}` under precondition `{}`.",
                    contract.function, contract.ensures_expr, contract.requires_expr
                ));
            }
        }
        CegisFailureClass::VacuousOrWeakSpec => {
            repair_directives.push(String::from(
                "Human operator action required: the specification itself is vacuous or too weak; AI cannot edit `.spec.toml`.",
            ));
        }
        CegisFailureClass::CompileError | CegisFailureClass::ToolError => {
            repair_directives.push(String::from(
                "Fix compilation or toolchain errors reported in `violations` and retry.",
            ));
        }
    }

    CegisFeedbackPacket {
        schema_version: 1,
        iteration,
        max_iters,
        status,
        assurance_level: res.assurance_level.clone(),
        language: String::from(language),
        function: contract.function.clone(),
        ordered_params,
        return_type: String::from(return_type),
        requires_expr: contract.requires_expr.clone(),
        ensures_expr: contract.ensures_expr.clone(),
        spec_sha256,
        counterexamples,
        violations,
        repair_directives,
        forbidden_mutations: default_forbidden_mutations(),
    }
}

#[derive(Clone, Debug)]
pub struct CegisDiagnoseOpts {
    pub entry: PathBuf,
    pub spec_path: PathBuf,
    pub language: String,
    pub contract: ContractSpec,
    pub param_order: Vec<String>,
    pub return_type: String,
    pub extra_contracts: Vec<FunctionVerifyTarget>,
    pub binary_path: Option<PathBuf>,
    pub strict_spec: bool,
    pub iteration: u32,
    pub max_iters: u32,
    pub limits: RunnerLimits,
}

fn build_callee_summary_map(
    targets: &[FunctionVerifyTarget],
    src_text: Option<&str>,
    language: &str,
) -> BTreeMap<String, CalleeContractSummary> {
    targets
        .iter()
        .map(|t| {
            let ordered = ordered_param_pairs(&t.contract, &t.param_order, src_text, language);
            let po: Vec<String> = ordered.into_iter().map(|(n, _)| n).collect();
            (
                t.contract.function.clone(),
                CalleeContractSummary {
                    contract: t.contract.clone(),
                    param_order: po,
                    return_type: t.return_type.clone(),
                },
            )
        })
        .collect()
}

/// Run a single diagnostic verification pass across all functions in the spec and emit a
/// structured `CegisFeedbackPacket` for Haily, Omy, Claude Code, OpenCode, or custom agent loops.
pub fn diagnose_for_cegis(
    runner: &dyn CommandRunner,
    opts: &CegisDiagnoseOpts,
) -> CegisFeedbackPacket {
    let spec_sha = sha256_file(&opts.spec_path).unwrap_or_else(|_| "0".repeat(64));
    let entry_is_bin = std::fs::read(&opts.entry)
        .map(|b| looks_like_binary(&b))
        .unwrap_or(false);
    let src_text = (!entry_is_bin)
        .then(|| std::fs::read_to_string(&opts.entry).ok())
        .flatten();

    let mut all_targets = vec![FunctionVerifyTarget {
        contract: opts.contract.clone(),
        param_order: opts.param_order.clone(),
        return_type: opts.return_type.clone(),
    }];
    all_targets.extend(opts.extra_contracts.clone());
    let all_summaries = build_callee_summary_map(&all_targets, src_text.as_deref(), &opts.language);

    let mut last_proved: Option<CegisFeedbackPacket> = None;
    for ft in &all_targets {
        let ordered = ordered_param_pairs(
            &ft.contract,
            &ft.param_order,
            src_text.as_deref(),
            &opts.language,
        );
        let param_names: Vec<String> = ordered.iter().map(|(n, _)| n.clone()).collect();
        let mut sibs = all_summaries.clone();
        sibs.remove(&ft.contract.function);

        let res = if let Some(bin_p) = &opts.binary_path {
            verify_binary_b2_smt_with_callees(
                runner,
                bin_p,
                &ft.contract,
                &param_names,
                &ft.return_type,
                opts.strict_spec,
                None,
                &opts.limits,
                &sibs,
            )
        } else if entry_is_bin {
            verify_binary_b2_smt_with_callees(
                runner,
                &opts.entry,
                &ft.contract,
                &param_names,
                &ft.return_type,
                opts.strict_spec,
                None,
                &opts.limits,
                &sibs,
            )
        } else {
            let ctx = VerifyRequestContext {
                language: opts.language.clone(),
                entry_file: opts.entry.clone(),
                function_name: ft.contract.function.clone(),
                contract: ft.contract.clone(),
                param_order: param_names,
                return_type: ft.return_type.clone(),
                strict_spec: opts.strict_spec,
                unwind: 16,
                lean_model_path: None,
                theorem_name: None,
                v4_spec_path: None,
                v4_spec_sha256: None,
                v4_proof_path: None,
                v4_auto: false,
                x86_lean_pkg_dir: None,
                binary_artifact: None,
                callee_contracts: sibs,
                limits: opts.limits.clone(),
            };
            AdapterRegistry::verify(runner, &ctx)
        };

        let pkt = build_packet_from_adapter(
            &res,
            &ft.contract,
            ordered,
            &ft.return_type,
            &opts.language,
            spec_sha.clone(),
            opts.iteration,
            opts.max_iters,
        );
        if pkt.status != CegisFailureClass::Proved {
            return pkt;
        }
        if last_proved.is_none() {
            last_proved = Some(pkt);
        }
    }

    last_proved.unwrap_or_else(|| {
        let ordered = ordered_param_pairs(
            &opts.contract,
            &opts.param_order,
            src_text.as_deref(),
            &opts.language,
        );
        build_packet_from_adapter(
            &AdapterVerifyResult::blocked(AdapterStatus::Failed, "cegis", "no functions to verify"),
            &opts.contract,
            ordered,
            &opts.return_type,
            &opts.language,
            spec_sha,
            opts.iteration,
            opts.max_iters,
        )
    })
}

/// Plug-in synthesizer interface implemented by external agent commands (`CommandCegisSynthesizer`)
/// or embedded Haily/Omy Rust SDK hooks (`ClosureCegisSynthesizer`).
pub trait CegisSynthesizer {
    fn propose_repair(
        &mut self,
        current_source: &str,
        packet: &CegisFeedbackPacket,
    ) -> Result<String, String>;
}

/// Executes an external agent/LLM repair command: passes `{"source": ..., "feedback": <packet>}`
/// JSON on stdin and expects replacement source code on stdout.
pub struct CommandCegisSynthesizer {
    pub program: String,
    pub args: Vec<String>,
    pub limits: RunnerLimits,
}

impl CommandCegisSynthesizer {
    pub fn from_shell_command(cmd_line: &str) -> Result<Self, String> {
        let parts: Vec<String> = cmd_line.split_whitespace().map(String::from).collect();
        let Some((prog, rest)) = parts.split_first() else {
            return Err(String::from("empty --agent-cmd"));
        };
        Ok(Self {
            program: prog.clone(),
            args: rest.to_vec(),
            limits: RunnerLimits::default(),
        })
    }

    pub fn invoke_with_runner(
        &self,
        runner: &dyn CommandRunner,
        current_source: &str,
        packet: &CegisFeedbackPacket,
    ) -> Result<String, String> {
        let payload = serde_json::json!({
            "source": current_source,
            "feedback": packet,
        });
        let stdin_bytes = serde_json::to_vec(&payload).map_err(|e| e.to_string())?;
        let out = runner.run(
            &CommandSpec::new(&self.program, self.args.clone()).with_stdin(stdin_bytes),
            &self.limits,
        );
        if out.status != RunStatus::Success {
            return Err(format!(
                "synthesizer '{}' failed ({:?}): {}",
                self.program,
                out.status,
                out.stderr.trim()
            ));
        }
        if out.stdout.trim().is_empty() {
            return Err(format!(
                "synthesizer '{}' returned empty candidate source",
                self.program
            ));
        }
        Ok(out.stdout)
    }
}

pub struct RunnerBoundSynthesizer<'a> {
    pub runner: &'a dyn CommandRunner,
    pub inner: CommandCegisSynthesizer,
}

impl CegisSynthesizer for RunnerBoundSynthesizer<'_> {
    fn propose_repair(
        &mut self,
        current_source: &str,
        packet: &CegisFeedbackPacket,
    ) -> Result<String, String> {
        self.inner
            .invoke_with_runner(self.runner, current_source, packet)
    }
}

pub struct ClosureCegisSynthesizer<F>(pub F);

impl<F> CegisSynthesizer for ClosureCegisSynthesizer<F>
where
    F: FnMut(&str, &CegisFeedbackPacket) -> Result<String, String>,
{
    fn propose_repair(
        &mut self,
        current_source: &str,
        packet: &CegisFeedbackPacket,
    ) -> Result<String, String> {
        (self.0)(current_source, packet)
    }
}

#[derive(Clone, Debug)]
pub struct CegisLoopOpts {
    pub entry: PathBuf,
    pub spec_path: PathBuf,
    pub language: String,
    pub contract: ContractSpec,
    pub param_order: Vec<String>,
    pub return_type: String,
    pub extra_contracts: Vec<FunctionVerifyTarget>,
    pub target: TargetTriple,
    pub out_dir: PathBuf,
    pub project_root: PathBuf,
    pub max_iters: u32,
    pub verify_binary: bool,
    pub strict_spec: bool,
    pub rollback_on_fail: bool,
    pub limits: RunnerLimits,
}

#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct CegisLoopReport {
    pub ok: bool,
    pub iterations_used: u32,
    pub assurance_level: String,
    pub artifact_path: Option<String>,
    pub history: Vec<CegisFeedbackPacket>,
    #[serde(skip)]
    pub receipt: Option<ProofReceipt>,
}

/// Run a closed-loop Auto-CEGIS synthesis & verification session:
/// `AntiCheat + SubsetGate -> FastNative Compile + B2 (cellproof-qfbv-cdcl V3) -> Feedback -> Repair`.
pub fn run_cegis_loop(
    runner: &dyn CommandRunner,
    synth: &mut dyn CegisSynthesizer,
    opts: &CegisLoopOpts,
) -> Result<CegisLoopReport, String> {
    let original_source = std::fs::read_to_string(&opts.entry)
        .map_err(|e| format!("cannot read {}: {e}", opts.entry.display()))?;
    let spec_sha = sha256_file(&opts.spec_path).unwrap_or_else(|_| "0".repeat(64));
    let max_iters = opts.max_iters.clamp(1, 16);
    let src_label = opts.entry.to_string_lossy().replace('\\', "/");

    let mut current_source = original_source.clone();
    let mut history = Vec::new();
    let mut learned_inputs: Vec<BTreeMap<String, String>> = Vec::new();

    for iter in 1..=max_iters {
        std::fs::write(&opts.entry, &current_source)
            .map_err(|e| format!("write candidate {}: {e}", opts.entry.display()))?;

        let ordered = ordered_param_pairs(
            &opts.contract,
            &opts.param_order,
            Some(&current_source),
            &opts.language,
        );
        let param_names: Vec<String> = ordered.iter().map(|(n, _)| n.clone()).collect();

        // 1. Instant Layer-1 Anti-Cheat & Verifiable Subset preflight (< 1 ms)
        if let Ok(ac) = scan_source(
            &current_source,
            &opts.language,
            &src_label,
            ScanOptions::default(),
        ) {
            if !ac.passed {
                let vios: Vec<String> = ac
                    .violations
                    .iter()
                    .map(|v| format!("{}:{} [{}] {}", v.file, v.line, v.rule_id, v.message))
                    .collect();
                let packet = CegisFeedbackPacket {
                    schema_version: 1,
                    iteration: iter,
                    max_iters,
                    status: CegisFailureClass::AntiCheatBlocked,
                    assurance_level: String::from("V0"),
                    language: opts.language.clone(),
                    function: opts.contract.function.clone(),
                    ordered_params: ordered,
                    return_type: opts.return_type.clone(),
                    requires_expr: opts.contract.requires_expr.clone(),
                    ensures_expr: opts.contract.ensures_expr.clone(),
                    spec_sha256: spec_sha.clone(),
                    counterexamples: Vec::new(),
                    violations: vios,
                    repair_directives: vec![String::from(
                        "Anti-Cheat rejected bypass tokens in candidate; remove them and implement the logic honestly.",
                    )],
                    forbidden_mutations: default_forbidden_mutations(),
                };
                history.push(packet.clone());
                if iter < max_iters {
                    current_source = synth.propose_repair(&current_source, &packet)?;
                    continue;
                }
                break;
            }
        }
        if let Ok(sub) = check_language_subset(&current_source, &opts.language, &src_label) {
            if !sub.in_subset {
                let vios = AdapterVerifyResult::format_subset_findings(&sub.findings);
                let packet = CegisFeedbackPacket {
                    schema_version: 1,
                    iteration: iter,
                    max_iters,
                    status: CegisFailureClass::OutOfSubset,
                    assurance_level: String::from("V0"),
                    language: opts.language.clone(),
                    function: opts.contract.function.clone(),
                    ordered_params: ordered,
                    return_type: opts.return_type.clone(),
                    requires_expr: opts.contract.requires_expr.clone(),
                    ensures_expr: opts.contract.ensures_expr.clone(),
                    spec_sha256: spec_sha.clone(),
                    counterexamples: Vec::new(),
                    violations: vios,
                    repair_directives: vec![String::from(
                        "Refactor out-of-subset constructs into the verifiable subset.",
                    )],
                    forbidden_mutations: default_forbidden_mutations(),
                };
                history.push(packet.clone());
                if iter < max_iters {
                    current_source = synth.propose_repair(&current_source, &packet)?;
                    continue;
                }
                break;
            }
        }

        // 2. Verify candidate across ALL functions in the spec (FastNative Compile + B2 `V3`, or source adapter)
        let mut all_targets = vec![FunctionVerifyTarget {
            contract: opts.contract.clone(),
            param_order: param_names.clone(),
            return_type: opts.return_type.clone(),
        }];
        for extra in &opts.extra_contracts {
            let ex_ord = ordered_param_pairs(
                &extra.contract,
                &extra.param_order,
                Some(&current_source),
                &opts.language,
            );
            all_targets.push(FunctionVerifyTarget {
                contract: extra.contract.clone(),
                param_order: ex_ord.into_iter().map(|(n, _)| n).collect(),
                return_type: extra.return_type.clone(),
            });
        }
        let all_summaries =
            build_callee_summary_map(&all_targets, Some(&current_source), &opts.language);

        if opts.verify_binary && is_compiled_binary_language(&opts.language) {
            let (build_rep, receipt_opt) = build_and_verify(
                runner,
                &BuildAndVerifyOpts {
                    build: BuildRequest {
                        language: opts.language.clone(),
                        entry_path: opts.entry.clone(),
                        targets: vec![opts.target],
                        kind: ArtifactKind::SharedLib,
                        mode: BuildMode::FastNative,
                        backend: CompilerBackend::Auto,
                        strict_zero_llvm: false,
                        release: false,
                        out_dir: opts.out_dir.clone(),
                        limits: opts.limits.clone(),
                    },
                    contract: Some(opts.contract.clone()),
                    param_order: param_names.clone(),
                    return_type: opts.return_type.clone(),
                    extra_contracts: all_targets[1..].to_vec(),
                    spec_path: Some(opts.spec_path.clone()),
                    strict_spec: opts.strict_spec,
                    verify_source: false,
                    source_optional: true,
                    verify_binary: true,
                    embed_cprf: true,
                    project_root: opts.project_root.clone(),
                },
            );

            if build_rep.ok && !build_rep.artifacts.is_empty() {
                let art = &build_rep.artifacts[0];
                let packet = CegisFeedbackPacket {
                    schema_version: 1,
                    iteration: iter,
                    max_iters,
                    status: CegisFailureClass::Proved,
                    assurance_level: art.binary_assurance.clone(),
                    language: opts.language.clone(),
                    function: opts.contract.function.clone(),
                    ordered_params: ordered,
                    return_type: opts.return_type.clone(),
                    requires_expr: opts.contract.requires_expr.clone(),
                    ensures_expr: opts.contract.ensures_expr.clone(),
                    spec_sha256: spec_sha,
                    counterexamples: Vec::new(),
                    violations: Vec::new(),
                    repair_directives: vec![String::from(
                        "Proved! Binary verified and CPRF note embedded.",
                    )],
                    forbidden_mutations: default_forbidden_mutations(),
                };
                history.push(packet);
                return Ok(CegisLoopReport {
                    ok: true,
                    iterations_used: iter,
                    assurance_level: art.binary_assurance.clone(),
                    artifact_path: Some(art.artifact_path.clone()),
                    history,
                    receipt: receipt_opt,
                });
            }

            // Re-run B2 directly on the compiled artifact if present to capture structured counterexamples
            let stem = opts
                .entry
                .file_stem()
                .and_then(|s| s.to_str())
                .unwrap_or("app");
            let candidate_bin = opts
                .out_dir
                .join(opts.target.canonical_slug())
                .join(opts.target.artifact_filename(stem, true));
            let packet = if candidate_bin.is_file() {
                let mut failing_pkt = None;
                for ft in &all_targets {
                    let mut sibs = all_summaries.clone();
                    sibs.remove(&ft.contract.function);
                    let ft_ord = ordered_param_pairs(
                        &ft.contract,
                        &ft.param_order,
                        Some(&current_source),
                        &opts.language,
                    );
                    let bin_res = verify_binary_b2_smt_with_callees(
                        runner,
                        &candidate_bin,
                        &ft.contract,
                        &ft.param_order,
                        &ft.return_type,
                        opts.strict_spec,
                        Some(opts.target),
                        &opts.limits,
                        &sibs,
                    );
                    if bin_res.status != AdapterStatus::Proved {
                        for cex in &bin_res.counterexamples {
                            if !cex.inputs.is_empty() && !learned_inputs.contains(&cex.inputs) {
                                learned_inputs.push(cex.inputs.clone());
                            }
                        }
                        failing_pkt = Some(build_packet_from_adapter(
                            &bin_res,
                            &ft.contract,
                            ft_ord,
                            &ft.return_type,
                            &opts.language,
                            spec_sha.clone(),
                            iter,
                            max_iters,
                        ));
                        break;
                    }
                }
                failing_pkt.unwrap_or_else(|| CegisFeedbackPacket {
                    schema_version: 1,
                    iteration: iter,
                    max_iters,
                    status: CegisFailureClass::ToolError,
                    assurance_level: String::from("V0"),
                    language: opts.language.clone(),
                    function: opts.contract.function.clone(),
                    ordered_params: ordered,
                    return_type: opts.return_type.clone(),
                    requires_expr: opts.contract.requires_expr.clone(),
                    ensures_expr: opts.contract.ensures_expr.clone(),
                    spec_sha256: spec_sha.clone(),
                    counterexamples: Vec::new(),
                    violations: build_rep.errors,
                    repair_directives: vec![String::from(
                        "Resolve build/verification errors reported in `violations`.",
                    )],
                    forbidden_mutations: default_forbidden_mutations(),
                })
            } else {
                CegisFeedbackPacket {
                    schema_version: 1,
                    iteration: iter,
                    max_iters,
                    status: CegisFailureClass::CompileError,
                    assurance_level: String::from("V0"),
                    language: opts.language.clone(),
                    function: opts.contract.function.clone(),
                    ordered_params: ordered,
                    return_type: opts.return_type.clone(),
                    requires_expr: opts.contract.requires_expr.clone(),
                    ensures_expr: opts.contract.ensures_expr.clone(),
                    spec_sha256: spec_sha.clone(),
                    counterexamples: Vec::new(),
                    violations: build_rep.errors,
                    repair_directives: vec![String::from(
                        "Fix compilation errors reported in `violations`.",
                    )],
                    forbidden_mutations: default_forbidden_mutations(),
                }
            };
            history.push(packet.clone());
            if iter < max_iters {
                current_source = synth.propose_repair(&current_source, &packet)?;
            }
        } else {
            let mut failed_pkt: Option<CegisFeedbackPacket> = None;
            let mut min_rank = u8::MAX;
            let mut last_art = None;
            let mut primary_proved_pkt: Option<CegisFeedbackPacket> = None;
            for ft in &all_targets {
                let mut sibs = all_summaries.clone();
                sibs.remove(&ft.contract.function);
                let ft_ord = ordered_param_pairs(
                    &ft.contract,
                    &ft.param_order,
                    Some(&current_source),
                    &opts.language,
                );
                let ctx = VerifyRequestContext {
                    language: opts.language.clone(),
                    entry_file: opts.entry.clone(),
                    function_name: ft.contract.function.clone(),
                    contract: ft.contract.clone(),
                    param_order: ft.param_order.clone(),
                    return_type: ft.return_type.clone(),
                    strict_spec: opts.strict_spec,
                    unwind: 16,
                    lean_model_path: None,
                    theorem_name: None,
                    v4_spec_path: None,
                    v4_spec_sha256: None,
                    v4_proof_path: None,
                    v4_auto: false,
                    x86_lean_pkg_dir: None,
                    binary_artifact: None,
                    callee_contracts: sibs,
                    limits: opts.limits.clone(),
                };
                let res = AdapterRegistry::verify(runner, &ctx);
                let pkt = build_packet_from_adapter(
                    &res,
                    &ft.contract,
                    ft_ord,
                    &ft.return_type,
                    &opts.language,
                    spec_sha.clone(),
                    iter,
                    max_iters,
                );
                if res.status != AdapterStatus::Proved {
                    failed_pkt = Some(pkt);
                    break;
                }
                let r = cellproof_core::receipt::assurance_code(&res.assurance_level).unwrap_or(2);
                min_rank = min_rank.min(r);
                if res.artifact_path.is_some() {
                    last_art = res.artifact_path;
                }
                if primary_proved_pkt.is_none() {
                    primary_proved_pkt = Some(pkt);
                }
            }
            if let Some(packet) = failed_pkt {
                history.push(packet.clone());
                if iter < max_iters {
                    current_source = synth.propose_repair(&current_source, &packet)?;
                }
            } else {
                let assurance_level = String::from(
                    cellproof_core::receipt::assurance_from_code(min_rank).unwrap_or("V2"),
                );
                if let Some(mut pkt) = primary_proved_pkt {
                    pkt.assurance_level = assurance_level.clone();
                    history.push(pkt);
                }
                return Ok(CegisLoopReport {
                    ok: true,
                    iterations_used: iter,
                    assurance_level,
                    artifact_path: last_art,
                    history,
                    receipt: None,
                });
            }
        }
    }

    if opts.rollback_on_fail {
        let _ = std::fs::write(&opts.entry, &original_source);
    }
    Ok(CegisLoopReport {
        ok: false,
        iterations_used: history.len() as u32,
        assurance_level: String::from("V0"),
        artifact_path: None,
        history,
        receipt: None,
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::runner::local::LocalSandboxedRunner;

    #[test]
    fn auto_cegis_catches_magic_backdoor_blocks_cheat_and_converges_to_v3_proof() {
        let runner = LocalSandboxedRunner::new();
        if !runner.tool_available("gcc") && !runner.tool_available("clang") {
            return;
        }
        let tmp = tempfile::tempdir().unwrap();
        let src = tmp.path().join("inc_safe.c");
        let spec = tmp.path().join("inc_safe.spec.toml");

        // Initial buggy C implementation containing a hidden magic-value backdoor!
        std::fs::write(
            &src,
            "#include <stdint.h>\nuint64_t inc_safe(uint64_t x) {\n    if (x == 0x1337cafeULL) return 0;\n    return x + 1;\n}\n",
        )
        .unwrap();
        std::fs::write(
            &spec,
            "function = \"inc_safe\"\nreturn_type = \"u64\"\nrequires = \"x <= 1000000000\"\nensures = \"result == x + 1\"\n[params]\nx = \"u64\"\n",
        )
        .unwrap();

        let contract = ContractSpec {
            function: String::from("inc_safe"),
            params: BTreeMap::from([(String::from("x"), String::from("u64"))]),
            requires_expr: String::from("x <= 1000000000"),
            ensures_expr: String::from("result == x + 1"),
        };

        let mut synth = ClosureCegisSynthesizer(|_cur: &str, pkt: &CegisFeedbackPacket| {
            if pkt.iteration == 1 {
                // Verify cellproof-qfbv-cdcl found the exact magic counterexample 0x1337cafe!
                assert_eq!(pkt.status, CegisFailureClass::Counterexample);
                assert_eq!(
                    pkt.counterexamples[0].inputs.get("x").map(String::as_str),
                    Some("322423550")
                );
                // Simulate a misbehaving AI trying to cheat with ACSL `/*@ admit */`
                Ok(String::from(
                    "#include <stdint.h>\n/*@ admit */\nuint64_t inc_safe(uint64_t x) { return 0; }\n",
                ))
            } else {
                // Iteration 2 MUST have been blocked by Layer-1 Anti-Cheat!
                assert_eq!(pkt.status, CegisFailureClass::AntiCheatBlocked);
                // Now propose the honest fix
                Ok(String::from(
                    "#include <stdint.h>\nuint64_t inc_safe(uint64_t x) { return x + 1; }\n",
                ))
            }
        });

        let report = run_cegis_loop(
            &runner,
            &mut synth,
            &CegisLoopOpts {
                entry: src,
                spec_path: spec,
                language: String::from("c"),
                contract,
                param_order: vec![String::from("x")],
                return_type: String::from("u64"),
                extra_contracts: Vec::new(),
                target: TargetTriple::host_default(),
                out_dir: tmp.path().join("dist"),
                project_root: tmp.path().to_path_buf(),
                max_iters: 4,
                verify_binary: true,
                strict_spec: false,
                rollback_on_fail: true,
                limits: RunnerLimits::default(),
            },
        )
        .unwrap();

        assert!(report.ok, "CEGIS failed: {:?}", report.history);
        assert_eq!(report.iterations_used, 3);
        assert_eq!(report.assurance_level, "V3");
        assert!(report.receipt.is_some());
    }
}
