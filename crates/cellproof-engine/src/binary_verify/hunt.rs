// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Zero-Spec Machine-Code Symbolic Bug Hunter (`v0.25.0`, `#![forbid(unsafe_code)]`).
//!
//! Directly analyzes compiled ELF64, PE32+, and Mach-O 64 (`x86_64`, `aarch64`, `riscv64`)
//! machine code without requiring any `.spec.toml` contract:
//! - Proves absence of hardware traps (`#DE`, `ud2`/`brk`/`ebreak`), Rust panic calls
//!   (`core::panicking::*` via direct/PLT/GOT), UBSAN/assert/abort traps, stack corruption,
//!   and `.rodata` faults via `cellproof-qfbv-cdcl+rup` (`VerifiedSafe`, RUP-checked).
//! - Synthesizes concrete register counterexamples pinned to exact DWARF `(file, line)`
//!   locations (`BugFound`, 0% false positives via `UnwindInconclusive` / `SkippedUnsupported`
//!   separation and unanchored external-pointer refusal).

use std::collections::{BTreeMap, BTreeSet};
use std::path::Path;
use std::sync::Arc;
use std::time::Instant;

use cellproof_core::binary::{
    extract_readonly_sections_for_arch, inspect_binary_for_arch, resolve_binary_addr_line,
    strip_proof_trailer, symbol_matches, BinaryArch, BinaryFormat, BinarySymbol, CallingAbi,
};

use crate::bug_hunt::{BugFinding, FunctionHuntReport, FunctionHuntVerdict, HuntSuiteReport};
use crate::qfbv_solver::{BvSolver, SatOutcome, DEFAULT_MAX_CONFLICTS, LIT_FALSE};

use super::decoders::{
    arg_regs_for_abi, decode_arch_ops_with_offsets, num_regs_for_abi, ret_reg_for_abi,
    sp_reg_for_abi,
};
use super::smt::{bitblast_sym_dag_bool, bitblast_sym_dag_bv};
use super::sym_dag::{
    sym_exec, FlagOp, FrameCtx, SymDag, SymExecEnv, SymFlags, SymMemory, SymState,
};
use super::{MicroOp, MAX_SYM_BUDGET, RET_ADDR_SENTINEL, STACK_BASE};

/// Configuration options for Zero-Spec Machine-Code Binary Bug Hunting.
#[derive(Clone, Debug)]
pub struct BinaryHuntOptions {
    pub function_filter: Option<String>,
    pub preferred_arch: Option<BinaryArch>,
    pub unwind: u32,
    pub timeout_ms: u32,
}

impl Default for BinaryHuntOptions {
    fn default() -> Self {
        Self {
            function_filter: None,
            preferred_arch: None,
            unwind: 16,
            timeout_ms: 8_000,
        }
    }
}

fn is_runtime_boilerplate_symbol(raw: &str, norm: &str) -> bool {
    if matches!(
        raw,
        "_start"
            | "_init"
            | "_fini"
            | "main"
            | "deregister_tm_clones"
            | "register_tm_clones"
            | "__do_global_dtors_aux"
            | "frame_dummy"
            | "__libc_csu_init"
            | "__libc_csu_fini"
            | "call_weak_fn"
    ) {
        return true;
    }
    if raw.ends_with("@plt") || raw.contains(".plt") {
        return true;
    }
    if raw.starts_with("_dl_")
        || raw.starts_with("__libc_")
        || raw.starts_with("__cxa_")
        || raw.starts_with("__gxx_")
        || raw.starts_with("_Unwind_")
        || raw.starts_with("rust_begin_unwind")
        || raw.starts_with("rust_eh_personality")
        || norm.starts_with("__rustc::")
        || norm.starts_with("__rust_")
        || norm.starts_with("__rdl_")
        || norm.starts_with("core::panicking::")
        || norm.starts_with("std::panicking::")
        || norm.starts_with("std::rt::")
        || norm.starts_with("core::ptr::drop_glue")
        || norm.starts_with("core::fmt::")
        || norm.starts_with("alloc::raw_vec::")
    {
        return true;
    }
    false
}

fn is_rust_mangled_symbol(raw: &str) -> bool {
    raw.starts_with("_R")
        || raw.starts_with("__R")
        || raw.starts_with("_ZN")
        || raw.starts_with("__ZN")
}

#[allow(clippy::too_many_arguments)]
fn hunt_single_binary_symbol(
    file_label: &str,
    lang_label: &str,
    full_bytes: &[u8],
    slice_bytes: &[u8],
    arch: BinaryArch,
    abi: CallingAbi,
    sym: &BinarySymbol,
    ro_sections: &Arc<Vec<(u64, Vec<u8>)>>,
    addr_to_sym_name: &BTreeMap<u64, String>,
    opts: &BinaryHuntOptions,
) -> FunctionHuntReport {
    let t0 = Instant::now();
    let fn_label = if sym.normalized_name.is_empty() {
        sym.raw_name.clone()
    } else {
        sym.normalized_name.clone()
    };
    let make_skipped = |reason: String| FunctionHuntReport {
        file: file_label.to_string(),
        function: fn_label.clone(),
        language: lang_label.to_string(),
        verdict: FunctionHuntVerdict::SkippedUnsupported,
        elapsed_ms: t0.elapsed().as_millis() as u64,
        detail: reason,
        finding: None,
    };

    let Some(end_off) = sym.file_offset.checked_add(sym.size) else {
        return make_skipped(String::from("symbol byte range overflow"));
    };
    let Some(code) = slice_bytes.get(sym.file_offset..end_off) else {
        return make_skipped(String::from("symbol bytes exceed binary image"));
    };
    let (ops, op_offsets) = match decode_arch_ops_with_offsets(arch, code, sym.addr) {
        Ok(d) => d,
        Err(e) => return make_skipped(e),
    };
    if ops.is_empty() {
        return make_skipped(String::from("decoded instruction stream is empty"));
    }
    if let Some(off) = ops.iter().find_map(|o| match o {
        MicroOp::Unsupported(off) => Some(*off),
        _ => None,
    }) {
        return make_skipped(format!("unmodeled opcode at byte offset {off}"));
    }

    let arg_regs = arg_regs_for_abi(abi);
    let mut dag = SymDag::new();
    let mut regs = vec![dag.zero; num_regs_for_abi(abi)];
    let sp_idx = sp_reg_for_abi(abi) as usize;
    regs[sp_idx] = dag.bv_const(STACK_BASE);

    let mut arg_var_nodes = Vec::with_capacity(arg_regs.len());
    for (idx, &reg_id) in arg_regs.iter().enumerate() {
        let nm = format!("arg{idx}");
        let node = dag.bv_var(&nm);
        regs[reg_id as usize] = node;
        arg_var_nodes.push((nm, node));
    }

    let stack_top_write = if abi == CallingAbi::Win64 {
        STACK_BASE + 40
    } else {
        STACK_BASE + 8
    };
    let writable_ranges = Arc::new(vec![(STACK_BASE - 0x10000, stack_top_write)]);
    let mut readable_vec = vec![(STACK_BASE - 0x10000, stack_top_write)];
    for (vaddr, bs) in ro_sections.iter() {
        if !bs.is_empty() {
            readable_vec.push((*vaddr, vaddr.wrapping_add(bs.len() as u64)));
        }
    }
    let readable_ranges = Arc::new(readable_vec);

    let mut init_mem = SymMemory::with_ro_sections(
        &dag,
        Arc::clone(ro_sections),
        writable_ranges,
        readable_ranges,
    );
    if matches!(abi, CallingAbi::SysVAmd64 | CallingAbi::Win64) {
        let sp_bv = dag.bv_const(STACK_BASE);
        let ret_tok = dag.bv_const(RET_ADDR_SENTINEL);
        init_mem.store(&mut dag, sp_bv, ret_tok, 8);
    }

    let st = SymState {
        regs,
        mem: init_mem,
        flags: SymFlags {
            lhs: dag.zero,
            rhs: dag.zero,
            w64: true,
            op: FlagOp::Sub,
        },
        abi,
        backedges: BTreeMap::new(),
    };
    let mut exec_env = SymExecEnv {
        binary_bytes: Some(full_bytes),
        arch,
        decoded_cache: BTreeMap::new(),
        callee_summaries: BTreeMap::new(),
        addr_to_sym_name: addr_to_sym_name.clone(),
        modular_calls: Vec::new(),
        call_counter: 0,
        active_addrs: if sym.addr != 0 {
            vec![sym.addr]
        } else {
            Vec::new()
        },
        trap_sites: Vec::new(),
        abi_ud2_sites: Vec::new(),
        rust_mangled_ud2_is_abi_assume: is_rust_mangled_symbol(&sym.raw_name),
        refuse_unanchored_arg_ptr: true,
        max_loop_unroll: opts.unwind.clamp(1, 64),
    };
    let frame = FrameCtx::new(&ops, &op_offsets, sym.addr);
    let init_pc = dag.b_true;
    let exit = match sym_exec(
        &mut dag,
        &mut exec_env,
        &frame,
        0,
        st,
        init_pc,
        ret_reg_for_abi(abi),
        MAX_SYM_BUDGET,
        0,
    ) {
        Ok(e) => e,
        Err(reason) => return make_skipped(reason),
    };

    let mut solver = BvSolver::new();
    let mut bv_memo = vec![None; dag.bvs.len()];
    let mut bool_memo = vec![None; dag.bools.len()];

    let unwind_lit = bitblast_sym_dag_bool(
        &dag,
        exit.unwind_fail,
        &mut solver,
        &mut bv_memo,
        &mut bool_memo,
    );

    let mut abi_ud2_lit = LIT_FALSE;
    let mut first_ud2_addr = sym.addr;
    for site in &exec_env.abi_ud2_sites {
        if first_ud2_addr == sym.addr {
            first_ud2_addr = site.addr;
        }
        let lit = bitblast_sym_dag_bool(&dag, site.cond, &mut solver, &mut bv_memo, &mut bool_memo);
        abi_ud2_lit = solver.or(abi_ud2_lit, lit);
    }

    // If a Rust-mangled function unconditionally reaches `ud2` (no valid non-trap path exists),
    // report a confirmed `HardwareTrap` bug instead of vacuously pruning all inputs.
    if abi_ud2_lit != LIT_FALSE {
        let not_ud2 = solver.not(abi_ud2_lit);
        match solver.solve_with_assumptions(
            &[not_ud2],
            DEFAULT_MAX_CONFLICTS,
            opts.timeout_ms,
            None,
        ) {
            SatOutcome::Unsat => {
                let (hit_file, hit_line) = resolve_binary_addr_line(full_bytes, first_ud2_addr)
                    .map(|loc| (loc.file, loc.line.max(1) as usize))
                    .unwrap_or_else(|| (file_label.to_string(), 0));
                let msg = format!(
                    "function unconditionally executes hardware trap ud2 at {first_ud2_addr:#x}"
                );
                let finding = BugFinding {
                    file: hit_file,
                    line: hit_line,
                    function: fn_label.clone(),
                    language: lang_label.to_string(),
                    bug_class: String::from("HardwareTrap"),
                    message: msg.clone(),
                    counterexample_inputs: BTreeMap::new(),
                };
                return FunctionHuntReport {
                    file: file_label.to_string(),
                    function: fn_label,
                    language: lang_label.to_string(),
                    verdict: FunctionHuntVerdict::BugFound,
                    elapsed_ms: t0.elapsed().as_millis() as u64,
                    detail: format!("[HardwareTrap] {msg}"),
                    finding: Some(finding),
                };
            }
            SatOutcome::Sat(_) => {
                solver.assert_true(not_ud2);
            }
            SatOutcome::Unknown(reason) => {
                return FunctionHuntReport {
                    file: file_label.to_string(),
                    function: fn_label,
                    language: lang_label.to_string(),
                    verdict: FunctionHuntVerdict::UnwindInconclusive,
                    elapsed_ms: t0.elapsed().as_millis() as u64,
                    detail: format!("solver unknown checking ABI ud2 domain: {reason}"),
                    finding: None,
                };
            }
        }
    }

    let is_rust_mangled = is_rust_mangled_symbol(&sym.raw_name);
    let mut trap_lits: Vec<(i32, u64, &'static str, String)> =
        Vec::with_capacity(exec_env.trap_sites.len() + 1);
    let mut any_trap = LIT_FALSE;
    let mut rust_enum_jmp_lit = LIT_FALSE;
    for site in &exec_env.trap_sites {
        let lit = bitblast_sym_dag_bool(&dag, site.cond, &mut solver, &mut bv_memo, &mut bool_memo);
        if is_rust_mangled && site.bug_class == "InvalidIndirectBranch" {
            rust_enum_jmp_lit = solver.or(rust_enum_jmp_lit, lit);
        } else {
            any_trap = solver.or(any_trap, lit);
            trap_lits.push((lit, site.addr, site.bug_class, site.detail.clone()));
        }
    }
    if exit.mem.rodata_fault != dag.b_false
        && trap_lits.is_empty()
        && rust_enum_jmp_lit == LIT_FALSE
    {
        let lit = bitblast_sym_dag_bool(
            &dag,
            exit.mem.rodata_fault,
            &mut solver,
            &mut bv_memo,
            &mut bool_memo,
        );
        any_trap = solver.or(any_trap, lit);
        trap_lits.push((
            lit,
            sym.addr,
            "MemoryOrStackFault",
            format!("memory/rodata fault in `{fn_label}`"),
        ));
    }

    // Stage 1: Confirm reachable safety trap without unwinding artifacts (`!unwind_lit`)
    // and (for Rust-mangled enum switches) without out-of-range enum discriminants.
    if any_trap != LIT_FALSE {
        let not_unw = solver.not(unwind_lit);
        let mut stage1_assumps = vec![any_trap, not_unw];
        if rust_enum_jmp_lit != LIT_FALSE {
            stage1_assumps.push(solver.not(rust_enum_jmp_lit));
        }
        match solver.solve_with_assumptions(
            &stage1_assumps,
            DEFAULT_MAX_CONFLICTS,
            opts.timeout_ms,
            None,
        ) {
            SatOutcome::Sat(model) => {
                // Ensure any referenced argument variables are materialized for model extraction
                let mut inputs = BTreeMap::new();
                for (nm, node) in &arg_var_nodes {
                    if bv_memo[node.0 as usize].is_some() {
                        if let Some(v) = solver.model_u64(&model, nm) {
                            inputs.insert(nm.clone(), v.to_string());
                        }
                    }
                }
                let hit = trap_lits.iter().find(|(lit, _, _, _)| {
                    if *lit == LIT_FALSE {
                        return false;
                    }
                    let var = lit.unsigned_abs().saturating_sub(1) as usize;
                    let val = model.get(var).copied().unwrap_or(false);
                    if *lit > 0 {
                        val
                    } else {
                        !val
                    }
                });
                let (_, addr, bug_class, detail) = hit.cloned().unwrap_or((
                    0,
                    sym.addr,
                    "HardwareTrap",
                    format!("reachable binary safety trap in `{fn_label}`"),
                ));
                let (hit_file, hit_line) = resolve_binary_addr_line(full_bytes, addr)
                    .map(|loc| (loc.file, loc.line.max(1) as usize))
                    .unwrap_or_else(|| (file_label.to_string(), 0));
                let finding = BugFinding {
                    file: hit_file.clone(),
                    line: hit_line,
                    function: fn_label.clone(),
                    language: lang_label.to_string(),
                    bug_class: String::from(bug_class),
                    message: detail.clone(),
                    counterexample_inputs: inputs.clone(),
                };
                return FunctionHuntReport {
                    file: file_label.to_string(),
                    function: fn_label,
                    language: lang_label.to_string(),
                    verdict: FunctionHuntVerdict::BugFound,
                    elapsed_ms: t0.elapsed().as_millis() as u64,
                    detail: format!("[{bug_class}] {detail} inputs={inputs:?}"),
                    finding: Some(finding),
                };
            }
            SatOutcome::Unknown(reason) => {
                return FunctionHuntReport {
                    file: file_label.to_string(),
                    function: fn_label,
                    language: lang_label.to_string(),
                    verdict: FunctionHuntVerdict::UnwindInconclusive,
                    elapsed_ms: t0.elapsed().as_millis() as u64,
                    detail: format!("QF_BV solver inconclusive: {reason}"),
                    finding: None,
                };
            }
            SatOutcome::Unsat => {}
        }
    }

    // If a Rust-mangled function dispatches via an unchecked enum PIC jump table without
    // machine-code bounds check, fail closed as `SkippedUnsupported` (0 FPs, no unverified proof).
    if rust_enum_jmp_lit != LIT_FALSE {
        let not_unw = solver.not(unwind_lit);
        if matches!(
            solver.solve_with_assumptions(
                &[rust_enum_jmp_lit, not_unw],
                DEFAULT_MAX_CONFLICTS,
                opts.timeout_ms,
                None,
            ),
            SatOutcome::Sat(_)
        ) {
            return make_skipped(String::from(
                "unchecked Rust enum discriminant jump table requires --spec domain bounds",
            ));
        }
    }

    // Stage 2: Prove total safety + unwinding termination with an independently checked RUP proof.
    let _ = bitblast_sym_dag_bv(
        &dag,
        exit.ret_val,
        &mut solver,
        &mut bv_memo,
        &mut bool_memo,
    );
    let u_or_t = solver.or(any_trap, unwind_lit);
    let any_fail = solver.or(u_or_t, rust_enum_jmp_lit);
    solver.assert_true(any_fail);
    match solver.solve(DEFAULT_MAX_CONFLICTS, opts.timeout_ms, None) {
        SatOutcome::Unsat => match solver.verify_last_unsat_rup() {
            Ok(rup) => FunctionHuntReport {
                file: file_label.to_string(),
                function: fn_label,
                language: lang_label.to_string(),
                verdict: FunctionHuntVerdict::VerifiedSafe,
                elapsed_ms: t0.elapsed().as_millis() as u64,
                detail: format!(
                    "proved machine-code trap-free over {} ops (rup_checked=true, clauses={}, derived={})",
                    ops.len(),
                    rup.original_clause_count,
                    rup.derived_clause_count
                ),
                finding: None,
            },
            Err(e) => FunctionHuntReport {
                file: file_label.to_string(),
                function: fn_label,
                language: lang_label.to_string(),
                verdict: FunctionHuntVerdict::UnwindInconclusive,
                elapsed_ms: t0.elapsed().as_millis() as u64,
                detail: format!("RUP proof verification failed: {e}"),
                finding: None,
            },
        },
        SatOutcome::Sat(_) => FunctionHuntReport {
            file: file_label.to_string(),
            function: fn_label,
            language: lang_label.to_string(),
            verdict: FunctionHuntVerdict::UnwindInconclusive,
            elapsed_ms: t0.elapsed().as_millis() as u64,
            detail: format!(
                "no trap within unwind={} iterations, but loop bound may be exceeded",
                opts.unwind
            ),
            finding: None,
        },
        SatOutcome::Unknown(reason) => FunctionHuntReport {
            file: file_label.to_string(),
            function: fn_label,
            language: lang_label.to_string(),
            verdict: FunctionHuntVerdict::UnwindInconclusive,
            elapsed_ms: t0.elapsed().as_millis() as u64,
            detail: format!("QF_BV solver inconclusive: {reason}"),
            finding: None,
        },
    }
}

/// Run Zero-Spec Machine-Code Symbolic Bug Hunting over an in-memory ELF64 / PE32+ / Mach-O 64 binary.
pub fn hunt_binary_bytes(
    file_label: &str,
    bytes: &[u8],
    opts: &BinaryHuntOptions,
) -> Result<HuntSuiteReport, String> {
    let info = inspect_binary_for_arch(bytes, opts.preferred_arch).map_err(|e| e.to_string())?;
    let (base, _) = strip_proof_trailer(bytes);
    if info.format == BinaryFormat::Elf64 && base.len() >= 18 && base[16] == 1 && base[17] == 0 {
        return Err(String::from(
            "UnrelocatedObject: ET_REL relocatable object cannot be hunted directly; link final binary first",
        ));
    }
    let slice_bytes = if base.len() >= 4 && base[0..4] == [0xca, 0xfe, 0xba, 0xbe] {
        // Fat Mach-O: use `extract_binary_function_for_arch` slice selection logic by delegating to
        // a matching executable symbol or falling back to `base` if thin.
        let mut selected = base;
        if let Some(first_sym) = info.symbols.iter().find(|s| s.is_executable && s.size > 0) {
            if let Ok(ext) = cellproof_core::binary::extract_binary_function_for_arch(
                bytes,
                &first_sym.raw_name,
                opts.preferred_arch,
            ) {
                // Reconstruct owning slice by locating `ext.bytes` offset inside `base`
                let slice_start = ext
                    .bytes
                    .as_ptr()
                    .addr()
                    .saturating_sub(base.as_ptr().addr())
                    .saturating_sub(first_sym.file_offset);
                if slice_start < base.len() {
                    selected = &base[slice_start..];
                }
            }
        }
        selected
    } else {
        base
    };

    let ro_vec: Vec<(u64, Vec<u8>)> = extract_readonly_sections_for_arch(bytes, Some(info.arch))
        .map(|secs| {
            secs.into_iter()
                .filter(|s| s.name != ".text" && s.name != "__TEXT,__text")
                .map(|s| (s.vaddr, s.bytes.to_vec()))
                .collect()
        })
        .unwrap_or_default();
    let ro_sections = Arc::new(ro_vec);

    let mut addr_to_sym_name: BTreeMap<u64, String> = BTreeMap::new();
    for sym in &info.symbols {
        if sym.is_executable && sym.addr != 0 {
            addr_to_sym_name
                .entry(sym.addr)
                .or_insert_with(|| sym.normalized_name.clone());
        }
    }

    let lang_label = format!("binary-{}-{}", info.format.as_str(), info.arch.as_str());
    let mut seen_offsets: BTreeSet<usize> = BTreeSet::new();
    let mut candidates: Vec<&BinarySymbol> = Vec::new();
    for sym in &info.symbols {
        if !sym.is_executable || sym.size == 0 {
            continue;
        }
        if let Some(ref filter) = opts.function_filter {
            if !symbol_matches(sym, filter) {
                continue;
            }
        } else if is_runtime_boilerplate_symbol(&sym.raw_name, &sym.normalized_name) {
            continue;
        }
        if seen_offsets.insert(sym.file_offset) {
            candidates.push(sym);
        }
    }

    let mut reports = Vec::with_capacity(candidates.len());
    for sym in candidates {
        reports.push(hunt_single_binary_symbol(
            file_label,
            &lang_label,
            bytes,
            slice_bytes,
            info.arch,
            info.abi,
            sym,
            &ro_sections,
            &addr_to_sym_name,
            opts,
        ));
    }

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
        files_scanned: 1,
        functions_analyzed: reports.len(),
        verified_safe,
        bugs_found,
        unwind_inconclusive,
        skipped_unsupported,
        findings,
        functions: reports,
    })
}

/// Run Zero-Spec Machine-Code Symbolic Bug Hunting over a compiled binary file on disk.
pub fn hunt_binary_file(path: &Path, opts: &BinaryHuntOptions) -> Result<HuntSuiteReport, String> {
    let bytes =
        std::fs::read(path).map_err(|e| format!("cannot read binary {}: {e}", path.display()))?;
    let label = path.to_string_lossy().replace('\\', "/");
    hunt_binary_bytes(&label, &bytes, opts)
}
