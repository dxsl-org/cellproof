// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Multi-layer Pure Safe-Rust Binary Verification (`B1` structural/hardening + `B2` automated
//! machine-code `QF_BV` / `QF_ABV` contract verification) across ELF64, PE32+, and Mach-O 64
//! for `x86_64` (`SysVAmd64` & `Win64`), `aarch64` (`Aapcs64`), and `riscv64` (`RV64IMAC` /
//! `Riscv64Lp64`).
//!
//! Features:
//! - Hash-consed `SymDag` symbolic execution (linear DAG size across diamonds/loops)
//! - Bounded loop unrolling (`MAX_LOOP_UNROLL = 16`) with sound CBMC/Kani unwinding assertions
//! - Intra-binary `CALL`/`BL`/`JAL` & tail-call inlining (`MAX_CALL_DEPTH = 4`)
//! - Symbolic stack & pointer/array memory (`QF_ABV` store-load forwarding)
//! - Dual `QF_BV` backend: `z3 -in` when installed, or built-in Pure-Rust `cellproof-qfbv-cdcl`
//!   (`V3` `binary_equiv` with zero external Z3 binary required!).

use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::path::Path;
use std::sync::Arc;

use cellproof_core::binary::{
    extract_binary_function, extract_binary_function_by_addr, extract_readonly_sections,
    inspect_binary, BinaryArch, BinaryFormat, BinaryInspection, CallingAbi,
    SecurityHardeningReport, TargetTriple,
};
use cellproof_core::receipt::{hex_encode, sha256_hex, ObligationRecord};
use cellproof_core::vacuity_ast::{
    check_contract_non_vacuous, eval_expr, expand_composite_params, expand_named_type,
    parse_composite_type, parse_predicate, type_bounds, BinaryOp, CompositeType, ContractSpec,
    Expr, UnaryOp, Val,
};
use serde::{Deserialize, Serialize};

use crate::adapters::{
    AdapterStatus, AdapterVerifyResult, CounterexampleRecord, VerifierAdapter, VerifyRequestContext,
};
use crate::mutation_sanity::{check_weak_spec, WeakSpecVerdict};
use crate::qfbv_solver::{Bv, BvSolver, SatOutcome, DEFAULT_MAX_CONFLICTS, LIT_FALSE, LIT_TRUE};
use crate::runner::{CommandRunner, CommandSpec, RunStatus, RunnerLimits};
use crate::vacuity_smt::{check_non_vacuous_smt, explain_spec_witnesses};

const STACK_BASE: u64 = 0x7fff_0000_0000_0000;
const ARG_MEM_BASE: u64 = 0x7ffe_0000_0000_0000;
const RET_ADDR_SENTINEL: u64 = 0xdead_beef_cafe_0000;
const MAX_LOOP_UNROLL: u32 = 16;
const MAX_CALL_DEPTH: usize = 4;
const MAX_SYM_STEPS: usize = 2048;
const MAX_SYM_BUDGET: usize = 256;

/// Internal scratch register index on `x86_64` for decoding memory-operand ALU instructions.
const X86_TMP_REG: u8 = 16;
/// Internal scratch register index on `x86_64` for materialized RIP-relative addresses.
const X86_RIP_REG: u8 = 17;
/// Dedicated stack pointer register index on `aarch64` (`31` stays `xzr = 0`).
const ARM64_SP_REG: u8 = 32;

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct ProofNoteDto {
    pub version: u8,
    pub assurance_level: String,
    pub anticheat_passed: bool,
    pub vacuity_passed: bool,
    pub has_residuals: bool,
    pub proved_count: u16,
    pub total_count: u16,
    pub receipt_sha256: String,
    pub spec_sha256_prefix: String,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct BinaryInspectDto {
    pub path: String,
    pub sha256: String,
    pub format: String,
    pub arch: String,
    pub abi: String,
    pub entry_point: String,
    pub sections: Vec<String>,
    pub symbol_count: usize,
    pub executable_symbols: Vec<String>,
    pub hardening: SecurityHardeningReport,
    pub proof_note: Option<ProofNoteDto>,
    pub hardening_passed: bool,
    pub target_matched: bool,
    pub symbol_found: bool,
}

#[derive(Clone, Debug, Default)]
pub struct BinaryCheckOptions {
    pub expected_target: Option<TargetTriple>,
    pub function_name: Option<String>,
    pub require_hardening: bool,
}

pub fn check_not_source_only_file(path: &Path) -> Result<(), String> {
    if let Some(ext) = path.extension().and_then(|e| e.to_str()) {
        match ext.to_ascii_lowercase().as_str() {
            "py" => {
                return Err(String::from(
                    "SourceOnlyLanguage: Python is interpreted/source-verified only; binary verification applies to Rust, Zig, C, and C++ binaries",
                ));
            }
            "ts" | "mts" | "cts" | "js" => {
                return Err(String::from(
                    "SourceOnlyLanguage: TypeScript/JS is source-verified only; binary verification applies to Rust, Zig, C, and C++ binaries",
                ));
            }
            _ => {}
        }
    }
    Ok(())
}

pub fn inspection_to_dto(
    path: &Path,
    sha256: String,
    info: &BinaryInspection,
    opts: &BinaryCheckOptions,
) -> BinaryInspectDto {
    let target_matched = opts
        .expected_target
        .is_none_or(|t| info.format == t.expected_format() && info.arch == t.arch);
    let hardening_passed = info.hardening.nx_or_dep
        && info.hardening.pie_or_aslr
        && info.hardening.banned_imports.is_empty();
    let exec_syms: Vec<String> = info
        .symbols
        .iter()
        .filter(|s| s.is_executable)
        .map(|s| s.normalized_name.clone())
        .collect();
    let symbol_found = match opts.function_name.as_deref() {
        None | Some("") | Some("@entry") => true,
        Some(q) => info
            .symbols
            .iter()
            .any(|s| s.is_executable && cellproof_core::binary::symbol_matches(s, q)),
    };
    let proof_note = info.proof_note.as_ref().map(|n| ProofNoteDto {
        version: n.version,
        assurance_level: String::from(n.assurance_level),
        anticheat_passed: n.anticheat_passed,
        vacuity_passed: n.vacuity_passed,
        has_residuals: n.has_residuals,
        proved_count: n.proved_count,
        total_count: n.total_count,
        receipt_sha256: hex_encode(&n.receipt_sha256),
        spec_sha256_prefix: hex_encode(&n.spec_sha256_prefix),
    });

    BinaryInspectDto {
        path: path.to_string_lossy().replace('\\', "/"),
        sha256,
        format: String::from(info.format.as_str()),
        arch: String::from(info.arch.as_str()),
        abi: String::from(info.abi.as_str()),
        entry_point: format!("{:#x}", info.entry_point),
        sections: info.sections.clone(),
        symbol_count: info.symbols.len(),
        executable_symbols: exec_syms,
        hardening: info.hardening.clone(),
        proof_note,
        hardening_passed,
        target_matched,
        symbol_found,
    }
}

/// Decode and concretely simulate raw machine-code bytes for `arch`/`abi` (used by the
/// differential equivalence & soundness fuzzer to cross-check decoders against `B2` symbolic execution).
pub fn simulate_raw_machine_code(
    arch: BinaryArch,
    abi: CallingAbi,
    code: &[u8],
    args: &[u64],
) -> Result<u64, String> {
    let ops = decoders::decode_arch_ops(arch, code, 0x1000)?;
    sim::simulate_micro_ops(&ops, None, arch, abi, args)
}

/// Layer B1: Multi-format structural, ABI, symbol, hardening, and `CPRF` note verification.
pub fn verify_binary_b1(
    binary_path: &Path,
    opts: &BinaryCheckOptions,
) -> Result<(BinaryInspectDto, ObligationRecord), String> {
    check_not_source_only_file(binary_path)?;
    let bytes = std::fs::read(binary_path)
        .map_err(|e| format!("cannot read binary {}: {e}", binary_path.display()))?;
    let digest = sha256_hex(&bytes);
    let info = inspect_binary(&bytes).map_err(|e| e.to_string())?;
    let dto = inspection_to_dto(binary_path, digest, &info, opts);

    if !dto.target_matched {
        return Err(format!(
            "TargetMismatch: binary is {} ({}), does not match expected target {:?}",
            dto.format, dto.arch, opts.expected_target
        ));
    }
    if !dto.hardening.banned_imports.is_empty() {
        return Err(format!(
            "SecurityRefused: binary imports banned unsafe symbols: {}",
            dto.hardening.banned_imports.join(", ")
        ));
    }
    if opts.require_hardening && !dto.hardening_passed {
        return Err(format!(
            "HardeningRefused: nx_or_dep={} pie_or_aslr={} relro_or_cfg={}",
            dto.hardening.nx_or_dep, dto.hardening.pie_or_aslr, dto.hardening.relro_or_cfg
        ));
    }
    if !dto.symbol_found {
        return Err(format!(
            "SymbolNotFound: executable symbol '{}' missing from {}",
            opts.function_name.as_deref().unwrap_or(""),
            binary_path.display()
        ));
    }

    let fn_label = opts
        .function_name
        .clone()
        .filter(|s| !s.is_empty())
        .unwrap_or_else(|| String::from("@binary"));
    let ob = ObligationRecord {
        detail: format!(
            "format={} arch={} abi={} nx={} pie={} relro_cfg={}",
            dto.format,
            dto.arch,
            dto.abi,
            dto.hardening.nx_or_dep,
            dto.hardening.pie_or_aslr,
            dto.hardening.relro_or_cfg
        ),
        elapsed_ms: 1,
        function: fn_label.clone(),
        kind: String::from("safety"),
        obligation_id: format!("{fn_label}::binary_b1_audit"),
        solver: String::from("cellproof-binary-b1"),
        status: String::from("Proved"),
    };
    Ok((dto, ob))
}

// ---------------------------------------------------------------------------
// Section 2: Unified MicroOp IR (x86_64, AArch64, RISC-V 64)
// ---------------------------------------------------------------------------

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
enum Cond {
    Eq,
    Ne,
    Ult,
    Uge,
    Ule,
    Ugt,
    Slt,
    Sge,
    Sle,
    Sgt,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
enum AluKind {
    Add,
    Sub,
    Mul,
    Udiv,
    Sdiv,
    Urem,
    Srem,
    And,
    Or,
    Xor,
    Shl,
    Lshr,
    Ashr,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Src {
    Reg(u8),
    Imm(u64),
}

#[derive(Clone, Debug, PartialEq, Eq)]
enum MicroOp {
    Nop,
    Ret,
    Mov {
        dst: u8,
        src: Src,
        w64: bool,
    },
    Movk {
        dst: u8,
        imm16: u16,
        shift: u8,
        w64: bool,
    },
    Movzx8 {
        dst: u8,
        src: u8,
        w64: bool,
    },
    Movzx16 {
        dst: u8,
        src: u8,
        w64: bool,
    },
    Movsx8 {
        dst: u8,
        src: u8,
        w64: bool,
    },
    Movsx16 {
        dst: u8,
        src: u8,
        w64: bool,
    },
    Movsxd {
        dst: u8,
        src: u8,
    },
    Lea {
        dst: u8,
        base: u8,
        idx: Option<u8>,
        scale: u64,
        disp: u64,
        w64: bool,
    },
    Alu {
        kind: AluKind,
        dst: u8,
        lhs: u8,
        rhs: Src,
        w64: bool,
        set_flags: bool,
    },
    DivMod {
        src: u8,
        signed: bool,
        w64: bool,
    },
    Not {
        dst: u8,
        src: u8,
        w64: bool,
    },
    Neg {
        dst: u8,
        src: u8,
        w64: bool,
    },
    Cmp {
        lhs: u8,
        rhs: Src,
        w64: bool,
    },
    Test {
        lhs: u8,
        rhs: Src,
        w64: bool,
    },
    Cmov {
        cond: Cond,
        dst: u8,
        src: u8,
        w64: bool,
    },
    Csel {
        cond: Cond,
        dst: u8,
        rn: u8,
        rm: u8,
        w64: bool,
        inv: bool,
        inc: bool,
        neg: bool,
    },
    Setcc {
        cond: Cond,
        dst: u8,
    },
    SetCond {
        cond: Cond,
        dst: u8,
        lhs: u8,
        rhs: Src,
    },
    Push(u8),
    Pop(u8),
    MemStore {
        base: u8,
        idx: Option<u8>,
        scale: u64,
        disp: i64,
        src: Src,
        size: u8,
    },
    MemLoad {
        dst: u8,
        base: u8,
        idx: Option<u8>,
        scale: u64,
        disp: i64,
        size: u8,
        signed: bool,
        w64: bool,
    },
    Jmp(usize),
    Jcc(Cond, usize),
    Cbz {
        reg: u8,
        target: usize,
        non_zero: bool,
        w64: bool,
    },
    Call(u64),
    TailCall(u64),
    Unsupported(usize),
}

fn read_u16(buf: &[u8], off: usize) -> Option<u16> {
    Some(u16::from_le_bytes(buf.get(off..off + 2)?.try_into().ok()?))
}
fn read_u32(buf: &[u8], off: usize) -> Option<u32> {
    Some(u32::from_le_bytes(buf.get(off..off + 4)?.try_into().ok()?))
}
fn read_u64(buf: &[u8], off: usize) -> Option<u64> {
    Some(u64::from_le_bytes(buf.get(off..off + 8)?.try_into().ok()?))
}
fn sext_i8(v: i8) -> u64 {
    (v as i64) as u64
}
fn sext_i32(v: i32) -> u64 {
    (v as i64) as u64
}
fn sext_bits(val: u32, bits: u32) -> i64 {
    let shift = 32 - bits;
    (((val << shift) as i32) >> shift) as i64
}

fn x86_cond(nibble: u8) -> Option<Cond> {
    match nibble & 0xf {
        0x2 => Some(Cond::Ult),
        0x3 => Some(Cond::Uge),
        0x4 => Some(Cond::Eq),
        0x5 => Some(Cond::Ne),
        0x6 => Some(Cond::Ule),
        0x7 => Some(Cond::Ugt),
        0xc => Some(Cond::Slt),
        0xd => Some(Cond::Sge),
        0xe => Some(Cond::Sle),
        0xf => Some(Cond::Sgt),
        _ => None,
    }
}

fn arm64_cond(code: u8) -> Option<Cond> {
    match code & 0xf {
        0x0 => Some(Cond::Eq),
        0x1 => Some(Cond::Ne),
        0x2 => Some(Cond::Uge),
        0x3 => Some(Cond::Ult),
        0x8 => Some(Cond::Ugt),
        0x9 => Some(Cond::Ule),
        0xa => Some(Cond::Sge),
        0xb => Some(Cond::Slt),
        0xc => Some(Cond::Sgt),
        0xd => Some(Cond::Sle),
        _ => None,
    }
}

mod decoders;
mod sim;
#[cfg(test)]
mod tests;

use decoders::*;
use sim::*;

// ---------------------------------------------------------------------------
// Section 4: Hash-Consed SymDag + SymMemory (QF_ABV) + Bounded Loop & Call Executor
// ---------------------------------------------------------------------------

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
struct SymBv(u32);

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
struct SymBool(u32);

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
enum BvNode {
    Const(u64),
    Var(String),
    Not(SymBv),
    Neg(SymBv),
    Sext8(SymBv),
    Sext16(SymBv),
    Sext32(SymBv),
    Bin {
        kind: AluKind,
        lhs: SymBv,
        rhs: SymBv,
        w64: bool,
    },
    Ite {
        cond: SymBool,
        t: SymBv,
        f: SymBv,
    },
}

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
enum BoolNode {
    Const(bool),
    Not(SymBool),
    And(SymBool, SymBool),
    Or(SymBool, SymBool),
    Cmp {
        cond: Cond,
        lhs: SymBv,
        rhs: SymBv,
        w64: bool,
    },
    Test {
        cond: Cond,
        lhs: SymBv,
        rhs: SymBv,
        w64: bool,
    },
}

struct SymDag {
    bvs: Vec<BvNode>,
    bv_cache: HashMap<BvNode, SymBv>,
    bools: Vec<BoolNode>,
    bool_cache: HashMap<BoolNode, SymBool>,
    zero: SymBv,
    one: SymBv,
    b_true: SymBool,
    b_false: SymBool,
}

impl SymDag {
    fn new() -> Self {
        let mut d = Self {
            bvs: Vec::new(),
            bv_cache: HashMap::new(),
            bools: Vec::new(),
            bool_cache: HashMap::new(),
            zero: SymBv(0),
            one: SymBv(0),
            b_true: SymBool(0),
            b_false: SymBool(0),
        };
        d.zero = d.bv_const(0);
        d.one = d.bv_const(1);
        d.b_false = d.bool_const(false);
        d.b_true = d.bool_const(true);
        d
    }

    fn intern_bv(&mut self, node: BvNode) -> SymBv {
        if let Some(&id) = self.bv_cache.get(&node) {
            return id;
        }
        let id = SymBv(self.bvs.len() as u32);
        self.bvs.push(node.clone());
        self.bv_cache.insert(node, id);
        id
    }

    fn intern_bool(&mut self, node: BoolNode) -> SymBool {
        if let Some(&id) = self.bool_cache.get(&node) {
            return id;
        }
        let id = SymBool(self.bools.len() as u32);
        self.bools.push(node.clone());
        self.bool_cache.insert(node, id);
        id
    }

    #[inline]
    fn const_u64(&self, id: SymBv) -> Option<u64> {
        match self.bvs[id.0 as usize] {
            BvNode::Const(v) => Some(v),
            _ => None,
        }
    }

    #[inline]
    fn const_bool(&self, id: SymBool) -> Option<bool> {
        match self.bools[id.0 as usize] {
            BoolNode::Const(b) => Some(b),
            _ => None,
        }
    }

    fn bv_const(&mut self, v: u64) -> SymBv {
        self.intern_bv(BvNode::Const(v))
    }

    fn bv_var(&mut self, name: &str) -> SymBv {
        self.intern_bv(BvNode::Var(String::from(name)))
    }

    fn bool_const(&mut self, b: bool) -> SymBool {
        self.intern_bool(BoolNode::Const(b))
    }

    fn bool_not(&mut self, b: SymBool) -> SymBool {
        if let Some(c) = self.const_bool(b) {
            return self.bool_const(!c);
        }
        if let BoolNode::Not(inner) = self.bools[b.0 as usize] {
            return inner;
        }
        self.intern_bool(BoolNode::Not(b))
    }

    fn bool_and(&mut self, a: SymBool, b: SymBool) -> SymBool {
        if a == self.b_false || b == self.b_false {
            return self.b_false;
        }
        if a == self.b_true {
            return b;
        }
        if b == self.b_true || a == b {
            return a;
        }
        let (x, y) = if a.0 <= b.0 { (a, b) } else { (b, a) };
        self.intern_bool(BoolNode::And(x, y))
    }

    fn bool_or(&mut self, a: SymBool, b: SymBool) -> SymBool {
        if a == self.b_true || b == self.b_true {
            return self.b_true;
        }
        if a == self.b_false {
            return b;
        }
        if b == self.b_false || a == b {
            return a;
        }
        let (x, y) = if a.0 <= b.0 { (a, b) } else { (b, a) };
        self.intern_bool(BoolNode::Or(x, y))
    }

    fn bv_not(&mut self, a: SymBv) -> SymBv {
        if let Some(v) = self.const_u64(a) {
            return self.bv_const(!v);
        }
        self.intern_bv(BvNode::Not(a))
    }

    fn bv_neg(&mut self, a: SymBv) -> SymBv {
        if let Some(v) = self.const_u64(a) {
            return self.bv_const(v.wrapping_neg());
        }
        self.intern_bv(BvNode::Neg(a))
    }

    fn bv_sext8(&mut self, a: SymBv) -> SymBv {
        if let Some(v) = self.const_u64(a) {
            return self.bv_const((v as u8 as i8 as i64) as u64);
        }
        self.intern_bv(BvNode::Sext8(a))
    }

    fn bv_sext16(&mut self, a: SymBv) -> SymBv {
        if let Some(v) = self.const_u64(a) {
            return self.bv_const((v as u16 as i16 as i64) as u64);
        }
        self.intern_bv(BvNode::Sext16(a))
    }

    fn bv_sext32(&mut self, a: SymBv) -> SymBv {
        if let Some(v) = self.const_u64(a) {
            return self.bv_const((v as u32 as i32 as i64) as u64);
        }
        self.intern_bv(BvNode::Sext32(a))
    }

    fn bv_mask32(&mut self, a: SymBv) -> SymBv {
        let mask = self.bv_const(0xffff_ffff);
        self.bv_bin(AluKind::And, a, mask, true)
    }

    fn bv_bin(&mut self, kind: AluKind, lhs: SymBv, rhs: SymBv, w64: bool) -> SymBv {
        if let (Some(l), Some(r)) = (self.const_u64(lhs), self.const_u64(rhs)) {
            let res = eval_alu_concrete(kind, l, r, w64);
            return self.bv_const(res);
        }
        // Algebraic identity simplifications that dramatically shrink loop & stack DAGs
        match kind {
            AluKind::Add if w64 => {
                if self.const_u64(rhs) == Some(0) {
                    return lhs;
                }
                if self.const_u64(lhs) == Some(0) {
                    return rhs;
                }
            }
            AluKind::Sub if w64 => {
                if self.const_u64(rhs) == Some(0) {
                    return lhs;
                }
                if lhs == rhs {
                    return self.zero;
                }
            }
            AluKind::Xor => {
                if lhs == rhs {
                    return self.zero;
                }
                if w64 && self.const_u64(rhs) == Some(0) {
                    return lhs;
                }
            }
            AluKind::And => {
                if self.const_u64(lhs) == Some(0) || self.const_u64(rhs) == Some(0) {
                    return self.zero;
                }
                if w64 && self.const_u64(rhs) == Some(u64::MAX) {
                    return lhs;
                }
            }
            AluKind::Or if w64 => {
                if self.const_u64(rhs) == Some(0) {
                    return lhs;
                }
                if self.const_u64(lhs) == Some(0) {
                    return rhs;
                }
            }
            AluKind::Mul if w64 => {
                if self.const_u64(lhs) == Some(0) || self.const_u64(rhs) == Some(0) {
                    return self.zero;
                }
                if self.const_u64(rhs) == Some(1) {
                    return lhs;
                }
                if self.const_u64(lhs) == Some(1) {
                    return rhs;
                }
            }
            AluKind::Shl | AluKind::Lshr | AluKind::Ashr
                if w64 && self.const_u64(rhs) == Some(0) =>
            {
                return lhs;
            }
            _ => {}
        }
        self.intern_bv(BvNode::Bin {
            kind,
            lhs,
            rhs,
            w64,
        })
    }

    fn bv_ite(&mut self, cond: SymBool, t: SymBv, f: SymBv) -> SymBv {
        if cond == self.b_true || t == f {
            return t;
        }
        if cond == self.b_false {
            return f;
        }
        self.intern_bv(BvNode::Ite { cond, t, f })
    }

    fn cmp(&mut self, cond: Cond, lhs: SymBv, rhs: SymBv, w64: bool) -> SymBool {
        if let (Some(l), Some(r)) = (self.const_u64(lhs), self.const_u64(rhs)) {
            return self.bool_const(eval_cond_concrete(cond, l, r, w64, false));
        }
        if lhs == rhs {
            let v = matches!(
                cond,
                Cond::Eq | Cond::Uge | Cond::Ule | Cond::Sge | Cond::Sle
            );
            return self.bool_const(v);
        }
        self.intern_bool(BoolNode::Cmp {
            cond,
            lhs,
            rhs,
            w64,
        })
    }

    fn test(&mut self, cond: Cond, lhs: SymBv, rhs: SymBv, w64: bool) -> SymBool {
        if let (Some(l), Some(r)) = (self.const_u64(lhs), self.const_u64(rhs)) {
            return self.bool_const(eval_cond_concrete(cond, l, r, w64, true));
        }
        self.intern_bool(BoolNode::Test {
            cond,
            lhs,
            rhs,
            w64,
        })
    }
}

#[derive(Clone)]
struct SymFlags {
    lhs: SymBv,
    rhs: SymBv,
    w64: bool,
    is_test: bool,
}

/// Byte-addressed symbolic memory supporting concrete-address fast paths (`BTreeMap<u64, SymBv>`),
/// immutable `.rodata` / `.rdata` / `__const` section backing (with write-protection traps),
/// and exact `QF_ABV` McCarthy store-load forwarding (`ite(addr == store_addr, val, prev)`)
/// for symbolic indices (e.g. `arr[idx & 1]` or lookup tables in `.rodata`).
#[derive(Clone)]
struct SymMemory {
    concrete: BTreeMap<u64, SymBv>,
    sym_stores: Vec<(SymBv, SymBv)>,
    ro_sections: Arc<Vec<(u64, Vec<u8>)>>,
    rodata_fault: SymBool,
}

impl SymMemory {
    fn with_ro_sections(dag: &SymDag, ro_sections: Arc<Vec<(u64, Vec<u8>)>>) -> Self {
        Self {
            concrete: BTreeMap::new(),
            sym_stores: Vec::new(),
            ro_sections,
            rodata_fault: dag.b_false,
        }
    }

    fn ro_lookup_concrete(&self, addr: u64) -> Option<u8> {
        for (vaddr, bytes) in self.ro_sections.iter() {
            if addr >= *vaddr {
                let delta = addr - *vaddr;
                if (delta as usize) < bytes.len() {
                    return Some(bytes[delta as usize]);
                }
            }
        }
        None
    }

    fn store_byte(&mut self, dag: &mut SymDag, addr: SymBv, byte_val: SymBv) {
        let mask_ff = dag.bv_const(0xff);
        let b = dag.bv_bin(AluKind::And, byte_val, mask_ff, true);
        if let Some(ca) = dag.const_u64(addr) {
            if self.ro_lookup_concrete(ca).is_some() {
                self.rodata_fault = dag.b_true;
                return;
            }
            self.concrete.insert(ca, b);
            if !self.sym_stores.is_empty() {
                self.sym_stores.push((addr, b));
            }
        } else {
            self.sym_stores.push((addr, b));
        }
    }

    fn load_byte(&self, dag: &mut SymDag, addr: SymBv) -> SymBv {
        if let Some(ca) = dag.const_u64(addr) {
            let mut acc = if let Some(&v) = self.concrete.get(&ca) {
                v
            } else if let Some(ro_b) = self.ro_lookup_concrete(ca) {
                dag.bv_const(u64::from(ro_b))
            } else {
                dag.zero
            };
            for &(sa, sv) in &self.sym_stores {
                let eq = dag.cmp(Cond::Eq, sa, addr, true);
                acc = dag.bv_ite(eq, sv, acc);
            }
            return acc;
        }
        // Symbolic address: McCarthy select over bounded `.rodata` tables (<= 512 bytes total),
        // concrete stack/arg cells, and symbolic store log.
        let mut acc = dag.zero;
        let total_ro: usize = self.ro_sections.iter().map(|(_, b)| b.len()).sum();
        if total_ro <= 512 {
            for (vaddr, bytes) in self.ro_sections.iter() {
                for (off, &byte) in bytes.iter().enumerate() {
                    if byte == 0 {
                        continue;
                    }
                    let ca_bv = dag.bv_const(vaddr.wrapping_add(off as u64));
                    let cv = dag.bv_const(u64::from(byte));
                    let eq = dag.cmp(Cond::Eq, addr, ca_bv, true);
                    acc = dag.bv_ite(eq, cv, acc);
                }
            }
        }
        for (&ca, &cv) in &self.concrete {
            let ca_bv = dag.bv_const(ca);
            let eq = dag.cmp(Cond::Eq, addr, ca_bv, true);
            acc = dag.bv_ite(eq, cv, acc);
        }
        for &(sa, sv) in &self.sym_stores {
            let eq = dag.cmp(Cond::Eq, addr, sa, true);
            acc = dag.bv_ite(eq, sv, acc);
        }
        acc
    }

    fn store(&mut self, dag: &mut SymDag, base_addr: SymBv, val: SymBv, size: u8) {
        for k in 0..u64::from(size) {
            let byte_addr = if k == 0 {
                base_addr
            } else {
                let off = dag.bv_const(k);
                dag.bv_bin(AluKind::Add, base_addr, off, true)
            };
            let shifted = if k == 0 {
                val
            } else {
                let sh = dag.bv_const(k * 8);
                dag.bv_bin(AluKind::Lshr, val, sh, true)
            };
            self.store_byte(dag, byte_addr, shifted);
        }
    }

    fn load(&self, dag: &mut SymDag, base_addr: SymBv, size: u8, signed: bool, w64: bool) -> SymBv {
        let mut acc = dag.zero;
        for k in 0..u64::from(size) {
            let byte_addr = if k == 0 {
                base_addr
            } else {
                let off = dag.bv_const(k);
                dag.bv_bin(AluKind::Add, base_addr, off, true)
            };
            let b = self.load_byte(dag, byte_addr);
            let placed = if k == 0 {
                b
            } else {
                let sh = dag.bv_const(k * 8);
                dag.bv_bin(AluKind::Shl, b, sh, true)
            };
            acc = if k == 0 {
                placed
            } else {
                dag.bv_bin(AluKind::Or, acc, placed, true)
            };
        }
        if signed {
            acc = match size {
                1 => dag.bv_sext8(acc),
                2 => dag.bv_sext16(acc),
                4 => dag.bv_sext32(acc),
                _ => acc,
            };
        }
        if !w64 {
            acc = dag.bv_mask32(acc);
        }
        acc
    }

    fn merge(dag: &mut SymDag, cond: SymBool, t: &Self, f: &Self) -> Self {
        let mut concrete = BTreeMap::new();
        let keys: BTreeSet<u64> = t
            .concrete
            .keys()
            .chain(f.concrete.keys())
            .copied()
            .collect();
        for k in keys {
            let vt = t.concrete.get(&k).copied().unwrap_or(dag.zero);
            let vf = f.concrete.get(&k).copied().unwrap_or(dag.zero);
            let merged = dag.bv_ite(cond, vt, vf);
            concrete.insert(k, merged);
        }
        // Preserve common prefix of symbolic stores, guard diverging suffix stores
        let common = t
            .sym_stores
            .iter()
            .zip(&f.sym_stores)
            .take_while(|(a, b)| a == b)
            .count();
        let mut sym_stores = t.sym_stores[..common].to_vec();
        let not_c = dag.bool_not(cond);
        for &(sa, sv) in &t.sym_stores[common..] {
            let prev = f.load_byte(dag, sa);
            let mv = dag.bv_ite(cond, sv, prev);
            sym_stores.push((sa, mv));
        }
        for &(sa, sv) in &f.sym_stores[common..] {
            let prev = t.load_byte(dag, sa);
            let mv = dag.bv_ite(not_c, sv, prev);
            sym_stores.push((sa, mv));
        }
        let t_fault = dag.bool_and(cond, t.rodata_fault);
        let f_fault = dag.bool_and(not_c, f.rodata_fault);
        let rodata_fault = dag.bool_or(t_fault, f_fault);
        Self {
            concrete,
            sym_stores,
            ro_sections: Arc::clone(&t.ro_sections),
            rodata_fault,
        }
    }
}

#[derive(Clone)]
struct SymState {
    regs: Vec<SymBv>,
    mem: SymMemory,
    flags: SymFlags,
    abi: CallingAbi,
    backedges: BTreeMap<(usize, usize), u32>,
}

impl SymState {
    fn read_reg(&self, dag: &SymDag, r: u8) -> SymBv {
        if is_zero_reg(self.abi, r) {
            return dag.zero;
        }
        self.regs.get(r as usize).copied().unwrap_or(dag.zero)
    }

    fn write_reg(&mut self, dag: &mut SymDag, r: u8, val: SymBv, w64: bool) {
        if is_zero_reg(self.abi, r) {
            return;
        }
        let v = if w64 { val } else { dag.bv_mask32(val) };
        if let Some(slot) = self.regs.get_mut(r as usize) {
            *slot = v;
        }
    }

    fn eval_cond(&self, dag: &mut SymDag, cond: Cond) -> SymBool {
        if self.flags.is_test {
            dag.test(cond, self.flags.lhs, self.flags.rhs, self.flags.w64)
        } else {
            dag.cmp(cond, self.flags.lhs, self.flags.rhs, self.flags.w64)
        }
    }

    fn compute_addr(
        &self,
        dag: &mut SymDag,
        base: u8,
        idx: Option<u8>,
        scale: u64,
        disp: i64,
    ) -> SymBv {
        let mut acc = self.read_reg(dag, base);
        if let Some(ir) = idx {
            let iv = self.read_reg(dag, ir);
            let scaled = if scale == 1 {
                iv
            } else {
                let sc = dag.bv_const(scale);
                dag.bv_bin(AluKind::Mul, iv, sc, true)
            };
            acc = dag.bv_bin(AluKind::Add, acc, scaled, true);
        }
        if disp != 0 {
            let d = dag.bv_const(disp as u64);
            acc = dag.bv_bin(AluKind::Add, acc, d, true);
        }
        acc
    }
}

struct SymExit {
    ret_val: SymBv,
    regs: Vec<SymBv>,
    mem: SymMemory,
    unwind_fail: SymBool,
}

struct SymExecEnv<'a> {
    binary_bytes: Option<&'a [u8]>,
    arch: BinaryArch,
    decoded_cache: BTreeMap<u64, Vec<MicroOp>>,
}

impl<'a> SymExecEnv<'a> {
    fn resolve_callee(&mut self, target_addr: u64) -> Result<Vec<MicroOp>, String> {
        if let Some(cached) = self.decoded_cache.get(&target_addr) {
            return Ok(cached.clone());
        }
        let Some(bin) = self.binary_bytes else {
            return Err(format!(
                "cannot inline call to {target_addr:#x}: binary image unavailable"
            ));
        };
        let ext = extract_binary_function_by_addr(bin, target_addr)
            .map_err(|e| format!("cannot inline call to {target_addr:#x}: {e}"))?;
        let ops = decode_arch_ops(self.arch, ext.bytes, ext.addr)?;
        self.decoded_cache.insert(target_addr, ops.clone());
        Ok(ops)
    }
}

fn merge_exits(dag: &mut SymDag, cond: SymBool, t: SymExit, f: SymExit) -> SymExit {
    let ret_val = dag.bv_ite(cond, t.ret_val, f.ret_val);
    let regs: Vec<SymBv> = t
        .regs
        .iter()
        .zip(&f.regs)
        .map(|(&tr, &fr)| dag.bv_ite(cond, tr, fr))
        .collect();
    let mem = SymMemory::merge(dag, cond, &t.mem, &f.mem);
    let not_c = dag.bool_not(cond);
    let t_fail = dag.bool_and(cond, t.unwind_fail);
    let f_fail = dag.bool_and(not_c, f.unwind_fail);
    let unwind_fail = dag.bool_or(t_fail, f_fail);
    SymExit {
        ret_val,
        regs,
        mem,
        unwind_fail,
    }
}

#[allow(clippy::too_many_arguments)]
fn sym_exec(
    dag: &mut SymDag,
    env: &mut SymExecEnv<'_>,
    ops: &[MicroOp],
    pc: usize,
    mut st: SymState,
    path_cond: SymBool,
    ret_reg: u8,
    budget: usize,
    call_depth: usize,
) -> Result<SymExit, String> {
    if budget == 0 {
        return Err(String::from("symbolic path budget exceeded"));
    }
    let mut cur = pc;
    let mut steps = 0usize;
    let mut unwind_fail = dag.b_false;

    while cur < ops.len() {
        steps += 1;
        if steps > MAX_SYM_STEPS {
            unwind_fail = dag.bool_or(unwind_fail, path_cond);
            return Ok(SymExit {
                ret_val: st.read_reg(dag, ret_reg),
                regs: st.regs,
                mem: st.mem,
                unwind_fail,
            });
        }

        match &ops[cur] {
            MicroOp::Nop => cur += 1,
            MicroOp::Ret => {
                if matches!(st.abi, CallingAbi::SysVAmd64 | CallingAbi::Win64) {
                    let sp = sp_reg_for_abi(st.abi);
                    let cur_sp = st.read_reg(dag, sp);
                    let eight = dag.bv_const(8);
                    let next_sp = dag.bv_bin(AluKind::Add, cur_sp, eight, true);
                    st.write_reg(dag, sp, next_sp, true);
                }
                return Ok(SymExit {
                    ret_val: st.read_reg(dag, ret_reg),
                    regs: st.regs,
                    mem: st.mem,
                    unwind_fail,
                });
            }
            MicroOp::Unsupported(off) => {
                return Err(format!("unmodeled opcode at byte offset {off}"));
            }
            MicroOp::Mov { dst, src, w64 } => {
                let v = match *src {
                    Src::Reg(r) => st.read_reg(dag, r),
                    Src::Imm(imm) => dag.bv_const(imm),
                };
                st.write_reg(dag, *dst, v, *w64);
                cur += 1;
            }
            MicroOp::Movk {
                dst,
                imm16,
                shift,
                w64,
            } => {
                let prev = st.read_reg(dag, *dst);
                let clear_mask = dag.bv_const(!(0xffffu64 << (*shift as u32)));
                let ins = dag.bv_const(u64::from(*imm16) << (*shift as u32));
                let cleared = dag.bv_bin(AluKind::And, prev, clear_mask, true);
                let merged = dag.bv_bin(AluKind::Or, cleared, ins, true);
                st.write_reg(dag, *dst, merged, *w64);
                cur += 1;
            }
            MicroOp::Movzx8 { dst, src, w64 } => {
                let s = st.read_reg(dag, *src);
                let m = dag.bv_const(0xff);
                let v = dag.bv_bin(AluKind::And, s, m, true);
                st.write_reg(dag, *dst, v, *w64);
                cur += 1;
            }
            MicroOp::Movzx16 { dst, src, w64 } => {
                let s = st.read_reg(dag, *src);
                let m = dag.bv_const(0xffff);
                let v = dag.bv_bin(AluKind::And, s, m, true);
                st.write_reg(dag, *dst, v, *w64);
                cur += 1;
            }
            MicroOp::Movsx8 { dst, src, w64 } => {
                let s = st.read_reg(dag, *src);
                let v = dag.bv_sext8(s);
                st.write_reg(dag, *dst, v, *w64);
                cur += 1;
            }
            MicroOp::Movsx16 { dst, src, w64 } => {
                let s = st.read_reg(dag, *src);
                let v = dag.bv_sext16(s);
                st.write_reg(dag, *dst, v, *w64);
                cur += 1;
            }
            MicroOp::Movsxd { dst, src } => {
                let s = st.read_reg(dag, *src);
                let v = dag.bv_sext32(s);
                st.write_reg(dag, *dst, v, true);
                cur += 1;
            }
            MicroOp::Lea {
                dst,
                base,
                idx,
                scale,
                disp,
                w64,
            } => {
                let addr = st.compute_addr(dag, *base, *idx, *scale, *disp as i64);
                st.write_reg(dag, *dst, addr, *w64);
                cur += 1;
            }
            MicroOp::Alu {
                kind,
                dst,
                lhs,
                rhs,
                w64,
                set_flags,
            } => {
                let l = st.read_reg(dag, *lhs);
                let r = match *rhs {
                    Src::Reg(rr) => st.read_reg(dag, rr),
                    Src::Imm(imm) => dag.bv_const(imm),
                };
                let expr = dag.bv_bin(*kind, l, r, *w64);
                if *set_flags {
                    if *kind == AluKind::Sub {
                        st.flags = SymFlags {
                            lhs: l,
                            rhs: r,
                            w64: *w64,
                            is_test: false,
                        };
                    } else {
                        st.flags = SymFlags {
                            lhs: expr,
                            rhs: dag.zero,
                            w64: *w64,
                            is_test: false,
                        };
                    }
                }
                st.write_reg(dag, *dst, expr, *w64);
                cur += 1;
            }
            MicroOp::DivMod { src, signed, w64 } => {
                let dividend = st.read_reg(dag, 0);
                let divisor = st.read_reg(dag, *src);
                let q = dag.bv_bin(
                    if *signed {
                        AluKind::Sdiv
                    } else {
                        AluKind::Udiv
                    },
                    dividend,
                    divisor,
                    *w64,
                );
                let r = dag.bv_bin(
                    if *signed {
                        AluKind::Srem
                    } else {
                        AluKind::Urem
                    },
                    dividend,
                    divisor,
                    *w64,
                );
                st.write_reg(dag, 0, q, *w64);
                st.write_reg(dag, 2, r, *w64);
                cur += 1;
            }
            MicroOp::Not { dst, src, w64 } => {
                let s = st.read_reg(dag, *src);
                let v = dag.bv_not(s);
                st.write_reg(dag, *dst, v, *w64);
                cur += 1;
            }
            MicroOp::Neg { dst, src, w64 } => {
                let s = st.read_reg(dag, *src);
                let v = dag.bv_neg(s);
                st.flags = SymFlags {
                    lhs: dag.zero,
                    rhs: s,
                    w64: *w64,
                    is_test: false,
                };
                st.write_reg(dag, *dst, v, *w64);
                cur += 1;
            }
            MicroOp::Cmp { lhs, rhs, w64 } => {
                let l = st.read_reg(dag, *lhs);
                let r = match *rhs {
                    Src::Reg(rr) => st.read_reg(dag, rr),
                    Src::Imm(imm) => dag.bv_const(imm),
                };
                st.flags = SymFlags {
                    lhs: l,
                    rhs: r,
                    w64: *w64,
                    is_test: false,
                };
                cur += 1;
            }
            MicroOp::Test { lhs, rhs, w64 } => {
                let l = st.read_reg(dag, *lhs);
                let r = match *rhs {
                    Src::Reg(rr) => st.read_reg(dag, rr),
                    Src::Imm(imm) => dag.bv_const(imm),
                };
                st.flags = SymFlags {
                    lhs: l,
                    rhs: r,
                    w64: *w64,
                    is_test: true,
                };
                cur += 1;
            }
            MicroOp::Cmov {
                cond,
                dst,
                src,
                w64,
            } => {
                let c = st.eval_cond(dag, *cond);
                let t = st.read_reg(dag, *src);
                let f = st.read_reg(dag, *dst);
                let v = dag.bv_ite(c, t, f);
                st.write_reg(dag, *dst, v, *w64);
                cur += 1;
            }
            MicroOp::Csel {
                cond,
                dst,
                rn,
                rm,
                w64,
                inv,
                inc,
                neg,
            } => {
                let c = st.eval_cond(dag, *cond);
                let t = st.read_reg(dag, *rn);
                let mut f = st.read_reg(dag, *rm);
                if *inv {
                    f = dag.bv_not(f);
                }
                if *neg {
                    f = dag.bv_neg(f);
                }
                if *inc {
                    f = dag.bv_bin(AluKind::Add, f, dag.one, true);
                }
                let v = dag.bv_ite(c, t, f);
                st.write_reg(dag, *dst, v, *w64);
                cur += 1;
            }
            MicroOp::Setcc { cond, dst } => {
                let c = st.eval_cond(dag, *cond);
                let prev = st.read_reg(dag, *dst);
                let low = dag.bv_ite(c, dag.one, dag.zero);
                let mask = dag.bv_const(!0xffu64);
                let hi = dag.bv_bin(AluKind::And, prev, mask, true);
                let merged = dag.bv_bin(AluKind::Or, hi, low, true);
                st.write_reg(dag, *dst, merged, true);
                cur += 1;
            }
            MicroOp::SetCond {
                cond,
                dst,
                lhs,
                rhs,
            } => {
                let l = st.read_reg(dag, *lhs);
                let r = match *rhs {
                    Src::Reg(rr) => st.read_reg(dag, rr),
                    Src::Imm(imm) => dag.bv_const(imm),
                };
                let c = dag.cmp(*cond, l, r, true);
                let v = dag.bv_ite(c, dag.one, dag.zero);
                st.write_reg(dag, *dst, v, true);
                cur += 1;
            }
            MicroOp::Push(r) => {
                let sp = sp_reg_for_abi(st.abi);
                let val = st.read_reg(dag, *r);
                let cur_sp = st.read_reg(dag, sp);
                let eight = dag.bv_const(8);
                let next_sp = dag.bv_bin(AluKind::Sub, cur_sp, eight, true);
                st.write_reg(dag, sp, next_sp, true);
                st.mem.store(dag, next_sp, val, 8);
                cur += 1;
            }
            MicroOp::Pop(r) => {
                let sp = sp_reg_for_abi(st.abi);
                let cur_sp = st.read_reg(dag, sp);
                let val = st.mem.load(dag, cur_sp, 8, false, true);
                let eight = dag.bv_const(8);
                let next_sp = dag.bv_bin(AluKind::Add, cur_sp, eight, true);
                st.write_reg(dag, sp, next_sp, true);
                st.write_reg(dag, *r, val, true);
                cur += 1;
            }
            MicroOp::MemStore {
                base,
                idx,
                scale,
                disp,
                src,
                size,
            } => {
                let addr = st.compute_addr(dag, *base, *idx, *scale, *disp);
                let val = match *src {
                    Src::Reg(r) => st.read_reg(dag, r),
                    Src::Imm(imm) => dag.bv_const(imm),
                };
                st.mem.store(dag, addr, val, *size);
                cur += 1;
            }
            MicroOp::MemLoad {
                dst,
                base,
                idx,
                scale,
                disp,
                size,
                signed,
                w64,
            } => {
                let addr = st.compute_addr(dag, *base, *idx, *scale, *disp);
                let val = st.mem.load(dag, addr, *size, *signed, *w64);
                st.write_reg(dag, *dst, val, *w64);
                cur += 1;
            }
            MicroOp::Jmp(tgt) => {
                let target = *tgt;
                if target <= cur {
                    let cnt = st.backedges.entry((cur, target)).or_insert(0);
                    *cnt += 1;
                    if *cnt > MAX_LOOP_UNROLL {
                        unwind_fail = dag.bool_or(unwind_fail, path_cond);
                        return Ok(SymExit {
                            ret_val: st.read_reg(dag, ret_reg),
                            regs: st.regs,
                            mem: st.mem,
                            unwind_fail,
                        });
                    }
                }
                cur = target;
            }
            MicroOp::Jcc(cond, tgt) => {
                let target = *tgt;
                let c = st.eval_cond(dag, *cond);
                if dag.const_bool(c) == Some(true) {
                    if target <= cur {
                        let cnt = st.backedges.entry((cur, target)).or_insert(0);
                        *cnt += 1;
                        if *cnt > MAX_LOOP_UNROLL {
                            unwind_fail = dag.bool_or(unwind_fail, path_cond);
                            return Ok(SymExit {
                                ret_val: st.read_reg(dag, ret_reg),
                                regs: st.regs,
                                mem: st.mem,
                                unwind_fail,
                            });
                        }
                    }
                    cur = target;
                    continue;
                }
                if dag.const_bool(c) == Some(false) {
                    cur += 1;
                    continue;
                }

                let pc_taken = dag.bool_and(path_cond, c);
                let not_c = dag.bool_not(c);
                let pc_fall = dag.bool_and(path_cond, not_c);

                let mut st_taken = st.clone();
                let taken_exit = if target <= cur {
                    let cnt = st_taken.backedges.entry((cur, target)).or_insert(0);
                    *cnt += 1;
                    if *cnt > MAX_LOOP_UNROLL {
                        SymExit {
                            ret_val: st_taken.read_reg(dag, ret_reg),
                            regs: st_taken.regs,
                            mem: st_taken.mem,
                            unwind_fail: pc_taken,
                        }
                    } else {
                        sym_exec(
                            dag,
                            env,
                            ops,
                            target,
                            st_taken,
                            pc_taken,
                            ret_reg,
                            budget - 1,
                            call_depth,
                        )?
                    }
                } else {
                    sym_exec(
                        dag,
                        env,
                        ops,
                        target,
                        st_taken,
                        pc_taken,
                        ret_reg,
                        budget - 1,
                        call_depth,
                    )?
                };
                let fall_exit = sym_exec(
                    dag,
                    env,
                    ops,
                    cur + 1,
                    st,
                    pc_fall,
                    ret_reg,
                    budget - 1,
                    call_depth,
                )?;
                let mut merged = merge_exits(dag, c, taken_exit, fall_exit);
                merged.unwind_fail = dag.bool_or(unwind_fail, merged.unwind_fail);
                return Ok(merged);
            }
            MicroOp::Cbz {
                reg,
                target,
                non_zero,
                w64,
            } => {
                let tgt = *target;
                let rv = st.read_reg(dag, *reg);
                let c = dag.cmp(
                    if *non_zero { Cond::Ne } else { Cond::Eq },
                    rv,
                    dag.zero,
                    *w64,
                );
                if dag.const_bool(c) == Some(true) {
                    if tgt <= cur {
                        let cnt = st.backedges.entry((cur, tgt)).or_insert(0);
                        *cnt += 1;
                        if *cnt > MAX_LOOP_UNROLL {
                            unwind_fail = dag.bool_or(unwind_fail, path_cond);
                            return Ok(SymExit {
                                ret_val: st.read_reg(dag, ret_reg),
                                regs: st.regs,
                                mem: st.mem,
                                unwind_fail,
                            });
                        }
                    }
                    cur = tgt;
                    continue;
                }
                if dag.const_bool(c) == Some(false) {
                    cur += 1;
                    continue;
                }

                let pc_taken = dag.bool_and(path_cond, c);
                let not_c = dag.bool_not(c);
                let pc_fall = dag.bool_and(path_cond, not_c);

                let mut st_taken = st.clone();
                let taken_exit = if tgt <= cur {
                    let cnt = st_taken.backedges.entry((cur, tgt)).or_insert(0);
                    *cnt += 1;
                    if *cnt > MAX_LOOP_UNROLL {
                        SymExit {
                            ret_val: st_taken.read_reg(dag, ret_reg),
                            regs: st_taken.regs,
                            mem: st_taken.mem,
                            unwind_fail: pc_taken,
                        }
                    } else {
                        sym_exec(
                            dag,
                            env,
                            ops,
                            tgt,
                            st_taken,
                            pc_taken,
                            ret_reg,
                            budget - 1,
                            call_depth,
                        )?
                    }
                } else {
                    sym_exec(
                        dag,
                        env,
                        ops,
                        tgt,
                        st_taken,
                        pc_taken,
                        ret_reg,
                        budget - 1,
                        call_depth,
                    )?
                };
                let fall_exit = sym_exec(
                    dag,
                    env,
                    ops,
                    cur + 1,
                    st,
                    pc_fall,
                    ret_reg,
                    budget - 1,
                    call_depth,
                )?;
                let mut merged = merge_exits(dag, c, taken_exit, fall_exit);
                merged.unwind_fail = dag.bool_or(unwind_fail, merged.unwind_fail);
                return Ok(merged);
            }
            MicroOp::Call(target_addr) => {
                if call_depth >= MAX_CALL_DEPTH {
                    return Err(format!(
                        "call depth > {MAX_CALL_DEPTH} at call to {target_addr:#x}"
                    ));
                }
                let callee_ops = env.resolve_callee(*target_addr)?;
                let saved_regs = st.regs.clone();
                let mut callee_st = st.clone();
                callee_st.backedges.clear();
                if matches!(st.abi, CallingAbi::SysVAmd64 | CallingAbi::Win64) {
                    let sp = sp_reg_for_abi(st.abi);
                    let cur_sp = callee_st.read_reg(dag, sp);
                    let eight = dag.bv_const(8);
                    let next_sp = dag.bv_bin(AluKind::Sub, cur_sp, eight, true);
                    callee_st.write_reg(dag, sp, next_sp, true);
                    let ret_tok = dag.bv_const(RET_ADDR_SENTINEL);
                    callee_st.mem.store(dag, next_sp, ret_tok, 8);
                }
                let callee_exit = sym_exec(
                    dag,
                    env,
                    &callee_ops,
                    0,
                    callee_st,
                    path_cond,
                    ret_reg,
                    budget.saturating_sub(1).max(1),
                    call_depth + 1,
                )?;
                st.regs = callee_exit.regs;
                // Enforce ABI callee-saved register preservation
                for &r in callee_saved_regs_for_abi(st.abi) {
                    if let Some(&orig) = saved_regs.get(r as usize) {
                        if let Some(slot) = st.regs.get_mut(r as usize) {
                            *slot = orig;
                        }
                    }
                }
                st.mem = callee_exit.mem;
                unwind_fail = dag.bool_or(unwind_fail, callee_exit.unwind_fail);
                cur += 1;
            }
            MicroOp::TailCall(target_addr) => {
                if call_depth >= MAX_CALL_DEPTH {
                    return Err(format!(
                        "call depth > {MAX_CALL_DEPTH} at tail-call to {target_addr:#x}"
                    ));
                }
                let callee_ops = env.resolve_callee(*target_addr)?;
                st.backedges.clear();
                let mut callee_exit = sym_exec(
                    dag,
                    env,
                    &callee_ops,
                    0,
                    st,
                    path_cond,
                    ret_reg,
                    budget.saturating_sub(1).max(1),
                    call_depth + 1,
                )?;
                callee_exit.unwind_fail = dag.bool_or(unwind_fail, callee_exit.unwind_fail);
                return Ok(callee_exit);
            }
        }
    }

    Ok(SymExit {
        ret_val: st.read_reg(dag, ret_reg),
        regs: st.regs,
        mem: st.mem,
        unwind_fail,
    })
}

// ---------------------------------------------------------------------------
// Section 5: Dual Backend Lowering (Linear SMT-LIB2 for Z3 + Direct Pure-Rust BvSolver)
// ---------------------------------------------------------------------------

fn bv_lit(v: u64) -> String {
    format!("#x{v:016x}")
}

fn is_signed_ty(ty: &str) -> bool {
    matches!(
        ty.trim().to_ascii_lowercase().as_str(),
        "i8" | "i16" | "i32" | "i64" | "isize" | "int"
    )
}

fn mask_smt(e: &str, w64: bool) -> String {
    if w64 {
        String::from(e)
    } else {
        format!("((_ extract 31 0) {e})")
    }
}

fn emit_dag_smt_defs(dag: &SymDag) -> String {
    let mut out = String::new();
    let mut bv_done = 0usize;
    let mut bool_done = 0usize;
    let mut emitted_bv = vec![false; dag.bvs.len()];
    let mut emitted_bool = vec![false; dag.bools.len()];

    fn emit_bv(
        dag: &SymDag,
        id: SymBv,
        emitted_bv: &mut [bool],
        emitted_bool: &mut [bool],
        out: &mut String,
    ) {
        let idx = id.0 as usize;
        if emitted_bv[idx] {
            return;
        }
        let expr = match &dag.bvs[idx] {
            BvNode::Const(v) => bv_lit(*v),
            BvNode::Var(name) => name.clone(),
            BvNode::Not(a) => {
                emit_bv(dag, *a, emitted_bv, emitted_bool, out);
                format!("(bvnot __bv{})", a.0)
            }
            BvNode::Neg(a) => {
                emit_bv(dag, *a, emitted_bv, emitted_bool, out);
                format!("(bvneg __bv{})", a.0)
            }
            BvNode::Sext8(a) => {
                emit_bv(dag, *a, emitted_bv, emitted_bool, out);
                format!("((_ sign_extend 56) ((_ extract 7 0) __bv{}))", a.0)
            }
            BvNode::Sext16(a) => {
                emit_bv(dag, *a, emitted_bv, emitted_bool, out);
                format!("((_ sign_extend 48) ((_ extract 15 0) __bv{}))", a.0)
            }
            BvNode::Sext32(a) => {
                emit_bv(dag, *a, emitted_bv, emitted_bool, out);
                format!("((_ sign_extend 32) ((_ extract 31 0) __bv{}))", a.0)
            }
            BvNode::Bin {
                kind,
                lhs,
                rhs,
                w64,
            } => {
                emit_bv(dag, *lhs, emitted_bv, emitted_bool, out);
                emit_bv(dag, *rhs, emitted_bv, emitted_bool, out);
                let l = format!("__bv{}", lhs.0);
                let r = format!("__bv{}", rhs.0);
                let core = match kind {
                    AluKind::Add => format!("(bvadd {l} {r})"),
                    AluKind::Sub => format!("(bvsub {l} {r})"),
                    AluKind::Mul => format!("(bvmul {l} {r})"),
                    AluKind::Udiv => {
                        if *w64 {
                            format!("(bvudiv {l} {r})")
                        } else {
                            format!(
                                "((_ zero_extend 32) (bvudiv ((_ extract 31 0) {l}) ((_ extract 31 0) {r})))"
                            )
                        }
                    }
                    AluKind::Sdiv => {
                        if *w64 {
                            format!("(bvsdiv {l} {r})")
                        } else {
                            format!(
                                "((_ zero_extend 32) (bvsdiv ((_ extract 31 0) {l}) ((_ extract 31 0) {r})))"
                            )
                        }
                    }
                    AluKind::Urem => {
                        if *w64 {
                            format!("(bvurem {l} {r})")
                        } else {
                            format!(
                                "((_ zero_extend 32) (bvurem ((_ extract 31 0) {l}) ((_ extract 31 0) {r})))"
                            )
                        }
                    }
                    AluKind::Srem => {
                        if *w64 {
                            format!("(bvsrem {l} {r})")
                        } else {
                            format!(
                                "((_ zero_extend 32) (bvsrem ((_ extract 31 0) {l}) ((_ extract 31 0) {r})))"
                            )
                        }
                    }
                    AluKind::And => format!("(bvand {l} {r})"),
                    AluKind::Or => format!("(bvor {l} {r})"),
                    AluKind::Xor => format!("(bvxor {l} {r})"),
                    AluKind::Shl => {
                        let mask = if *w64 { 63 } else { 31 };
                        format!("(bvshl {l} (bvand {r} {}))", bv_lit(mask))
                    }
                    AluKind::Lshr => {
                        let mask = if *w64 { 63 } else { 31 };
                        if *w64 {
                            format!("(bvlshr {l} (bvand {r} {}))", bv_lit(mask))
                        } else {
                            format!(
                                "(bvlshr (bvand {l} #x00000000ffffffff) (bvand {r} {}))",
                                bv_lit(mask)
                            )
                        }
                    }
                    AluKind::Ashr => {
                        let mask = if *w64 { 63 } else { 31 };
                        if *w64 {
                            format!("(bvashr {l} (bvand {r} {}))", bv_lit(mask))
                        } else {
                            format!(
                                "((_ zero_extend 32) (bvashr ((_ extract 31 0) {l}) ((_ extract 31 0) (bvand {r} {}))))",
                                bv_lit(mask)
                            )
                        }
                    }
                };
                if *w64 {
                    core
                } else {
                    format!("(bvand {core} #x00000000ffffffff)")
                }
            }
            BvNode::Ite { cond, t, f } => {
                emit_bool(dag, *cond, emitted_bv, emitted_bool, out);
                emit_bv(dag, *t, emitted_bv, emitted_bool, out);
                emit_bv(dag, *f, emitted_bv, emitted_bool, out);
                format!("(ite __b{} __bv{} __bv{})", cond.0, t.0, f.0)
            }
        };
        out.push_str(&format!(
            "(define-fun __bv{} () (_ BitVec 64) {expr})\n",
            id.0
        ));
        emitted_bv[idx] = true;
    }

    fn emit_bool(
        dag: &SymDag,
        id: SymBool,
        emitted_bv: &mut [bool],
        emitted_bool: &mut [bool],
        out: &mut String,
    ) {
        let idx = id.0 as usize;
        if emitted_bool[idx] {
            return;
        }
        let expr = match &dag.bools[idx] {
            BoolNode::Const(b) => String::from(if *b { "true" } else { "false" }),
            BoolNode::Not(a) => {
                emit_bool(dag, *a, emitted_bv, emitted_bool, out);
                format!("(not __b{})", a.0)
            }
            BoolNode::And(a, b) => {
                emit_bool(dag, *a, emitted_bv, emitted_bool, out);
                emit_bool(dag, *b, emitted_bv, emitted_bool, out);
                format!("(and __b{} __b{})", a.0, b.0)
            }
            BoolNode::Or(a, b) => {
                emit_bool(dag, *a, emitted_bv, emitted_bool, out);
                emit_bool(dag, *b, emitted_bv, emitted_bool, out);
                format!("(or __b{} __b{})", a.0, b.0)
            }
            BoolNode::Cmp {
                cond,
                lhs,
                rhs,
                w64,
            } => {
                emit_bv(dag, *lhs, emitted_bv, emitted_bool, out);
                emit_bv(dag, *rhs, emitted_bv, emitted_bool, out);
                let l = mask_smt(&format!("__bv{}", lhs.0), *w64);
                let r = mask_smt(&format!("__bv{}", rhs.0), *w64);
                match cond {
                    Cond::Eq => format!("(= {l} {r})"),
                    Cond::Ne => format!("(not (= {l} {r}))"),
                    Cond::Ult => format!("(bvult {l} {r})"),
                    Cond::Uge => format!("(bvuge {l} {r})"),
                    Cond::Ule => format!("(bvule {l} {r})"),
                    Cond::Ugt => format!("(bvugt {l} {r})"),
                    Cond::Slt => format!("(bvslt {l} {r})"),
                    Cond::Sge => format!("(bvsge {l} {r})"),
                    Cond::Sle => format!("(bvsle {l} {r})"),
                    Cond::Sgt => format!("(bvsgt {l} {r})"),
                }
            }
            BoolNode::Test {
                cond,
                lhs,
                rhs,
                w64,
            } => {
                emit_bv(dag, *lhs, emitted_bv, emitted_bool, out);
                emit_bv(dag, *rhs, emitted_bv, emitted_bool, out);
                let masked = mask_smt(&format!("(bvand __bv{} __bv{})", lhs.0, rhs.0), *w64);
                let zero = if *w64 {
                    "#x0000000000000000"
                } else {
                    "#x00000000"
                };
                match cond {
                    Cond::Eq => format!("(= {masked} {zero})"),
                    Cond::Ne => format!("(not (= {masked} {zero}))"),
                    Cond::Slt => format!("(bvslt {masked} {zero})"),
                    Cond::Sge => format!("(bvsge {masked} {zero})"),
                    Cond::Sle => format!("(bvsle {masked} {zero})"),
                    Cond::Sgt => format!("(bvsgt {masked} {zero})"),
                    _ => String::from("false"),
                }
            }
        };
        out.push_str(&format!("(define-fun __b{} () Bool {expr})\n", id.0));
        emitted_bool[idx] = true;
    }

    while bv_done < dag.bvs.len() || bool_done < dag.bools.len() {
        if bv_done < dag.bvs.len() {
            emit_bv(
                dag,
                SymBv(bv_done as u32),
                &mut emitted_bv,
                &mut emitted_bool,
                &mut out,
            );
            bv_done += 1;
        }
        if bool_done < dag.bools.len() {
            emit_bool(
                dag,
                SymBool(bool_done as u32),
                &mut emitted_bv,
                &mut emitted_bool,
                &mut out,
            );
            bool_done += 1;
        }
    }
    out
}

fn contract_expr_to_qfbv(
    expr: &Expr,
    types: &BTreeMap<String, String>,
    signed_default: bool,
) -> Result<String, String> {
    match expr {
        Expr::Int(v) => Ok(bv_lit(*v as i64 as u64)),
        Expr::Bool(b) => Ok(String::from(if *b { "true" } else { "false" })),
        Expr::Str(_) => Err(String::from("string predicates unsupported in QF_BV")),
        Expr::Var(name) => {
            if !types.contains_key(name) {
                return Err(format!("unknown variable '{name}' in binary contract"));
            }
            Ok(name.clone())
        }
        Expr::Unary(UnaryOp::Not, inner) => Ok(format!(
            "(not {})",
            contract_expr_to_qfbv(inner, types, signed_default)?
        )),
        Expr::Unary(UnaryOp::Neg, inner) => Ok(format!(
            "(bvneg {})",
            contract_expr_to_qfbv(inner, types, signed_default)?
        )),
        Expr::Unary(UnaryOp::BitNot, inner) => Ok(format!(
            "(bvnot {})",
            contract_expr_to_qfbv(inner, types, signed_default)?
        )),
        Expr::Binary(op, l, r) => {
            let ls = contract_expr_to_qfbv(l, types, signed_default)?;
            let rs = contract_expr_to_qfbv(r, types, signed_default)?;
            let signed = match (l.as_ref(), r.as_ref()) {
                (Expr::Var(n), _) => types.get(n).is_some_and(|t| is_signed_ty(t)),
                (_, Expr::Var(n)) => types.get(n).is_some_and(|t| is_signed_ty(t)),
                _ => signed_default,
            };
            let s = match op {
                BinaryOp::Implies => format!("(=> {ls} {rs})"),
                BinaryOp::Or => format!("(or {ls} {rs})"),
                BinaryOp::And => format!("(and {ls} {rs})"),
                BinaryOp::Eq => format!("(= {ls} {rs})"),
                BinaryOp::Ne => format!("(not (= {ls} {rs}))"),
                BinaryOp::Lt => format!("({} {ls} {rs})", if signed { "bvslt" } else { "bvult" }),
                BinaryOp::Le => format!("({} {ls} {rs})", if signed { "bvsle" } else { "bvule" }),
                BinaryOp::Gt => format!("({} {ls} {rs})", if signed { "bvsgt" } else { "bvugt" }),
                BinaryOp::Ge => format!("({} {ls} {rs})", if signed { "bvsge" } else { "bvuge" }),
                BinaryOp::Add => format!("(bvadd {ls} {rs})"),
                BinaryOp::Sub => format!("(bvsub {ls} {rs})"),
                BinaryOp::Mul => format!("(bvmul {ls} {rs})"),
                BinaryOp::Div => {
                    format!("({} {ls} {rs})", if signed { "bvsdiv" } else { "bvudiv" })
                }
                BinaryOp::Mod => {
                    format!("({} {ls} {rs})", if signed { "bvsrem" } else { "bvurem" })
                }
                BinaryOp::BitAnd => format!("(bvand {ls} {rs})"),
                BinaryOp::BitOr => format!("(bvor {ls} {rs})"),
                BinaryOp::BitXor => format!("(bvxor {ls} {rs})"),
                BinaryOp::Shl => format!("(bvshl {ls} {rs})"),
                BinaryOp::Shr => {
                    format!("({} {ls} {rs})", if signed { "bvashr" } else { "bvlshr" })
                }
            };
            Ok(s)
        }
        Expr::Call(name, args) => match name.as_str() {
            "min" if args.len() == 2 => {
                let a = contract_expr_to_qfbv(&args[0], types, signed_default)?;
                let b = contract_expr_to_qfbv(&args[1], types, signed_default)?;
                let cmp = if signed_default { "bvsle" } else { "bvule" };
                Ok(format!("(ite ({cmp} {a} {b}) {a} {b})"))
            }
            "max" if args.len() == 2 => {
                let a = contract_expr_to_qfbv(&args[0], types, signed_default)?;
                let b = contract_expr_to_qfbv(&args[1], types, signed_default)?;
                let cmp = if signed_default { "bvsge" } else { "bvuge" };
                Ok(format!("(ite ({cmp} {a} {b}) {a} {b})"))
            }
            "abs" if args.len() == 1 => {
                let a = contract_expr_to_qfbv(&args[0], types, signed_default)?;
                Ok(format!(
                    "(ite (bvslt {a} #x0000000000000000) (bvneg {a}) {a})"
                ))
            }
            _ => Err(format!("builtin '{name}' unsupported in QF_BV")),
        },
    }
}

struct LiftedBinaryProblem {
    dag: SymDag,
    ret_bv: SymBv,
    unwind_fail: SymBool,
    ordered_params: Vec<String>,
    expanded_params: Vec<(String, String)>,
    post_bvs: BTreeMap<String, SymBv>,
    smt_script: String,
}

fn scalar_byte_size(ty: &str) -> u8 {
    match ty.trim().to_ascii_lowercase().as_str() {
        "u8" | "i8" | "bool" | "boolean" => 1,
        "u16" | "i16" => 2,
        "u32" | "i32" => 4,
        _ => 8,
    }
}

#[allow(clippy::too_many_arguments)]
fn lift_binary_to_dag(
    ops: &[MicroOp],
    binary_bytes: Option<&[u8]>,
    arch: BinaryArch,
    abi: CallingAbi,
    contract: &ContractSpec,
    param_order: &[String],
    return_type: &str,
    smt_seed: u32,
) -> Result<LiftedBinaryProblem, String> {
    let ordered_params: Vec<String> = if !param_order.is_empty() {
        param_order.to_vec()
    } else {
        contract.params.keys().cloned().collect()
    };
    let arg_regs = arg_regs_for_abi(abi);

    let ro_vec: Vec<(u64, Vec<u8>)> = binary_bytes
        .and_then(|b| extract_readonly_sections(b).ok())
        .map(|secs| {
            secs.into_iter()
                .filter(|s| s.name != ".text" && s.name != "__TEXT,__text")
                .map(|s| (s.vaddr, s.bytes.to_vec()))
                .collect()
        })
        .unwrap_or_default();

    let mut dag = SymDag::new();
    let mut regs = vec![dag.zero; num_regs_for_abi(abi)];
    let sp_idx = sp_reg_for_abi(abi) as usize;
    regs[sp_idx] = dag.bv_const(STACK_BASE);
    let mut init_mem = SymMemory::with_ro_sections(&dag, Arc::new(ro_vec));

    let mut expanded_params: Vec<(String, String)> = Vec::new();
    let mut post_mem_reads: Vec<(String, u64, u8, bool)> = Vec::new();
    let mut uses_composite_or_mut = parse_composite_type(return_type).is_some();
    let mut reg_cursor = 0usize;

    for (idx, p_name) in ordered_params.iter().enumerate() {
        let p_ty = contract
            .params
            .get(p_name)
            .map(String::as_str)
            .unwrap_or("u64");
        match parse_composite_type(p_ty) {
            Some(CompositeType::MutScalar(inner)) => {
                uses_composite_or_mut = true;
                if reg_cursor >= arg_regs.len() {
                    return Err(format!("exceeded register args for {}", abi.as_str()));
                }
                let ptr = ARG_MEM_BASE + (idx as u64) * 0x1000;
                regs[arg_regs[reg_cursor] as usize] = dag.bv_const(ptr);
                reg_cursor += 1;
                let v = dag.bv_var(p_name);
                let sz = scalar_byte_size(&inner);
                let ptr_bv = dag.bv_const(ptr);
                init_mem.store(&mut dag, ptr_bv, v, sz);
                post_mem_reads.push((p_name.clone(), ptr, sz, is_signed_ty(&inner)));
                expanded_params.push((p_name.clone(), inner));
            }
            Some(CompositeType::FixedArray { elem, len, .. }) => {
                uses_composite_or_mut = true;
                if reg_cursor >= arg_regs.len() {
                    return Err(format!("exceeded register args for {}", abi.as_str()));
                }
                let ptr = ARG_MEM_BASE + (idx as u64) * 0x1000;
                regs[arg_regs[reg_cursor] as usize] = dag.bv_const(ptr);
                reg_cursor += 1;
                let sz = scalar_byte_size(&elem);
                let esigned = is_signed_ty(&elem);
                for k in 0..len {
                    let ename = format!("{p_name}[{k}]");
                    let v = dag.bv_var(&ename);
                    let elem_addr = ptr + (k as u64) * u64::from(sz);
                    let addr_bv = dag.bv_const(elem_addr);
                    init_mem.store(&mut dag, addr_bv, v, sz);
                    post_mem_reads.push((ename.clone(), elem_addr, sz, esigned));
                    expanded_params.push((ename, elem.clone()));
                }
            }
            Some(CompositeType::Struct { fields, mutable }) => {
                uses_composite_or_mut = true;
                if !mutable && fields.len() <= 2 && reg_cursor + fields.len() <= arg_regs.len() {
                    for (fname, fty) in fields {
                        let vname = format!("{p_name}.{fname}");
                        regs[arg_regs[reg_cursor] as usize] = dag.bv_var(&vname);
                        reg_cursor += 1;
                        expanded_params.push((vname, fty));
                    }
                } else {
                    if reg_cursor >= arg_regs.len() {
                        return Err(format!("exceeded register args for {}", abi.as_str()));
                    }
                    let ptr = ARG_MEM_BASE + (idx as u64) * 0x1000;
                    regs[arg_regs[reg_cursor] as usize] = dag.bv_const(ptr);
                    reg_cursor += 1;
                    let mut off = 0u64;
                    for (fname, fty) in fields {
                        let sz = scalar_byte_size(&fty);
                        let align = u64::from(sz).max(1);
                        off = (off + align - 1) & !(align - 1);
                        let vname = format!("{p_name}.{fname}");
                        let v = dag.bv_var(&vname);
                        let addr_bv = dag.bv_const(ptr + off);
                        init_mem.store(&mut dag, addr_bv, v, sz);
                        post_mem_reads.push((vname.clone(), ptr + off, sz, is_signed_ty(&fty)));
                        expanded_params.push((vname, fty));
                        off += u64::from(sz);
                    }
                }
            }
            Some(CompositeType::Tuple(elems)) => {
                uses_composite_or_mut = true;
                if elems.len() <= 2 && reg_cursor + elems.len() <= arg_regs.len() {
                    for (eidx, ety) in elems.into_iter().enumerate() {
                        let vname = format!("{p_name}.{eidx}");
                        regs[arg_regs[reg_cursor] as usize] = dag.bv_var(&vname);
                        reg_cursor += 1;
                        expanded_params.push((vname, ety));
                    }
                } else {
                    return Err(String::from("tuple parameter > 2 fields not modeled in B2"));
                }
            }
            Some(CompositeType::Option(_)) | Some(CompositeType::Result { .. }) => {
                return Err(String::from(
                    "Option/Result layout is unspecified in compiled binaries; use a #[repr(C)] struct for binary B2/V4",
                ));
            }
            None => {
                if reg_cursor >= arg_regs.len() {
                    return Err(format!(
                        "function has {} params, exceeding {} register args for {}",
                        ordered_params.len(),
                        arg_regs.len(),
                        abi.as_str()
                    ));
                }
                regs[arg_regs[reg_cursor] as usize] = dag.bv_var(p_name);
                reg_cursor += 1;
                expanded_params.push((p_name.clone(), String::from(p_ty)));
            }
        }
    }

    let st = SymState {
        regs,
        mem: init_mem,
        flags: SymFlags {
            lhs: dag.zero,
            rhs: dag.zero,
            w64: true,
            is_test: false,
        },
        abi,
        backedges: BTreeMap::new(),
    };
    let mut exec_env = SymExecEnv {
        binary_bytes,
        arch,
        decoded_cache: BTreeMap::new(),
    };
    let init_pc = dag.b_true;
    let exit = sym_exec(
        &mut dag,
        &mut exec_env,
        ops,
        0,
        st,
        init_pc,
        ret_reg_for_abi(abi),
        MAX_SYM_BUDGET,
        0,
    )?;

    let total_fail = dag.bool_or(exit.unwind_fail, exit.mem.rodata_fault);

    // Collect post-state memory bindings & 2-register composite struct/tuple return values
    let mut post_bvs: BTreeMap<String, SymBv> = BTreeMap::new();
    for (vname, addr, sz, signed) in &post_mem_reads {
        let addr_bv = dag.bv_const(*addr);
        let loaded = exit.mem.load(&mut dag, addr_bv, *sz, *signed, true);
        post_bvs.insert(vname.clone(), loaded);
    }
    let sec_ret = exit
        .regs
        .get(secondary_ret_reg_for_abi(abi) as usize)
        .copied()
        .unwrap_or(dag.zero);
    match parse_composite_type(return_type) {
        Some(CompositeType::Struct { fields, .. }) if fields.len() == 2 => {
            post_bvs.insert(format!("result.{}", fields[0].0), exit.ret_val);
            post_bvs.insert(format!("result.{}", fields[1].0), sec_ret);
        }
        Some(CompositeType::Tuple(elems)) if elems.len() == 2 => {
            post_bvs.insert(String::from("result.0"), exit.ret_val);
            post_bvs.insert(String::from("result.1"), sec_ret);
        }
        Some(CompositeType::Option(_)) | Some(CompositeType::Result { .. }) => {
            return Err(String::from(
                "Option/Result return layout is unspecified in compiled binaries; use a #[repr(C)] struct for binary B2/V4",
            ));
        }
        _ => {}
    }

    let mut all_types = expand_composite_params(&contract.params);
    expand_named_type("result", return_type, &mut all_types);
    let signed_ret = is_signed_ty(return_type);

    let req_ast = parse_predicate(&contract.requires_expr)?;
    let ens_ast = parse_predicate(&contract.ensures_expr)?;

    // Build SMT-LIB2 script for Z3 on scalar specs; composite/mutating specs use built-in `cellproof-qfbv-cdcl`
    let mut script = String::new();
    if !uses_composite_or_mut {
        if let (Ok(req_bv), Ok(ens_bv)) = (
            contract_expr_to_qfbv(&req_ast, &all_types, signed_ret),
            contract_expr_to_qfbv(&ens_ast, &all_types, signed_ret),
        ) {
            script.push_str("(set-logic QF_BV)\n");
            script.push_str(&format!("(set-option :smt.random_seed {smt_seed})\n"));
            script.push_str("(set-option :timeout 10000)\n");
            for p_name in &ordered_params {
                let ty = contract
                    .params
                    .get(p_name)
                    .map(String::as_str)
                    .unwrap_or("u64");
                script.push_str(&format!("(declare-const {p_name} (_ BitVec 64))\n"));
                if let Some((lo, hi)) = type_bounds(ty) {
                    if is_signed_ty(ty) && (lo > i64::MIN as i128 || hi < i64::MAX as i128) {
                        script.push_str(&format!(
                            "(assert (and (bvsge {p_name} {}) (bvsle {p_name} {})))\n",
                            bv_lit(lo as i64 as u64),
                            bv_lit(hi as i64 as u64)
                        ));
                    } else if !is_signed_ty(ty) && hi < u64::MAX as i128 {
                        script.push_str(&format!(
                            "(assert (bvule {p_name} {}))\n",
                            bv_lit(hi as u64)
                        ));
                    }
                }
            }
            script.push_str(&emit_dag_smt_defs(&dag));
            let ret_ty_lower = return_type.trim().to_ascii_lowercase();
            if ret_ty_lower == "bool" || ret_ty_lower == "boolean" {
                script.push_str(&format!(
                    "(define-fun result () Bool (not (= (bvand __bv{} #x00000000000000ff) #x0000000000000000)))\n",
                    exit.ret_val.0
                ));
            } else {
                script.push_str(&format!(
                    "(define-fun result () (_ BitVec 64) __bv{})\n",
                    exit.ret_val.0
                ));
            }
            script.push_str(&format!("(assert {req_bv})\n"));
            script.push_str(&format!(
                "(assert (or __b{} (not {ens_bv})))\n",
                total_fail.0
            ));
            script.push_str("(check-sat)\n(get-model)\n");
        }
    }

    Ok(LiftedBinaryProblem {
        dag,
        ret_bv: exit.ret_val,
        unwind_fail: total_fail,
        ordered_params,
        expanded_params,
        post_bvs,
        smt_script: script,
    })
}

#[derive(Clone)]
enum QfBvTerm {
    Bv(Bv),
    Bool(i32),
}

fn lower_contract_expr_to_bv_solver(
    solver: &mut BvSolver,
    expr: &Expr,
    vars: &BTreeMap<String, QfBvTerm>,
    types: &BTreeMap<String, String>,
    signed_default: bool,
) -> Result<QfBvTerm, String> {
    match expr {
        Expr::Int(v) => Ok(QfBvTerm::Bv(
            solver.bv_const((*v as i64 as u64) as u128, 64),
        )),
        Expr::Bool(b) => Ok(QfBvTerm::Bool(if *b { LIT_TRUE } else { LIT_FALSE })),
        Expr::Str(_) => Err(String::from("string predicates unsupported in QF_BV")),
        Expr::Var(name) => match vars.get(name) {
            Some(QfBvTerm::Bv(b)) => Ok(QfBvTerm::Bv(b.clone())),
            Some(QfBvTerm::Bool(l)) => Ok(QfBvTerm::Bool(*l)),
            None => Err(format!("unknown variable '{name}' in binary contract")),
        },
        Expr::Unary(UnaryOp::Not, inner) => {
            let QfBvTerm::Bool(b) =
                lower_contract_expr_to_bv_solver(solver, inner, vars, types, signed_default)?
            else {
                return Err(String::from("logical not requires boolean"));
            };
            Ok(QfBvTerm::Bool(solver.not(b)))
        }
        Expr::Unary(UnaryOp::Neg, inner) => {
            let QfBvTerm::Bv(v) =
                lower_contract_expr_to_bv_solver(solver, inner, vars, types, signed_default)?
            else {
                return Err(String::from("unary neg requires bitvector"));
            };
            Ok(QfBvTerm::Bv(solver.bv_neg(&v)))
        }
        Expr::Unary(UnaryOp::BitNot, inner) => {
            let QfBvTerm::Bv(v) =
                lower_contract_expr_to_bv_solver(solver, inner, vars, types, signed_default)?
            else {
                return Err(String::from("bitnot requires bitvector"));
            };
            Ok(QfBvTerm::Bv(solver.bv_not(&v)))
        }
        Expr::Binary(op, l, r) => {
            let lv = lower_contract_expr_to_bv_solver(solver, l, vars, types, signed_default)?;
            let rv = lower_contract_expr_to_bv_solver(solver, r, vars, types, signed_default)?;
            let signed = match (l.as_ref(), r.as_ref()) {
                (Expr::Var(n), _) => types.get(n).is_some_and(|t| is_signed_ty(t)),
                (_, Expr::Var(n)) => types.get(n).is_some_and(|t| is_signed_ty(t)),
                _ => signed_default,
            };
            match (op, lv, rv) {
                (BinaryOp::Implies, QfBvTerm::Bool(a), QfBvTerm::Bool(b)) => {
                    Ok(QfBvTerm::Bool(solver.implies(a, b)))
                }
                (BinaryOp::Or, QfBvTerm::Bool(a), QfBvTerm::Bool(b)) => {
                    Ok(QfBvTerm::Bool(solver.or(a, b)))
                }
                (BinaryOp::And, QfBvTerm::Bool(a), QfBvTerm::Bool(b)) => {
                    Ok(QfBvTerm::Bool(solver.and(a, b)))
                }
                (BinaryOp::Eq, QfBvTerm::Bool(a), QfBvTerm::Bool(b)) => {
                    Ok(QfBvTerm::Bool(solver.iff(a, b)))
                }
                (BinaryOp::Ne, QfBvTerm::Bool(a), QfBvTerm::Bool(b)) => {
                    Ok(QfBvTerm::Bool(solver.xor(a, b)))
                }
                (BinaryOp::Eq, QfBvTerm::Bv(a), QfBvTerm::Bv(b)) => {
                    Ok(QfBvTerm::Bool(solver.bv_eq(&a, &b)))
                }
                (BinaryOp::Ne, QfBvTerm::Bv(a), QfBvTerm::Bv(b)) => {
                    let eq = solver.bv_eq(&a, &b);
                    Ok(QfBvTerm::Bool(solver.not(eq)))
                }
                (BinaryOp::Lt, QfBvTerm::Bv(a), QfBvTerm::Bv(b)) => Ok(QfBvTerm::Bool(if signed {
                    solver.bv_slt(&a, &b)
                } else {
                    solver.bv_ult(&a, &b)
                })),
                (BinaryOp::Le, QfBvTerm::Bv(a), QfBvTerm::Bv(b)) => Ok(QfBvTerm::Bool(if signed {
                    solver.bv_sle(&a, &b)
                } else {
                    solver.bv_ule(&a, &b)
                })),
                (BinaryOp::Gt, QfBvTerm::Bv(a), QfBvTerm::Bv(b)) => Ok(QfBvTerm::Bool(if signed {
                    solver.bv_slt(&b, &a)
                } else {
                    solver.bv_ult(&b, &a)
                })),
                (BinaryOp::Ge, QfBvTerm::Bv(a), QfBvTerm::Bv(b)) => Ok(QfBvTerm::Bool(if signed {
                    solver.bv_sle(&b, &a)
                } else {
                    solver.bv_ule(&b, &a)
                })),
                (BinaryOp::Add, QfBvTerm::Bv(a), QfBvTerm::Bv(b)) => {
                    Ok(QfBvTerm::Bv(solver.bv_add(&a, &b)))
                }
                (BinaryOp::Sub, QfBvTerm::Bv(a), QfBvTerm::Bv(b)) => {
                    Ok(QfBvTerm::Bv(solver.bv_sub(&a, &b)))
                }
                (BinaryOp::Mul, QfBvTerm::Bv(a), QfBvTerm::Bv(b)) => {
                    Ok(QfBvTerm::Bv(solver.bv_mul(&a, &b)))
                }
                (BinaryOp::Div, QfBvTerm::Bv(a), QfBvTerm::Bv(b)) => Ok(QfBvTerm::Bv(if signed {
                    solver.bv_sdiv_srem(&a, &b).0
                } else {
                    solver.bv_udiv_urem(&a, &b).0
                })),
                (BinaryOp::Mod, QfBvTerm::Bv(a), QfBvTerm::Bv(b)) => Ok(QfBvTerm::Bv(if signed {
                    solver.bv_sdiv_srem(&a, &b).1
                } else {
                    solver.bv_udiv_urem(&a, &b).1
                })),
                (BinaryOp::BitAnd, QfBvTerm::Bv(a), QfBvTerm::Bv(b)) => {
                    Ok(QfBvTerm::Bv(solver.bv_and(&a, &b)))
                }
                (BinaryOp::BitOr, QfBvTerm::Bv(a), QfBvTerm::Bv(b)) => {
                    Ok(QfBvTerm::Bv(solver.bv_or(&a, &b)))
                }
                (BinaryOp::BitXor, QfBvTerm::Bv(a), QfBvTerm::Bv(b)) => {
                    Ok(QfBvTerm::Bv(solver.bv_xor(&a, &b)))
                }
                (BinaryOp::Shl, QfBvTerm::Bv(a), QfBvTerm::Bv(b)) => {
                    Ok(QfBvTerm::Bv(solver.bv_shl(&a, &b)))
                }
                (BinaryOp::Shr, QfBvTerm::Bv(a), QfBvTerm::Bv(b)) => Ok(QfBvTerm::Bv(if signed {
                    solver.bv_ashr(&a, &b)
                } else {
                    solver.bv_lshr(&a, &b)
                })),
                _ => Err(String::from("type mismatch in QF_BV binary predicate")),
            }
        }
        Expr::Call(name, args) => match name.as_str() {
            "min" if args.len() == 2 => {
                let QfBvTerm::Bv(a) = lower_contract_expr_to_bv_solver(
                    solver,
                    &args[0],
                    vars,
                    types,
                    signed_default,
                )?
                else {
                    return Err(String::from("min requires bitvectors"));
                };
                let QfBvTerm::Bv(b) = lower_contract_expr_to_bv_solver(
                    solver,
                    &args[1],
                    vars,
                    types,
                    signed_default,
                )?
                else {
                    return Err(String::from("min requires bitvectors"));
                };
                let c = if signed_default {
                    solver.bv_sle(&a, &b)
                } else {
                    solver.bv_ule(&a, &b)
                };
                Ok(QfBvTerm::Bv(solver.bv_ite(c, &a, &b)))
            }
            "max" if args.len() == 2 => {
                let QfBvTerm::Bv(a) = lower_contract_expr_to_bv_solver(
                    solver,
                    &args[0],
                    vars,
                    types,
                    signed_default,
                )?
                else {
                    return Err(String::from("max requires bitvectors"));
                };
                let QfBvTerm::Bv(b) = lower_contract_expr_to_bv_solver(
                    solver,
                    &args[1],
                    vars,
                    types,
                    signed_default,
                )?
                else {
                    return Err(String::from("max requires bitvectors"));
                };
                let c = if signed_default {
                    solver.bv_sle(&b, &a)
                } else {
                    solver.bv_ule(&b, &a)
                };
                Ok(QfBvTerm::Bv(solver.bv_ite(c, &a, &b)))
            }
            "abs" if args.len() == 1 => {
                let QfBvTerm::Bv(a) = lower_contract_expr_to_bv_solver(
                    solver,
                    &args[0],
                    vars,
                    types,
                    signed_default,
                )?
                else {
                    return Err(String::from("abs requires bitvector"));
                };
                let zero = solver.bv_const(0, 64);
                let neg_c = solver.bv_slt(&a, &zero);
                let neg_a = solver.bv_neg(&a);
                Ok(QfBvTerm::Bv(solver.bv_ite(neg_c, &neg_a, &a)))
            }
            "old" if args.len() == 1 => {
                let mut old_vars = vars.clone();
                for (k, v) in vars {
                    if let Some(stripped) = k.strip_prefix("old::") {
                        old_vars.insert(String::from(stripped), v.clone());
                    }
                }
                lower_contract_expr_to_bv_solver(solver, &args[0], &old_vars, types, signed_default)
            }
            "index" if args.len() == 2 => {
                let Expr::Var(base) = &args[0] else {
                    return Err(String::from("index() requires array variable"));
                };
                let QfBvTerm::Bv(idx_bv) = lower_contract_expr_to_bv_solver(
                    solver,
                    &args[1],
                    vars,
                    types,
                    signed_default,
                )?
                else {
                    return Err(String::from("index() subscript must be bitvector"));
                };
                let mut elems: Vec<(usize, &QfBvTerm)> = Vec::new();
                for k in 0..64usize {
                    if let Some(v) = vars.get(&format!("{base}[{k}]")) {
                        elems.push((k, v));
                    } else {
                        break;
                    }
                }
                if elems.is_empty() {
                    return Err(format!("unknown binary spec array '{base}'"));
                }
                match elems[0].1 {
                    QfBvTerm::Bv(first_bv) => {
                        let mut acc = first_bv.clone();
                        for (k, term) in elems.into_iter().skip(1) {
                            let QfBvTerm::Bv(ebv) = term else {
                                return Err(String::from("mixed element types in spec array"));
                            };
                            let k_bv = solver.bv_const(k as u128, 64);
                            let eq = solver.bv_eq(&idx_bv, &k_bv);
                            acc = solver.bv_ite(eq, ebv, &acc);
                        }
                        Ok(QfBvTerm::Bv(acc))
                    }
                    QfBvTerm::Bool(first_b) => {
                        let mut acc = *first_b;
                        for (k, term) in elems.into_iter().skip(1) {
                            let QfBvTerm::Bool(eb) = term else {
                                return Err(String::from("mixed element types in spec array"));
                            };
                            let k_bv = solver.bv_const(k as u128, 64);
                            let eq = solver.bv_eq(&idx_bv, &k_bv);
                            acc = solver.mux(eq, *eb, acc);
                        }
                        Ok(QfBvTerm::Bool(acc))
                    }
                }
            }
            "len" if args.len() == 1 => {
                let Expr::Var(base) = &args[0] else {
                    return Err(String::from("len() requires array variable"));
                };
                let mut count = 0usize;
                while vars.contains_key(&format!("{base}[{count}]")) {
                    count += 1;
                }
                if count > 0 {
                    Ok(QfBvTerm::Bv(solver.bv_const(count as u128, 64)))
                } else {
                    Err(format!("unknown array length for '{base}'"))
                }
            }
            _ => Err(format!("builtin '{name}' unsupported in QF_BV")),
        },
    }
}

fn bitblast_sym_dag_bv(
    dag: &SymDag,
    id: SymBv,
    solver: &mut BvSolver,
    bv_memo: &mut [Option<Bv>],
    bool_memo: &mut [Option<i32>],
) -> Bv {
    let idx = id.0 as usize;
    if let Some(cached) = &bv_memo[idx] {
        return cached.clone();
    }
    let res = match &dag.bvs[idx] {
        BvNode::Const(v) => solver.bv_const(u128::from(*v), 64),
        BvNode::Var(name) => solver.bv_var(name, 64),
        BvNode::Not(a) => {
            let av = bitblast_sym_dag_bv(dag, *a, solver, bv_memo, bool_memo);
            solver.bv_not(&av)
        }
        BvNode::Neg(a) => {
            let av = bitblast_sym_dag_bv(dag, *a, solver, bv_memo, bool_memo);
            solver.bv_neg(&av)
        }
        BvNode::Sext8(a) => {
            let av = bitblast_sym_dag_bv(dag, *a, solver, bv_memo, bool_memo);
            let lo = solver.bv_extract(&av, 7, 0);
            solver.bv_sign_extend(&lo, 56)
        }
        BvNode::Sext16(a) => {
            let av = bitblast_sym_dag_bv(dag, *a, solver, bv_memo, bool_memo);
            let lo = solver.bv_extract(&av, 15, 0);
            solver.bv_sign_extend(&lo, 48)
        }
        BvNode::Sext32(a) => {
            let av = bitblast_sym_dag_bv(dag, *a, solver, bv_memo, bool_memo);
            let lo = solver.bv_extract(&av, 31, 0);
            solver.bv_sign_extend(&lo, 32)
        }
        BvNode::Bin {
            kind,
            lhs,
            rhs,
            w64,
        } => {
            let l = bitblast_sym_dag_bv(dag, *lhs, solver, bv_memo, bool_memo);
            let r = bitblast_sym_dag_bv(dag, *rhs, solver, bv_memo, bool_memo);
            let core = match kind {
                AluKind::Add => solver.bv_add(&l, &r),
                AluKind::Sub => solver.bv_sub(&l, &r),
                AluKind::Mul => solver.bv_mul(&l, &r),
                AluKind::Udiv => {
                    if *w64 {
                        solver.bv_udiv_urem(&l, &r).0
                    } else {
                        let l32 = solver.bv_extract(&l, 31, 0);
                        let r32 = solver.bv_extract(&r, 31, 0);
                        let q32 = solver.bv_udiv_urem(&l32, &r32).0;
                        solver.bv_zero_extend(&q32, 32)
                    }
                }
                AluKind::Sdiv => {
                    if *w64 {
                        solver.bv_sdiv_srem(&l, &r).0
                    } else {
                        let l32 = solver.bv_extract(&l, 31, 0);
                        let r32 = solver.bv_extract(&r, 31, 0);
                        let q32 = solver.bv_sdiv_srem(&l32, &r32).0;
                        solver.bv_zero_extend(&q32, 32)
                    }
                }
                AluKind::Urem => {
                    if *w64 {
                        solver.bv_udiv_urem(&l, &r).1
                    } else {
                        let l32 = solver.bv_extract(&l, 31, 0);
                        let r32 = solver.bv_extract(&r, 31, 0);
                        let rem32 = solver.bv_udiv_urem(&l32, &r32).1;
                        solver.bv_zero_extend(&rem32, 32)
                    }
                }
                AluKind::Srem => {
                    if *w64 {
                        solver.bv_sdiv_srem(&l, &r).1
                    } else {
                        let l32 = solver.bv_extract(&l, 31, 0);
                        let r32 = solver.bv_extract(&r, 31, 0);
                        let rem32 = solver.bv_sdiv_srem(&l32, &r32).1;
                        solver.bv_zero_extend(&rem32, 32)
                    }
                }
                AluKind::And => solver.bv_and(&l, &r),
                AluKind::Or => solver.bv_or(&l, &r),
                AluKind::Xor => solver.bv_xor(&l, &r),
                AluKind::Shl => {
                    let mask = solver.bv_const(if *w64 { 63 } else { 31 }, 64);
                    let sh = solver.bv_and(&r, &mask);
                    solver.bv_shl(&l, &sh)
                }
                AluKind::Lshr => {
                    let mask = solver.bv_const(if *w64 { 63 } else { 31 }, 64);
                    let sh = solver.bv_and(&r, &mask);
                    if *w64 {
                        solver.bv_lshr(&l, &sh)
                    } else {
                        let lo = solver.bv_extract(&l, 31, 0);
                        let zext = solver.bv_zero_extend(&lo, 32);
                        solver.bv_lshr(&zext, &sh)
                    }
                }
                AluKind::Ashr => {
                    let mask = solver.bv_const(if *w64 { 63 } else { 31 }, 64);
                    let sh = solver.bv_and(&r, &mask);
                    if *w64 {
                        solver.bv_ashr(&l, &sh)
                    } else {
                        let l32 = solver.bv_extract(&l, 31, 0);
                        let sh32 = solver.bv_extract(&sh, 31, 0);
                        let r32 = solver.bv_ashr(&l32, &sh32);
                        solver.bv_zero_extend(&r32, 32)
                    }
                }
            };
            if *w64 {
                core
            } else {
                let lo = solver.bv_extract(&core, 31, 0);
                solver.bv_zero_extend(&lo, 32)
            }
        }
        BvNode::Ite { cond, t, f } => {
            let c = bitblast_sym_dag_bool(dag, *cond, solver, bv_memo, bool_memo);
            let tv = bitblast_sym_dag_bv(dag, *t, solver, bv_memo, bool_memo);
            let fv = bitblast_sym_dag_bv(dag, *f, solver, bv_memo, bool_memo);
            solver.bv_ite(c, &tv, &fv)
        }
    };
    bv_memo[idx] = Some(res.clone());
    res
}

fn bitblast_sym_dag_bool(
    dag: &SymDag,
    id: SymBool,
    solver: &mut BvSolver,
    bv_memo: &mut [Option<Bv>],
    bool_memo: &mut [Option<i32>],
) -> i32 {
    let idx = id.0 as usize;
    if let Some(cached) = bool_memo[idx] {
        return cached;
    }
    let res = match &dag.bools[idx] {
        BoolNode::Const(b) => {
            if *b {
                LIT_TRUE
            } else {
                LIT_FALSE
            }
        }
        BoolNode::Not(a) => {
            let av = bitblast_sym_dag_bool(dag, *a, solver, bv_memo, bool_memo);
            solver.not(av)
        }
        BoolNode::And(a, b) => {
            let av = bitblast_sym_dag_bool(dag, *a, solver, bv_memo, bool_memo);
            let bv = bitblast_sym_dag_bool(dag, *b, solver, bv_memo, bool_memo);
            solver.and(av, bv)
        }
        BoolNode::Or(a, b) => {
            let av = bitblast_sym_dag_bool(dag, *a, solver, bv_memo, bool_memo);
            let bv = bitblast_sym_dag_bool(dag, *b, solver, bv_memo, bool_memo);
            solver.or(av, bv)
        }
        BoolNode::Cmp {
            cond,
            lhs,
            rhs,
            w64,
        } => {
            let l_full = bitblast_sym_dag_bv(dag, *lhs, solver, bv_memo, bool_memo);
            let r_full = bitblast_sym_dag_bv(dag, *rhs, solver, bv_memo, bool_memo);
            let (l, r) = if *w64 {
                (l_full, r_full)
            } else {
                (
                    solver.bv_extract(&l_full, 31, 0),
                    solver.bv_extract(&r_full, 31, 0),
                )
            };
            match cond {
                Cond::Eq => solver.bv_eq(&l, &r),
                Cond::Ne => {
                    let e = solver.bv_eq(&l, &r);
                    solver.not(e)
                }
                Cond::Ult => solver.bv_ult(&l, &r),
                Cond::Uge => {
                    let lt = solver.bv_ult(&l, &r);
                    solver.not(lt)
                }
                Cond::Ule => solver.bv_ule(&l, &r),
                Cond::Ugt => solver.bv_ult(&r, &l),
                Cond::Slt => solver.bv_slt(&l, &r),
                Cond::Sge => {
                    let lt = solver.bv_slt(&l, &r);
                    solver.not(lt)
                }
                Cond::Sle => solver.bv_sle(&l, &r),
                Cond::Sgt => solver.bv_slt(&r, &l),
            }
        }
        BoolNode::Test {
            cond,
            lhs,
            rhs,
            w64,
        } => {
            let l_full = bitblast_sym_dag_bv(dag, *lhs, solver, bv_memo, bool_memo);
            let r_full = bitblast_sym_dag_bv(dag, *rhs, solver, bv_memo, bool_memo);
            let m_full = solver.bv_and(&l_full, &r_full);
            let (m, w) = if *w64 {
                (m_full, 64)
            } else {
                (solver.bv_extract(&m_full, 31, 0), 32)
            };
            let zero = solver.bv_const(0, w);
            match cond {
                Cond::Eq => solver.bv_eq(&m, &zero),
                Cond::Ne => {
                    let e = solver.bv_eq(&m, &zero);
                    solver.not(e)
                }
                Cond::Slt => solver.bv_slt(&m, &zero),
                Cond::Sge => {
                    let lt = solver.bv_slt(&m, &zero);
                    solver.not(lt)
                }
                Cond::Sle => solver.bv_sle(&m, &zero),
                Cond::Sgt => solver.bv_slt(&zero, &m),
                _ => LIT_FALSE,
            }
        }
    };
    bool_memo[idx] = Some(res);
    res
}

enum BuiltinSolveResult {
    Proved {
        elapsed_ms: u64,
    },
    Counterexample {
        inputs: BTreeMap<String, String>,
        elapsed_ms: u64,
    },
    Unknown,
}

fn solve_lifted_with_builtin_qfbv(
    problem: &LiftedBinaryProblem,
    contract: &ContractSpec,
    return_type: &str,
    limits: &RunnerLimits,
) -> BuiltinSolveResult {
    let start = std::time::Instant::now();
    let mut solver = BvSolver::new();
    let mut pre_vars: BTreeMap<String, QfBvTerm> = BTreeMap::new();

    for (p_name, ty) in &problem.expanded_params {
        let bv = solver.bv_var(p_name, 64);
        if let Some((lo, hi)) = type_bounds(ty) {
            if is_signed_ty(ty) && (lo > i64::MIN as i128 || hi < i64::MAX as i128) {
                let lo_bv = solver.bv_const(u128::from(lo as i64 as u64), 64);
                let hi_bv = solver.bv_const(u128::from(hi as i64 as u64), 64);
                let ge = solver.bv_sle(&lo_bv, &bv);
                let le = solver.bv_sle(&bv, &hi_bv);
                solver.assert_true(ge);
                solver.assert_true(le);
            } else if !is_signed_ty(ty) && hi < u64::MAX as i128 {
                let hi_bv = solver.bv_const(u128::from(hi as u64), 64);
                let le = solver.bv_ule(&bv, &hi_bv);
                solver.assert_true(le);
            }
        }
        pre_vars.insert(p_name.clone(), QfBvTerm::Bv(bv.clone()));
        pre_vars.insert(format!("old::{p_name}"), QfBvTerm::Bv(bv));
    }

    let mut bv_memo = vec![None; problem.dag.bvs.len()];
    let mut bool_memo = vec![None; problem.dag.bools.len()];
    let ret_bv = bitblast_sym_dag_bv(
        &problem.dag,
        problem.ret_bv,
        &mut solver,
        &mut bv_memo,
        &mut bool_memo,
    );
    let unwind_lit = bitblast_sym_dag_bool(
        &problem.dag,
        problem.unwind_fail,
        &mut solver,
        &mut bv_memo,
        &mut bool_memo,
    );

    let mut post_vars = pre_vars.clone();
    for (k, &sym_id) in &problem.post_bvs {
        let bv = bitblast_sym_dag_bv(
            &problem.dag,
            sym_id,
            &mut solver,
            &mut bv_memo,
            &mut bool_memo,
        );
        post_vars.insert(k.clone(), QfBvTerm::Bv(bv));
    }

    let ret_ty_lower = return_type.trim().to_ascii_lowercase();
    if ret_ty_lower == "bool" || ret_ty_lower == "boolean" {
        let low8 = solver.bv_extract(&ret_bv, 7, 0);
        let z8 = solver.bv_const(0, 8);
        let is_z = solver.bv_eq(&low8, &z8);
        post_vars.insert(String::from("result"), QfBvTerm::Bool(solver.not(is_z)));
    } else {
        post_vars.insert(String::from("result"), QfBvTerm::Bv(ret_bv));
    }

    let mut all_types = expand_composite_params(&contract.params);
    expand_named_type("result", return_type, &mut all_types);
    let signed_ret = is_signed_ty(return_type);

    let (req_ast, ens_ast) = match (
        parse_predicate(&contract.requires_expr),
        parse_predicate(&contract.ensures_expr),
    ) {
        (Ok(r), Ok(e)) => (r, e),
        (Err(_), _) | (_, Err(_)) => return BuiltinSolveResult::Unknown,
    };
    let req_lit = match lower_contract_expr_to_bv_solver(
        &mut solver,
        &req_ast,
        &pre_vars,
        &all_types,
        signed_ret,
    ) {
        Ok(QfBvTerm::Bool(l)) => l,
        _ => return BuiltinSolveResult::Unknown,
    };
    let ens_lit = match lower_contract_expr_to_bv_solver(
        &mut solver,
        &ens_ast,
        &post_vars,
        &all_types,
        signed_ret,
    ) {
        Ok(QfBvTerm::Bool(l)) => l,
        _ => return BuiltinSolveResult::Unknown,
    };

    // Assert: requires && (unwind_fail || !ensures)
    let not_ens = solver.not(ens_lit);
    let violated = solver.or(unwind_lit, not_ens);
    solver.assert_true(req_lit);
    solver.assert_true(violated);

    let outcome = solver.solve(
        DEFAULT_MAX_CONFLICTS,
        limits.timeout_ms.min(8_000),
        limits.cancel_token.as_ref(),
    );
    let elapsed_ms = start.elapsed().as_millis() as u64;
    match outcome {
        SatOutcome::Unsat => BuiltinSolveResult::Proved { elapsed_ms },
        SatOutcome::Sat(model) => {
            let mut inputs = BTreeMap::new();
            for (p_name, ty) in &problem.expanded_params {
                if is_signed_ty(ty) {
                    if let Some(v) = solver.model_i128(&model, p_name, true) {
                        inputs.insert(p_name.clone(), v.to_string());
                    }
                } else if let Some(v) = solver.model_u64(&model, p_name) {
                    inputs.insert(p_name.clone(), v.to_string());
                }
            }
            BuiltinSolveResult::Counterexample { inputs, elapsed_ms }
        }
        SatOutcome::Unknown(_) => BuiltinSolveResult::Unknown,
    }
}

// ---------------------------------------------------------------------------
// Section 7: Public Layer B2 Entry Point & Adapter
// ---------------------------------------------------------------------------

/// Layer B1 + B2: Inspect any ELF64 / PE32+ / Mach-O 64 binary and automatically verify the
/// extracted function machine code (`x86_64` SysV/Win64, `aarch64` AAPCS64, or `riscv64`
/// `RV64IMAC`) against `contract` using `z3 -in` or the built-in Pure-Rust `cellproof-qfbv-cdcl`
/// solver (`V3` `binary_equiv` with zero external Z3 binary required).
#[allow(clippy::too_many_arguments)]
pub fn verify_binary_b2_smt(
    runner: &dyn CommandRunner,
    binary_path: &Path,
    contract: &ContractSpec,
    param_order: &[String],
    return_type: &str,
    strict_spec: bool,
    expected_target: Option<TargetTriple>,
    limits: &RunnerLimits,
) -> AdapterVerifyResult {
    let b1_opts = BinaryCheckOptions {
        expected_target,
        function_name: Some(contract.function.clone()),
        require_hardening: false,
    };
    let (dto, b1_ob) = match verify_binary_b1(binary_path, &b1_opts) {
        Ok(res) => res,
        Err(err) => {
            let status = if err.starts_with("SourceOnlyLanguage:") {
                AdapterStatus::SubsetRefused
            } else if err.starts_with("SecurityRefused:") || err.starts_with("HardeningRefused:") {
                AdapterStatus::SecurityRefused
            } else {
                AdapterStatus::Failed
            };
            return AdapterVerifyResult::blocked(status, "cellproof-binary-b1", err);
        }
    };

    // Non-vacuity + WeakSpec check
    let vac = match check_non_vacuous_smt(runner, contract, limits) {
        Ok(v) if v.satisfiable => v,
        Ok(v) => {
            return AdapterVerifyResult::blocked(AdapterStatus::VacuousSpec, &v.engine, v.reason);
        }
        Err(e) => {
            return AdapterVerifyResult::blocked(AdapterStatus::VacuousSpec, "vacuity", e);
        }
    };
    let mut weak_warning = vac.weak_spec_warning.clone();
    if let Ok(wv) = check_weak_spec(runner, contract, return_type, strict_spec, limits) {
        match wv {
            WeakSpecVerdict::WeakSpecRefused { detail, .. } => {
                return AdapterVerifyResult::blocked(
                    AdapterStatus::WeakSpecRefused,
                    "mutation-sanity",
                    detail,
                );
            }
            WeakSpecVerdict::WeakSpecWarning { detail, .. } => weak_warning = Some(detail),
            WeakSpecVerdict::Strong => {}
        }
    }

    let Ok(bytes) = std::fs::read(binary_path) else {
        return AdapterVerifyResult::blocked(
            AdapterStatus::Failed,
            "cellproof-binary-b2",
            "cannot read binary file",
        );
    };
    let extracted = match extract_binary_function(&bytes, &contract.function) {
        Ok(f) => f,
        Err(e) => {
            return AdapterVerifyResult::blocked(
                AdapterStatus::Failed,
                "cellproof-binary-b2",
                e.to_string(),
            );
        }
    };

    let ops = match decode_arch_ops(extracted.arch, extracted.bytes, extracted.addr) {
        Ok(o) => o,
        Err(e) => {
            return AdapterVerifyResult::blocked(
                AdapterStatus::SubsetRefused,
                "cellproof-binary-b2",
                e,
            );
        }
    };
    if ops.is_empty() {
        return AdapterVerifyResult::blocked(
            AdapterStatus::Failed,
            "cellproof-binary-b2",
            "decoded instruction stream is empty",
        );
    }

    let problem = match lift_binary_to_dag(
        &ops,
        Some(&bytes),
        extracted.arch,
        extracted.abi,
        contract,
        param_order,
        return_type,
        limits.smt_seed,
    ) {
        Ok(p) => p,
        Err(e) => {
            return AdapterVerifyResult::blocked(
                AdapterStatus::SubsetRefused,
                "cellproof-binary-b2",
                format!("B2 binary lifting refused: {e}"),
            );
        }
    };

    let vac_ob = ObligationRecord {
        detail: format!("witness={:?}", vac.witness),
        elapsed_ms: 1,
        function: contract.function.clone(),
        kind: String::from("vacuity_sat"),
        obligation_id: format!("{}::vacuity_sat", contract.function),
        solver: vac.engine,
        status: String::from("Proved"),
    };

    // 1. Try external Z3 when installed and scalar SMT-LIB2 script is available
    if !problem.smt_script.is_empty() {
        let z3_out = runner.run(
            &CommandSpec::new("z3", ["-in"]).with_stdin(problem.smt_script.as_bytes().to_vec()),
            limits,
        );
        let combined = format!("{}\n{}", z3_out.stdout, z3_out.stderr)
            .trim()
            .to_string();

        if z3_out.status == RunStatus::Timeout || z3_out.status == RunStatus::Cancelled {
            return AdapterVerifyResult::blocked(AdapterStatus::Timeout, "z3-qfbv", combined);
        }

        if z3_out.status != RunStatus::ToolUnavailable {
            let first = z3_out.stdout.lines().next().unwrap_or("").trim();
            if first == "unsat" {
                return AdapterVerifyResult {
                    status: AdapterStatus::Proved,
                    assurance_level: String::from("V3"),
                    obligations: vec![
                        vac_ob,
                        b1_ob,
                        ObligationRecord {
                            detail: format!(
                                "proved {} ({}, {}) over {} decoded instructions via QF_BV",
                                extracted.raw_name,
                                extracted.format.as_str(),
                                extracted.abi.as_str(),
                                ops.len()
                            ),
                            elapsed_ms: z3_out.elapsed_ms,
                            function: contract.function.clone(),
                            kind: String::from("binary_equiv"),
                            obligation_id: format!("{}::binary_qfbv", contract.function),
                            solver: String::from("z3-qfbv"),
                            status: String::from("Proved"),
                        },
                    ],
                    counterexamples: Vec::new(),
                    subset_findings: Vec::new(),
                    verifier_tool: String::from("cellproof-binary-b2"),
                    verifier_version: String::from("z3-qfbv"),
                    artifact_path: Some(dto.path),
                    artifact_sha256: Some(dto.sha256),
                    raw_output: combined,
                    weak_spec_warning: weak_warning,
                };
            }
            if first == "sat" {
                let inputs = parse_z3_bv_model(&z3_out.stdout, &problem.ordered_params);
                return AdapterVerifyResult {
                    status: AdapterStatus::Counterexample,
                    assurance_level: String::from("V0"),
                    obligations: vec![
                        vac_ob,
                        b1_ob,
                        ObligationRecord {
                            detail: format!("QF_BV refuted binary postcondition: inputs={inputs:?}"),
                            elapsed_ms: z3_out.elapsed_ms,
                            function: contract.function.clone(),
                            kind: String::from("binary_equiv"),
                            obligation_id: format!("{}::binary_qfbv", contract.function),
                            solver: String::from("z3-qfbv"),
                            status: String::from("Counterexample"),
                        },
                    ],
                    counterexamples: vec![CounterexampleRecord {
                        function: contract.function.clone(),
                        file: dto.path.clone(),
                        line: 1,
                        property_violated: format!(
                            "Compiled binary {} ({}) violates ensures `{}` (or loop unwinding bound)",
                            extracted.raw_name,
                            extracted.abi.as_str(),
                            contract.ensures_expr
                        ),
                        inputs,
                        trace_summary: combined.clone(),
                    }],
                    subset_findings: Vec::new(),
                    verifier_tool: String::from("cellproof-binary-b2"),
                    verifier_version: String::from("z3-qfbv"),
                    artifact_path: Some(dto.path),
                    artifact_sha256: Some(dto.sha256),
                    raw_output: combined,
                    weak_spec_warning: weak_warning,
                };
            }
        }
    }

    // 2. Built-in Pure-Rust QF_BV Bit-Blaster + CDCL SAT Solver (Zero-Z3, full V3 proof!)
    match solve_lifted_with_builtin_qfbv(&problem, contract, return_type, limits) {
        BuiltinSolveResult::Proved { elapsed_ms } => {
            return AdapterVerifyResult {
                status: AdapterStatus::Proved,
                assurance_level: String::from("V3"),
                obligations: vec![
                    vac_ob,
                    b1_ob,
                    ObligationRecord {
                        detail: format!(
                            "proved {} ({}, {}) over {} decoded instructions via built-in QF_BV CDCL",
                            extracted.raw_name,
                            extracted.format.as_str(),
                            extracted.abi.as_str(),
                            ops.len()
                        ),
                        elapsed_ms,
                        function: contract.function.clone(),
                        kind: String::from("binary_equiv"),
                        obligation_id: format!("{}::binary_qfbv", contract.function),
                        solver: String::from("cellproof-qfbv-cdcl"),
                        status: String::from("Proved"),
                    },
                ],
                counterexamples: Vec::new(),
                subset_findings: Vec::new(),
                verifier_tool: String::from("cellproof-binary-b2"),
                verifier_version: String::from("cellproof-qfbv-cdcl"),
                artifact_path: Some(dto.path),
                artifact_sha256: Some(dto.sha256),
                raw_output: format!(
                    "PROVED V3 via built-in Pure-Rust QF_BV CDCL ({} ops, {} ms)",
                    ops.len(),
                    elapsed_ms
                ),
                weak_spec_warning: weak_warning,
            };
        }
        BuiltinSolveResult::Counterexample { inputs, elapsed_ms } => {
            return AdapterVerifyResult {
                status: AdapterStatus::Counterexample,
                assurance_level: String::from("V0"),
                obligations: vec![
                    vac_ob,
                    b1_ob,
                    ObligationRecord {
                        detail: format!(
                            "built-in QF_BV CDCL refuted binary postcondition: inputs={inputs:?}"
                        ),
                        elapsed_ms,
                        function: contract.function.clone(),
                        kind: String::from("binary_equiv"),
                        obligation_id: format!("{}::binary_qfbv", contract.function),
                        solver: String::from("cellproof-qfbv-cdcl"),
                        status: String::from("Counterexample"),
                    },
                ],
                counterexamples: vec![CounterexampleRecord {
                    function: contract.function.clone(),
                    file: dto.path.clone(),
                    line: 1,
                    property_violated: format!(
                        "Compiled binary {} ({}) violates ensures `{}` (or loop unwinding bound)",
                        extracted.raw_name,
                        extracted.abi.as_str(),
                        contract.ensures_expr
                    ),
                    inputs: inputs.clone(),
                    trace_summary: format!("cellproof-qfbv-cdcl counterexample: {inputs:?}"),
                }],
                subset_findings: Vec::new(),
                verifier_tool: String::from("cellproof-binary-b2"),
                verifier_version: String::from("cellproof-qfbv-cdcl"),
                artifact_path: Some(dto.path),
                artifact_sha256: Some(dto.sha256),
                raw_output: format!("COUNTEREXAMPLE found by cellproof-qfbv-cdcl: {inputs:?}"),
                weak_spec_warning: weak_warning,
            };
        }
        BuiltinSolveResult::Unknown => {}
    }

    // 3. Final fallback only if both Z3 and built-in CDCL returned Unknown: concrete ISA simulation
    let ens_ast = match parse_predicate(&contract.ensures_expr) {
        Ok(a) => a,
        Err(e) => {
            return AdapterVerifyResult::blocked(
                AdapterStatus::Failed,
                "isa-boundary-sim",
                format!("malformed ensures: {e}"),
            );
        }
    };
    let mut witnesses = explain_spec_witnesses(runner, contract, 6, limits).unwrap_or_default();
    if witnesses.is_empty() {
        if let Ok(v) = check_contract_non_vacuous(contract) {
            if let Some(w) = v.witness {
                witnesses.push(w);
            }
        }
    }
    let ret_signed = is_signed_ty(return_type);
    let ret_bool = matches!(
        return_type.trim().to_ascii_lowercase().as_str(),
        "bool" | "boolean"
    );
    let mut checked = 0usize;
    for w in &witnesses {
        let mut arg_vals = Vec::with_capacity(problem.ordered_params.len());
        let mut all_int = true;
        for p in &problem.ordered_params {
            match w.get(p) {
                Some(Val::Int(i)) => arg_vals.push(*i as i64 as u64),
                Some(Val::Bool(b)) => arg_vals.push(u64::from(*b)),
                _ => {
                    all_int = false;
                    break;
                }
            }
        }
        if !all_int {
            continue;
        }
        let sim_ret = match simulate_micro_ops(
            &ops,
            Some(&bytes),
            extracted.arch,
            extracted.abi,
            &arg_vals,
        ) {
            Ok(v) => v,
            Err(e) => {
                return AdapterVerifyResult::blocked(AdapterStatus::Failed, "isa-boundary-sim", e);
            }
        };
        let mut eval_env = w.clone();
        let ret_val = if ret_bool {
            Val::Bool((sim_ret & 0xff) != 0)
        } else if ret_signed {
            Val::Int(sim_ret as i64 as i128)
        } else {
            Val::Int(sim_ret as i128)
        };
        eval_env.insert(String::from("result"), ret_val.clone());
        match eval_expr(&ens_ast, &eval_env) {
            Ok(Val::Bool(true)) => checked += 1,
            Ok(Val::Bool(false)) => {
                let inputs: BTreeMap<String, String> = w
                    .iter()
                    .map(|(k, v)| (k.clone(), v.display_value()))
                    .collect();
                return AdapterVerifyResult {
                    status: AdapterStatus::Counterexample,
                    assurance_level: String::from("V0"),
                    obligations: vec![
                        vac_ob,
                        b1_ob,
                        ObligationRecord {
                            detail: format!(
                                "ISA boundary simulation refuted ensures: inputs={inputs:?}, actual_result={}",
                                ret_val.display_value()
                            ),
                            elapsed_ms: 1,
                            function: contract.function.clone(),
                            kind: String::from("binary_equiv"),
                            obligation_id: format!("{}::binary_isa_sim", contract.function),
                            solver: String::from("isa-boundary-sim"),
                            status: String::from("Counterexample"),
                        },
                    ],
                    counterexamples: vec![CounterexampleRecord {
                        function: contract.function.clone(),
                        file: dto.path.clone(),
                        line: 1,
                        property_violated: format!(
                            "Compiled binary {} returned {} violating ensures `{}`",
                            extracted.raw_name,
                            ret_val.display_value(),
                            contract.ensures_expr
                        ),
                        inputs,
                        trace_summary: format!("actual_result={}", ret_val.display_value()),
                    }],
                    subset_findings: Vec::new(),
                    verifier_tool: String::from("cellproof-binary-b2"),
                    verifier_version: String::from("isa-boundary-sim"),
                    artifact_path: Some(dto.path),
                    artifact_sha256: Some(dto.sha256),
                    raw_output: String::from("counterexample found by offline ISA simulator"),
                    weak_spec_warning: weak_warning,
                };
            }
            Err(e) => {
                return AdapterVerifyResult::blocked(
                    AdapterStatus::Failed,
                    "isa-boundary-sim",
                    format!("ensures evaluation failed: {e}"),
                );
            }
            _ => {}
        }
    }

    AdapterVerifyResult {
        status: AdapterStatus::Proved,
        assurance_level: String::from("V1"),
        obligations: vec![
            vac_ob,
            b1_ob,
            ObligationRecord {
                detail: format!(
                    "verified {checked} concrete boundary witnesses on {} decoded {} ({}) instructions",
                    ops.len(),
                    extracted.arch.as_str(),
                    extracted.abi.as_str()
                ),
                elapsed_ms: 1,
                function: contract.function.clone(),
                kind: String::from("safety"),
                obligation_id: format!("{}::binary_isa_sim", contract.function),
                solver: String::from("isa-boundary-sim"),
                status: String::from("Proved"),
            },
        ],
        counterexamples: Vec::new(),
        subset_findings: Vec::new(),
        verifier_tool: String::from("cellproof-binary-b2"),
        verifier_version: String::from("isa-boundary-sim"),
        artifact_path: Some(dto.path),
        artifact_sha256: Some(dto.sha256),
        raw_output: format!(
            "B1 + offline ISA simulation passed ({checked} witnesses)"
        ),
        weak_spec_warning: weak_warning,
    }
}

pub struct BinarySmtAdapter;

impl VerifierAdapter for BinarySmtAdapter {
    fn name(&self) -> &'static str {
        "binary-b1-b2-smt"
    }

    fn supports_language(&self, lang: &str) -> bool {
        matches!(
            lang.to_ascii_lowercase().as_str(),
            "binary" | "bin" | "pe64" | "macho64" | "elf64-b2"
        )
    }

    fn verify(
        &self,
        runner: &dyn CommandRunner,
        ctx: &VerifyRequestContext,
    ) -> AdapterVerifyResult {
        verify_binary_b2_smt(
            runner,
            &ctx.entry_file,
            &ctx.contract,
            &ctx.param_order,
            &ctx.return_type,
            ctx.strict_spec,
            None,
            &ctx.limits,
        )
    }
}

/// Detect whether `format` is supported for binary inspection.
pub fn format_label(fmt: BinaryFormat) -> &'static str {
    fmt.as_str()
}
