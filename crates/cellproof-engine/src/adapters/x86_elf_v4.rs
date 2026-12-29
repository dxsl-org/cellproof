// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Pure Safe-Rust Intel x86-64 ELF64 `.text` Binary Verification Adapter (`V4` on Lean 4 `bv_decide`).
//!
//! Parses ELF64 LE (`e_machine == 62`) `.symtab`/`.strtab`/`.text` and decodes compiled x86-64
//! machine instructions directly in Safe Rust (`#![forbid(unsafe_code)]`, 0 `objdump` scraping,
//! 0 C FFI), demangling Rust symbols via `rustc-demangle`, failing closed via `.unsupported` on
//! any unmodeled opcode or memory side effect, and enforcing split human-pinned `v4_spec_file` vs
//! untrusted AI `v4_proof_file` + `lean --trust=0` + `#print axioms` + `leanchecker` replay.

use std::collections::BTreeMap;

use cellproof_core::anticheat::{
    audit_lean_axioms, scan_source, ScanOptions, DEFAULT_ALLOWED_LEAN_AXIOMS,
};
use cellproof_core::binary::{extract_binary_function, BinaryArch, CallingAbi};
use cellproof_core::receipt::{sha256_hex, ObligationRecord};
use cellproof_core::vacuity_ast::{
    is_mutable_param_type, parse_composite_type, parse_predicate, BinaryOp, CompositeType, Expr,
    UnaryOp,
};

use crate::adapters::{AdapterStatus, AdapterVerifyResult, VerifierAdapter, VerifyRequestContext};
use crate::lean_replay::replay_module;
use crate::mutation_sanity::{check_weak_spec, WeakSpecVerdict};
use crate::runner::{CommandRunner, CommandSpec, RunStatus};
use crate::vacuity_smt::check_non_vacuous_smt;

pub struct X86ElfLeanV4Adapter;

const REG_NAMES: [&str; 16] = [
    ".rax", ".rcx", ".rdx", ".rbx", ".rsp", ".rbp", ".rsi", ".rdi", ".r8", ".r9", ".r10", ".r11",
    ".r12", ".r13", ".r14", ".r15",
];

fn cond_from_cc_nibble(cc: u8) -> Option<&'static str> {
    match cc & 0x0f {
        0x2 => Some(".b"),
        0x3 => Some(".ae"),
        0x4 => Some(".e"),
        0x5 => Some(".ne"),
        0x6 => Some(".be"),
        0x7 => Some(".a"),
        0xc => Some(".l"),
        0xd => Some(".ge"),
        0xe => Some(".le"),
        0xf => Some(".g"),
        _ => None,
    }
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

fn strip_rust_hash_suffix(demangled: &str) -> &str {
    if let Some((prefix, suffix)) = demangled.rsplit_once("::h") {
        if suffix.len() == 16 && suffix.bytes().all(|b| b.is_ascii_hexdigit()) {
            return prefix;
        }
    }
    demangled
}

#[derive(Clone, Debug)]
pub struct ExtractedSymbol<'a> {
    pub raw_name: String,
    pub vaddr: u64,
    pub bytes: &'a [u8],
}

/// Parse an ELF64 LE x86-64 binary and extract the exact machine-code bytes of `symbol_query`.
/// Fails closed on non-ELF64, non-EM_X86_64 (`62`), missing symbol, zero-sized symbol, or
/// ambiguous matches (exact raw name or exact demangled Rust name without `::h<16hex>`).
pub fn extract_elf64_x86_symbol<'a>(
    elf: &'a [u8],
    symbol_query: &str,
) -> Result<ExtractedSymbol<'a>, String> {
    if elf.len() < 64 || &elf[0..4] != b"\x7fELF" || elf[4] != 2 || elf[5] != 1 {
        return Err(String::from("not a 64-bit little-endian ELF binary"));
    }
    let machine = read_u16(elf, 0x12).ok_or("truncated ELF header")?;
    if machine != 62 {
        return Err(format!(
            "ELF e_machine is {machine}, expected 62 (EM_X86_64)"
        ));
    }
    let shoff = read_u64(elf, 40).ok_or("bad shoff")? as usize;
    let shentsize = read_u16(elf, 58).ok_or("bad shentsize")? as usize;
    let shnum = read_u16(elf, 60).ok_or("bad shnum")? as usize;
    if shoff == 0 || shentsize < 64 || shnum == 0 {
        return Err(String::from("ELF binary has no section header table"));
    }

    struct Sec {
        sh_type: u32,
        sh_addr: u64,
        sh_offset: usize,
        sh_size: usize,
        sh_link: u32,
        sh_entsize: usize,
    }
    let mut secs = Vec::with_capacity(shnum);
    for idx in 0..shnum {
        let h = shoff
            .checked_add(idx * shentsize)
            .ok_or("section header overflow")?;
        if h + 64 > elf.len() {
            return Err(String::from("truncated section header table"));
        }
        secs.push(Sec {
            sh_type: read_u32(elf, h + 4).unwrap(),
            sh_addr: read_u64(elf, h + 16).unwrap(),
            sh_offset: read_u64(elf, h + 24).unwrap() as usize,
            sh_size: read_u64(elf, h + 32).unwrap() as usize,
            sh_link: read_u32(elf, h + 40).unwrap(),
            sh_entsize: read_u64(elf, h + 56).unwrap() as usize,
        });
    }

    let mut matches: Vec<ExtractedSymbol<'a>> = Vec::new();
    for sec in &secs {
        // SHT_SYMTAB (2) or SHT_DYNSYM (11)
        if sec.sh_type != 2 && sec.sh_type != 11 {
            continue;
        }
        let str_idx = sec.sh_link as usize;
        if str_idx >= secs.len() {
            continue;
        }
        let str_sec = &secs[str_idx];
        let Some(strtab) =
            elf.get(str_sec.sh_offset..str_sec.sh_offset.saturating_add(str_sec.sh_size))
        else {
            continue;
        };
        let entsize = sec.sh_entsize.max(24);
        let count = sec.sh_size / entsize;
        for i in 0..count {
            let e = sec.sh_offset + i * entsize;
            if e + 24 > elf.len() {
                break;
            }
            let st_name = read_u32(elf, e).unwrap() as usize;
            let st_shndx = read_u16(elf, e + 6).unwrap() as usize;
            let st_value = read_u64(elf, e + 8).unwrap();
            let st_size = read_u64(elf, e + 16).unwrap() as usize;
            if st_name == 0 || st_name >= strtab.len() || st_shndx == 0 || st_shndx >= secs.len() {
                continue;
            }
            let end = strtab[st_name..]
                .iter()
                .position(|&b| b == 0)
                .map_or(strtab.len(), |p| st_name + p);
            let raw_name = String::from_utf8_lossy(&strtab[st_name..end]).into_owned();
            let dem_full = format!("{}", rustc_demangle::demangle(&raw_name));
            let dem_clean = strip_rust_hash_suffix(&dem_full);
            if raw_name == symbol_query || dem_clean == symbol_query {
                if st_size == 0 {
                    return Err(format!("symbol '{raw_name}' has zero size in ELF .symtab"));
                }
                let target_sec = &secs[st_shndx];
                let rel_off = st_value
                    .checked_sub(target_sec.sh_addr)
                    .ok_or_else(|| format!("symbol '{raw_name}' address precedes section start"))?
                    as usize;
                let file_off = target_sec
                    .sh_offset
                    .checked_add(rel_off)
                    .ok_or("symbol file offset overflow")?;
                let slice = elf
                    .get(file_off..file_off.saturating_add(st_size))
                    .ok_or_else(|| format!("symbol '{raw_name}' bytes exceed ELF file bounds"))?;
                matches.push(ExtractedSymbol {
                    raw_name,
                    vaddr: st_value,
                    bytes: slice,
                });
            }
        }
    }

    if matches.is_empty() {
        return Err(format!(
            "symbol '{symbol_query}' not found in ELF .symtab (exact match required)"
        ));
    }
    if matches.len() > 1 {
        let names = matches
            .iter()
            .map(|m| format!("{}@{:#x}", m.raw_name, m.vaddr))
            .collect::<Vec<_>>()
            .join(", ");
        return Err(format!("symbol '{symbol_query}' is ambiguous: {names}"));
    }
    Ok(matches.remove(0))
}

#[derive(Clone, Debug)]
enum DecodedOp {
    Lean(String),
    JmpTarget(i64),
    JccTarget(&'static str, i64),
}

fn sign_ext_i32_to_u64(v: i32) -> u64 {
    (v as i64) as u64
}

fn sign_ext_i8_to_u64(v: i8) -> u64 {
    (v as i64) as u64
}

/// Pure Safe-Rust x86-64 machine-code lifter to `CellProofX86.Instr` Lean 4 expressions.
/// Any unmodeled opcode, memory side-effect, or out-of-symbol/mid-instruction branch emits
/// `.unsupported <offset>` (fail-closed).
pub fn lift_x86_64_bytes_to_lean(code: &[u8]) -> Vec<String> {
    let mut decoded: Vec<(usize, DecodedOp)> = Vec::new();
    let mut i = 0usize;
    let n = code.len();

    while i < n {
        let start = i;
        // `endbr64` (F3 0F 1E FA)
        if i + 4 <= n && code[i..i + 4] == [0xf3, 0x0f, 0x1e, 0xfa] {
            decoded.push((start, DecodedOp::Lean(String::from(".nop"))));
            i += 4;
            continue;
        }
        // `nop` (90)
        if code[i] == 0x90 {
            decoded.push((start, DecodedOp::Lean(String::from(".nop"))));
            i += 1;
            continue;
        }
        // 66 90 (2-byte nop)
        if i + 2 <= n && code[i] == 0x66 && code[i + 1] == 0x90 {
            decoded.push((start, DecodedOp::Lean(String::from(".nop"))));
            i += 2;
            continue;
        }
        // `ret` (C3)
        if code[i] == 0xc3 {
            decoded.push((start, DecodedOp::Lean(String::from(".ret"))));
            i += 1;
            continue;
        }
        // Optional REX prefix (0x40..=0x4F)
        let mut rex = 0u8;
        if (0x40..=0x4f).contains(&code[i]) {
            rex = code[i];
            i += 1;
            if i >= n {
                decoded.push((start, DecodedOp::Lean(format!(".unsupported {start}"))));
                break;
            }
        }
        let rex_w = (rex & 0x08) != 0;
        let rex_r = usize::from((rex & 0x04) != 0) << 3;
        let rex_x = usize::from((rex & 0x02) != 0) << 3;
        let rex_b = usize::from((rex & 0x01) != 0) << 3;
        let w_str = if rex_w { ".w64" } else { ".w32" };

        let op = code[i];
        i += 1;

        match op {
            // Multi-byte NOP `0F 1F /0`
            0x0f if i < n && code[i] == 0x1f => {
                i += 1;
                if let Some(skip) = skip_modrm_mem(code, i) {
                    i += skip;
                    decoded.push((start, DecodedOp::Lean(String::from(".nop"))));
                } else {
                    decoded.push((start, DecodedOp::Lean(format!(".unsupported {start}"))));
                    break;
                }
            }
            // `push r64` (50..=57)
            0x50..=0x57 => {
                let r = rex_b | usize::from(op - 0x50);
                decoded.push((start, DecodedOp::Lean(format!(".push {}", REG_NAMES[r]))));
            }
            // `pop r64` (58..=5F)
            0x58..=0x5f => {
                let r = rex_b | usize::from(op - 0x58);
                decoded.push((start, DecodedOp::Lean(format!(".pop {}", REG_NAMES[r]))));
            }
            // `mov r, imm32/imm64` (B8..=BF)
            0xb8..=0xbf => {
                let r = rex_b | usize::from(op - 0xb8);
                if rex_w {
                    if let Some(imm) = read_u64(code, i) {
                        i += 8;
                        decoded.push((
                            start,
                            DecodedOp::Lean(format!(".mov .w64 {} (.imm {imm}#64)", REG_NAMES[r])),
                        ));
                    } else {
                        decoded.push((start, DecodedOp::Lean(format!(".unsupported {start}"))));
                        break;
                    }
                } else if let Some(imm) = read_u32(code, i) {
                    i += 4;
                    decoded.push((
                        start,
                        DecodedOp::Lean(format!(".mov .w32 {} (.imm {imm}#64)", REG_NAMES[r])),
                    ));
                } else {
                    decoded.push((start, DecodedOp::Lean(format!(".unsupported {start}"))));
                    break;
                }
            }
            // `mov r/m, r` (89) or `mov r, r/m` (8B) — register-only
            0x89 | 0x8b if i < n && (code[i] >> 6) == 0b11 => {
                let modrm = code[i];
                i += 1;
                let reg = rex_r | usize::from((modrm >> 3) & 7);
                let rm = rex_b | usize::from(modrm & 7);
                let (dst, src) = if op == 0x89 { (rm, reg) } else { (reg, rm) };
                decoded.push((
                    start,
                    DecodedOp::Lean(format!(
                        ".mov {w_str} {} (.reg {})",
                        REG_NAMES[dst], REG_NAMES[src]
                    )),
                ));
            }
            // `mov r, imm32` (C7 /0, mod=11)
            0xc7 if i < n && (code[i] >> 6) == 0b11 && ((code[i] >> 3) & 7) == 0 => {
                let rm = rex_b | usize::from(code[i] & 7);
                i += 1;
                if let Some(imm) = read_u32(code, i) {
                    i += 4;
                    let val = if rex_w {
                        sign_ext_i32_to_u64(imm as i32)
                    } else {
                        u64::from(imm)
                    };
                    decoded.push((
                        start,
                        DecodedOp::Lean(format!(".mov {w_str} {} (.imm {val}#64)", REG_NAMES[rm])),
                    ));
                } else {
                    decoded.push((start, DecodedOp::Lean(format!(".unsupported {start}"))));
                    break;
                }
            }
            // `lea r, [base + idx*scale + disp]` (8D /r)
            0x8d if i < n => {
                let modrm = code[i];
                let dst = rex_r | usize::from((modrm >> 3) & 7);
                if let Some((consumed, base, idx_opt, scale, disp)) =
                    decode_lea_mem(code, i, rex_x, rex_b)
                {
                    i += consumed;
                    let idx_s = match idx_opt {
                        Some(ir) => format!("(some {})", REG_NAMES[ir]),
                        None => String::from("none"),
                    };
                    decoded.push((
                        start,
                        DecodedOp::Lean(format!(
                            ".lea {w_str} {} {} {idx_s} {scale}#64 {disp}#64",
                            REG_NAMES[dst], REG_NAMES[base]
                        )),
                    ));
                } else {
                    decoded.push((start, DecodedOp::Lean(format!(".unsupported {start}"))));
                    break;
                }
            }
            // ALU `r/m, r` (01 add, 09 or, 21 and, 29 sub, 31 xor, 39 cmp, 85 test)
            // and `r, r/m` (03 add, 0B or, 23 and, 2B sub, 33 xor, 3B cmp) — register-only
            0x01 | 0x03 | 0x09 | 0x0b | 0x21 | 0x23 | 0x29 | 0x2b | 0x31 | 0x33 | 0x39 | 0x3b
            | 0x85
                if i < n && (code[i] >> 6) == 0b11 =>
            {
                let modrm = code[i];
                i += 1;
                let reg = rex_r | usize::from((modrm >> 3) & 7);
                let rm = rex_b | usize::from(modrm & 7);
                let (dst, src) = if matches!(op, 0x03 | 0x0b | 0x23 | 0x2b | 0x33 | 0x3b) {
                    (reg, rm)
                } else {
                    (rm, reg)
                };
                let ctor = match op {
                    0x01 | 0x03 => ".add",
                    0x09 | 0x0b => ".or_",
                    0x21 | 0x23 => ".and_",
                    0x29 | 0x2b => ".sub",
                    0x31 | 0x33 => ".xor_",
                    0x39 | 0x3b => ".cmp",
                    0x85 => ".test",
                    _ => unreachable!(),
                };
                decoded.push((
                    start,
                    DecodedOp::Lean(format!(
                        "{ctor} {w_str} {} (.reg {})",
                        REG_NAMES[dst], REG_NAMES[src]
                    )),
                ));
            }
            // ALU `r, imm8` (83 /0..7) or `r, imm32` (81 /0..7) — register-only
            0x81 | 0x83 if i < n && (code[i] >> 6) == 0b11 => {
                let modrm = code[i];
                i += 1;
                let ext = (modrm >> 3) & 7;
                let rm = rex_b | usize::from(modrm & 7);
                let imm_val = if op == 0x83 {
                    if i >= n {
                        decoded.push((start, DecodedOp::Lean(format!(".unsupported {start}"))));
                        break;
                    }
                    let v = sign_ext_i8_to_u64(code[i] as i8);
                    i += 1;
                    v
                } else if let Some(v32) = read_u32(code, i) {
                    i += 4;
                    sign_ext_i32_to_u64(v32 as i32)
                } else {
                    decoded.push((start, DecodedOp::Lean(format!(".unsupported {start}"))));
                    break;
                };
                let ctor = match ext {
                    0 => Some(".add"),
                    1 => Some(".or_"),
                    4 => Some(".and_"),
                    5 => Some(".sub"),
                    6 => Some(".xor_"),
                    7 => Some(".cmp"),
                    _ => None,
                };
                if let Some(c) = ctor {
                    decoded.push((
                        start,
                        DecodedOp::Lean(format!(
                            "{c} {w_str} {} (.imm {imm_val}#64)",
                            REG_NAMES[rm]
                        )),
                    ));
                } else {
                    decoded.push((start, DecodedOp::Lean(format!(".unsupported {start}"))));
                }
            }
            // `F7 /0` test r, imm32; `F7 /2` not r — register-only
            0xf7 if i < n && (code[i] >> 6) == 0b11 => {
                let modrm = code[i];
                i += 1;
                let ext = (modrm >> 3) & 7;
                let rm = rex_b | usize::from(modrm & 7);
                if ext == 2 {
                    decoded.push((
                        start,
                        DecodedOp::Lean(format!(".not_ {w_str} {}", REG_NAMES[rm])),
                    ));
                } else if ext == 0 {
                    if let Some(v32) = read_u32(code, i) {
                        i += 4;
                        let val = sign_ext_i32_to_u64(v32 as i32);
                        decoded.push((
                            start,
                            DecodedOp::Lean(format!(
                                ".test {w_str} {} (.imm {val}#64)",
                                REG_NAMES[rm]
                            )),
                        ));
                    } else {
                        decoded.push((start, DecodedOp::Lean(format!(".unsupported {start}"))));
                        break;
                    }
                } else {
                    decoded.push((start, DecodedOp::Lean(format!(".unsupported {start}"))));
                }
            }
            // `shl`/`shr r, 1` (D1 /4,/5) or `r, imm8` (C1 /4,/5) — register-only
            0xd1 | 0xc1 if i < n && (code[i] >> 6) == 0b11 => {
                let modrm = code[i];
                i += 1;
                let ext = (modrm >> 3) & 7;
                let rm = rex_b | usize::from(modrm & 7);
                let amt = if op == 0xd1 {
                    1u64
                } else if i < n {
                    let v = u64::from(code[i]);
                    i += 1;
                    v
                } else {
                    decoded.push((start, DecodedOp::Lean(format!(".unsupported {start}"))));
                    break;
                };
                match ext {
                    4 => decoded.push((
                        start,
                        DecodedOp::Lean(format!(".shl {w_str} {} {amt}#64", REG_NAMES[rm])),
                    )),
                    5 => decoded.push((
                        start,
                        DecodedOp::Lean(format!(".shr {w_str} {} {amt}#64", REG_NAMES[rm])),
                    )),
                    _ => decoded.push((start, DecodedOp::Lean(format!(".unsupported {start}")))),
                }
            }
            // `jmp rel8` (EB) / `jmp rel32` (E9)
            0xeb if i < n => {
                let rel = code[i] as i8 as i64;
                i += 1;
                decoded.push((start, DecodedOp::JmpTarget(i as i64 + rel)));
            }
            0xe9 => {
                if let Some(rel32) = read_u32(code, i) {
                    i += 4;
                    decoded.push((
                        start,
                        DecodedOp::JmpTarget(i as i64 + (rel32 as i32) as i64),
                    ));
                } else {
                    decoded.push((start, DecodedOp::Lean(format!(".unsupported {start}"))));
                    break;
                }
            }
            // `jcc rel8` (70..=7F)
            0x70..=0x7f if i < n => {
                let rel = code[i] as i8 as i64;
                i += 1;
                if let Some(cc) = cond_from_cc_nibble(op) {
                    decoded.push((start, DecodedOp::JccTarget(cc, i as i64 + rel)));
                } else {
                    decoded.push((start, DecodedOp::Lean(format!(".unsupported {start}"))));
                }
            }
            // Two-byte `0F ...` opcodes (`cmovcc`, `setcc`, `jcc rel32`, `movzx`)
            0x0f if i < n => {
                let op2 = code[i];
                i += 1;
                match op2 {
                    0x40..=0x4f if i < n && (code[i] >> 6) == 0b11 => {
                        let modrm = code[i];
                        i += 1;
                        let dst = rex_r | usize::from((modrm >> 3) & 7);
                        let src = rex_b | usize::from(modrm & 7);
                        if let Some(cc) = cond_from_cc_nibble(op2) {
                            decoded.push((
                                start,
                                DecodedOp::Lean(format!(
                                    ".cmov {cc} {w_str} {} {}",
                                    REG_NAMES[dst], REG_NAMES[src]
                                )),
                            ));
                        } else {
                            decoded.push((start, DecodedOp::Lean(format!(".unsupported {start}"))));
                        }
                    }
                    0x90..=0x9f if i < n && (code[i] >> 6) == 0b11 => {
                        let modrm = code[i];
                        i += 1;
                        let dst = rex_b | usize::from(modrm & 7);
                        if let Some(cc) = cond_from_cc_nibble(op2) {
                            decoded.push((
                                start,
                                DecodedOp::Lean(format!(".setcc {cc} {}", REG_NAMES[dst])),
                            ));
                        } else {
                            decoded.push((start, DecodedOp::Lean(format!(".unsupported {start}"))));
                        }
                    }
                    0x80..=0x8f => {
                        if let Some(rel32) = read_u32(code, i) {
                            i += 4;
                            if let Some(cc) = cond_from_cc_nibble(op2) {
                                decoded.push((
                                    start,
                                    DecodedOp::JccTarget(cc, i as i64 + (rel32 as i32) as i64),
                                ));
                            } else {
                                decoded.push((
                                    start,
                                    DecodedOp::Lean(format!(".unsupported {start}")),
                                ));
                            }
                        } else {
                            decoded.push((start, DecodedOp::Lean(format!(".unsupported {start}"))));
                            break;
                        }
                    }
                    0xb6 if i < n && (code[i] >> 6) == 0b11 => {
                        let modrm = code[i];
                        i += 1;
                        let dst = rex_r | usize::from((modrm >> 3) & 7);
                        let src = rex_b | usize::from(modrm & 7);
                        decoded.push((
                            start,
                            DecodedOp::Lean(format!(
                                ".movzx {w_str} .w8 {} {}",
                                REG_NAMES[dst], REG_NAMES[src]
                            )),
                        ));
                    }
                    _ => {
                        decoded.push((start, DecodedOp::Lean(format!(".unsupported {start}"))));
                        break;
                    }
                }
            }
            _ => {
                decoded.push((start, DecodedOp::Lean(format!(".unsupported {start}"))));
                break;
            }
        }
    }

    let off_to_pc: BTreeMap<usize, usize> = decoded
        .iter()
        .enumerate()
        .map(|(pc, (off, _))| (*off, pc))
        .collect();

    decoded
        .into_iter()
        .map(|(off, item)| match item {
            DecodedOp::Lean(s) => s,
            DecodedOp::JmpTarget(target) => {
                if let Some(&pc) = usize::try_from(target).ok().and_then(|t| off_to_pc.get(&t)) {
                    format!(".jmp {pc}")
                } else {
                    format!(".unsupported {off}")
                }
            }
            DecodedOp::JccTarget(cc, target) => {
                if let Some(&pc) = usize::try_from(target).ok().and_then(|t| off_to_pc.get(&t)) {
                    format!(".jcc {cc} {pc}")
                } else {
                    format!(".unsupported {off}")
                }
            }
        })
        .collect()
}

fn skip_modrm_mem(code: &[u8], off: usize) -> Option<usize> {
    let modrm = *code.get(off)?;
    let mode = modrm >> 6;
    let rm = modrm & 7;
    let mut len = 1usize;
    if mode == 3 {
        return Some(len);
    }
    if rm == 4 {
        let sib = *code.get(off + len)?;
        len += 1;
        if mode == 0 && (sib & 7) == 5 {
            len += 4;
        }
    } else if mode == 0 && rm == 5 {
        len += 4;
    }
    if mode == 1 {
        len += 1;
    } else if mode == 2 {
        len += 4;
    }
    (off + len <= code.len()).then_some(len)
}

fn decode_lea_mem(
    code: &[u8],
    off: usize,
    rex_x: usize,
    rex_b: usize,
) -> Option<(usize, usize, Option<usize>, u64, u64)> {
    let modrm = *code.get(off)?;
    let mode = modrm >> 6;
    let rm = modrm & 7;
    if mode == 3 || (mode == 0 && rm == 5) {
        return None; // register form or RIP-relative not modeled
    }
    let mut len = 1usize;
    let (base, idx_opt, scale) = if rm == 4 {
        let sib = *code.get(off + len)?;
        len += 1;
        let sc = 1u64 << (sib >> 6);
        let idx_raw = rex_x | usize::from((sib >> 3) & 7);
        let base_raw = sib & 7;
        if mode == 0 && base_raw == 5 {
            return None; // disp32 without base
        }
        let idx_opt = if idx_raw == 4 { None } else { Some(idx_raw) };
        (rex_b | usize::from(base_raw), idx_opt, sc)
    } else {
        (rex_b | usize::from(rm), None, 1u64)
    };
    let disp = match mode {
        0 => 0u64,
        1 => {
            let b = *code.get(off + len)? as i8;
            len += 1;
            sign_ext_i8_to_u64(b)
        }
        2 => {
            let v = read_u32(code, off + len)? as i32;
            len += 4;
            sign_ext_i32_to_u64(v)
        }
        _ => return None,
    };
    Some((len, base, idx_opt, scale, disp))
}

const ARM64_REG_NAMES: [&str; 32] = [
    ".x0", ".x1", ".x2", ".x3", ".x4", ".x5", ".x6", ".x7", ".x8", ".x9", ".x10", ".x11", ".x12",
    ".x13", ".x14", ".x15", ".x16", ".x17", ".x18", ".x19", ".x20", ".x21", ".x22", ".x23", ".x24",
    ".x25", ".x26", ".x27", ".x28", ".x29", ".x30", ".xzr",
];

fn arm64_cond_lean(cc: u8) -> Option<&'static str> {
    match cc & 0xf {
        0x0 => Some(".eq"),
        0x1 => Some(".ne"),
        0x2 => Some(".cs"),
        0x3 => Some(".cc"),
        0x8 => Some(".hi"),
        0x9 => Some(".ls"),
        0xa => Some(".ge"),
        0xb => Some(".lt"),
        0xc => Some(".gt"),
        0xd => Some(".le"),
        _ => None,
    }
}

/// Pure Safe-Rust AArch64 (ARM64) machine-code lifter to `CellProofArm64.Instr` Lean 4 expressions.
/// Fails closed via `.unsupported <offset>` on any unmodeled instruction.
pub fn lift_aarch64_bytes_to_lean(code: &[u8]) -> Vec<String> {
    if code.len() % 4 != 0 || code.is_empty() {
        return vec![String::from(".unsupported 0")];
    }
    let count = code.len() / 4;
    let mut out = Vec::with_capacity(count);
    for idx in 0..count {
        let off = idx * 4;
        let insn = read_u32(code, off).unwrap_or(0);
        let sf = (insn >> 31) != 0;
        let w_str = if sf { ".w64" } else { ".w32" };
        let rd = (insn & 0x1f) as usize;
        let rn = ((insn >> 5) & 0x1f) as usize;
        let rm = ((insn >> 16) & 0x1f) as usize;

        if insn == 0xd503_201f {
            out.push(String::from(".nop"));
        } else if insn == 0xd65f_03c0 {
            out.push(String::from(".ret"));
        } else if (insn & 0x1f00_0000) == 0x1100_0000 {
            let is_sub = (insn & 0x4000_0000) != 0;
            let set_flags = (insn & 0x2000_0000) != 0;
            let sh = (insn >> 22) & 3;
            let imm12 = u64::from((insn >> 10) & 0xfff) << (if sh == 1 { 12 } else { 0 });
            if set_flags && is_sub && rd == 31 {
                out.push(format!(
                    ".cmpImm {w_str} {} {imm12}#64",
                    ARM64_REG_NAMES[rn]
                ));
            } else {
                let op = if is_sub { ".subImm" } else { ".addImm" };
                out.push(format!(
                    "{op} {w_str} {} {} {imm12}#64",
                    ARM64_REG_NAMES[rd], ARM64_REG_NAMES[rn]
                ));
            }
        } else if (insn & 0x1f20_0000) == 0x0b00_0000 && ((insn >> 10) & 0x3f) == 0 {
            let is_sub = (insn & 0x4000_0000) != 0;
            let set_flags = (insn & 0x2000_0000) != 0;
            if set_flags && is_sub && rd == 31 {
                out.push(format!(
                    ".cmpReg {w_str} {} {}",
                    ARM64_REG_NAMES[rn], ARM64_REG_NAMES[rm]
                ));
            } else {
                let op = if is_sub { ".subReg" } else { ".addReg" };
                out.push(format!(
                    "{op} {w_str} {} {} {}",
                    ARM64_REG_NAMES[rd], ARM64_REG_NAMES[rn], ARM64_REG_NAMES[rm]
                ));
            }
        } else if (insn & 0x1f80_0000) == 0x1280_0000 {
            // MOVN / MOVZ / MOVK wide immediate
            let opc = (insn >> 29) & 3;
            let hw = (insn >> 21) & 3;
            let imm16 = u64::from((insn >> 5) & 0xffff);
            let shift = hw * 16;
            match opc {
                2 => out.push(format!(
                    ".movz {w_str} {} {}#64",
                    ARM64_REG_NAMES[rd],
                    imm16 << shift
                )),
                0 => out.push(format!(
                    ".movn {w_str} {} {}#64",
                    ARM64_REG_NAMES[rd],
                    imm16 << shift
                )),
                3 => out.push(format!(
                    ".movk {w_str} {} {imm16}#64 {shift}",
                    ARM64_REG_NAMES[rd]
                )),
                _ => {
                    out.push(format!(".unsupported {off}"));
                    break;
                }
            }
        } else if (insn & 0x1f00_0000) == 0x0a00_0000 && ((insn >> 10) & 0x3f) == 0 {
            // Logical shifted register (shift == 0): AND/BIC, ORR/MOV/ORN/MVN, EOR/EON, ANDS/TST
            let opc = (insn >> 29) & 3;
            let n_bit = (insn >> 21) & 1;
            match (opc, n_bit) {
                (0, 0) => out.push(format!(
                    ".andReg {w_str} {} {} {}",
                    ARM64_REG_NAMES[rd], ARM64_REG_NAMES[rn], ARM64_REG_NAMES[rm]
                )),
                (0, 1) => out.push(format!(
                    ".bicReg {w_str} {} {} {}",
                    ARM64_REG_NAMES[rd], ARM64_REG_NAMES[rn], ARM64_REG_NAMES[rm]
                )),
                (1, 0) if rn == 31 => out.push(format!(
                    ".mov {w_str} {} {}",
                    ARM64_REG_NAMES[rd], ARM64_REG_NAMES[rm]
                )),
                (1, 0) => out.push(format!(
                    ".orrReg {w_str} {} {} {}",
                    ARM64_REG_NAMES[rd], ARM64_REG_NAMES[rn], ARM64_REG_NAMES[rm]
                )),
                (1, 1) if rn == 31 => out.push(format!(
                    ".mvn {w_str} {} {}",
                    ARM64_REG_NAMES[rd], ARM64_REG_NAMES[rm]
                )),
                (1, 1) => out.push(format!(
                    ".ornReg {w_str} {} {} {}",
                    ARM64_REG_NAMES[rd], ARM64_REG_NAMES[rn], ARM64_REG_NAMES[rm]
                )),
                (2, 0) => out.push(format!(
                    ".eorReg {w_str} {} {} {}",
                    ARM64_REG_NAMES[rd], ARM64_REG_NAMES[rn], ARM64_REG_NAMES[rm]
                )),
                (2, 1) => out.push(format!(
                    ".eonReg {w_str} {} {} {}",
                    ARM64_REG_NAMES[rd], ARM64_REG_NAMES[rn], ARM64_REG_NAMES[rm]
                )),
                (3, 0) if rd == 31 => out.push(format!(
                    ".tstReg {w_str} {} {}",
                    ARM64_REG_NAMES[rn], ARM64_REG_NAMES[rm]
                )),
                (3, 0) => out.push(format!(
                    ".andsReg {w_str} {} {} {}",
                    ARM64_REG_NAMES[rd], ARM64_REG_NAMES[rn], ARM64_REG_NAMES[rm]
                )),
                _ => {
                    out.push(format!(".unsupported {off}"));
                    break;
                }
            }
        } else if (insn & 0x7fe0_0000) == 0x1b00_0000
            && ((insn >> 10) & 0x1f) == 31
            && ((insn >> 15) & 1) == 0
        {
            // MUL (MADD with ra == 31, o0 == 0)
            out.push(format!(
                ".mulReg {w_str} {} {} {}",
                ARM64_REG_NAMES[rd], ARM64_REG_NAMES[rn], ARM64_REG_NAMES[rm]
            ));
        } else if (insn & 0x7fe0_f800) == 0x1ac0_0800 {
            // UDIV / SDIV
            let op = if ((insn >> 10) & 1) != 0 {
                ".sdivReg"
            } else {
                ".udivReg"
            };
            out.push(format!(
                "{op} {w_str} {} {} {}",
                ARM64_REG_NAMES[rd], ARM64_REG_NAMES[rn], ARM64_REG_NAMES[rm]
            ));
        } else if (insn & 0x7fe0_f000) == 0x1ac0_2000 {
            // LSLV / LSRV / ASRV
            let op = match (insn >> 10) & 3 {
                0 => Some(".lslReg"),
                1 => Some(".lsrReg"),
                2 => Some(".asrReg"),
                _ => None,
            };
            if let Some(op) = op {
                out.push(format!(
                    "{op} {w_str} {} {} {}",
                    ARM64_REG_NAMES[rd], ARM64_REG_NAMES[rn], ARM64_REG_NAMES[rm]
                ));
            } else {
                out.push(format!(".unsupported {off}"));
                break;
            }
        } else if (insn & 0x7f80_0000) == 0x5300_0000 || (insn & 0x7f80_0000) == 0x1300_0000 {
            // UBFM / SBFM immediate shift aliases (LSL, LSR, ASR)
            let is_signed = (insn & 0x4000_0000) == 0;
            let immr = u64::from((insn >> 16) & 0x3f);
            let imms = u64::from((insn >> 10) & 0x3f);
            let max_bit = if sf { 63u64 } else { 31u64 };
            if imms == max_bit {
                let op = if is_signed { ".asrImm" } else { ".lsrImm" };
                out.push(format!(
                    "{op} {w_str} {} {} {immr}#64",
                    ARM64_REG_NAMES[rd], ARM64_REG_NAMES[rn]
                ));
            } else if !is_signed && imms + 1 == immr {
                out.push(format!(
                    ".lslImm {w_str} {} {} {}#64",
                    ARM64_REG_NAMES[rd],
                    ARM64_REG_NAMES[rn],
                    max_bit - imms
                ));
            } else {
                out.push(format!(".unsupported {off}"));
                break;
            }
        } else if (insn & 0x3fe0_0000) == 0x1a80_0000 {
            // CSEL / CSINC / CSINV / CSNEG
            let op_bit = (insn >> 30) & 1;
            let o2 = (insn >> 10) & 1;
            let ctor = match (op_bit, o2) {
                (0, 0) => ".csel",
                (0, 1) => ".csinc",
                (1, 0) => ".csinv",
                _ => ".csneg",
            };
            if let Some(cc) = arm64_cond_lean(((insn >> 12) & 0xf) as u8) {
                out.push(format!(
                    "{ctor} {cc} {w_str} {} {} {}",
                    ARM64_REG_NAMES[rd], ARM64_REG_NAMES[rn], ARM64_REG_NAMES[rm]
                ));
            } else {
                out.push(format!(".unsupported {off}"));
                break;
            }
        } else if (insn & 0xfc00_0000) == 0x1400_0000 {
            // Unconditional `b imm26`
            let mut imm = (insn & 0x03ff_ffff) as i32;
            if (imm & (1 << 25)) != 0 {
                imm |= !0x03ff_ffff;
            }
            let tgt_pc = (idx as i64) + i64::from(imm);
            if tgt_pc >= 0 && (tgt_pc as usize) < count {
                out.push(format!(".b {}", tgt_pc as usize));
            } else {
                out.push(format!(".unsupported {off}"));
                break;
            }
        } else if (insn & 0xff00_0010) == 0x5400_0000 {
            // Conditional `b.cond imm19`
            let mut imm = ((insn >> 5) & 0x7ffff) as i32;
            if (imm & (1 << 18)) != 0 {
                imm |= !0x7ffff;
            }
            let tgt_pc = (idx as i64) + i64::from(imm);
            if let Some(cc) = arm64_cond_lean((insn & 0xf) as u8) {
                if tgt_pc >= 0 && (tgt_pc as usize) < count {
                    out.push(format!(".bcond {cc} {}", tgt_pc as usize));
                } else {
                    out.push(format!(".unsupported {off}"));
                    break;
                }
            } else {
                out.push(format!(".unsupported {off}"));
                break;
            }
        } else if (insn & 0x7e00_0000) == 0x3400_0000 {
            // CBZ / CBNZ imm19
            let non_zero = (insn & 0x0100_0000) != 0;
            let imm19 = (((insn >> 5) & 0x7ffff) as i32) << 13 >> 13;
            let tgt_pc = (idx as i64) + i64::from(imm19);
            if tgt_pc >= 0 && (tgt_pc as usize) < count {
                let op = if non_zero { ".cbnz" } else { ".cbz" };
                out.push(format!(
                    "{op} {w_str} {} {}",
                    ARM64_REG_NAMES[rd], tgt_pc as usize
                ));
            } else {
                out.push(format!(".unsupported {off}"));
                break;
            }
        } else {
            out.push(format!(".unsupported {off}"));
            break;
        }
    }
    out
}

const RV64_REG_NAMES: [&str; 32] = [
    ".x0", ".x1", ".x2", ".x3", ".x4", ".x5", ".x6", ".x7", ".x8", ".x9", ".x10", ".x11", ".x12",
    ".x13", ".x14", ".x15", ".x16", ".x17", ".x18", ".x19", ".x20", ".x21", ".x22", ".x23", ".x24",
    ".x25", ".x26", ".x27", ".x28", ".x29", ".x30", ".x31",
];

fn rv_sext(val: u32, bits: u32) -> i64 {
    let shift = 64 - bits;
    ((u64::from(val) << shift) as i64) >> shift
}

#[derive(Clone, Debug)]
enum RvDecodedOp {
    Lean(String),
    Jump(i64),
    Branch(&'static str, usize, usize, i64),
}

/// Pure Safe-Rust RISC-V 64 (`RV64IMAC`: 32-bit `RV64IM` + 16-bit compressed `RVC`)
/// machine-code lifter to `CellProofRiscv64.Instr` Lean 4 expressions.
/// Fails closed via `.unsupported <offset>` on any unmodeled opcode (`ecall`, memory, etc.)
/// or out-of-symbol / mid-instruction branch target.
pub fn lift_riscv64_bytes_to_lean(code: &[u8]) -> Vec<String> {
    lift_riscv64_bytes_to_lean_at(code, 0)
}

/// Like [`lift_riscv64_bytes_to_lean`], resolving `AUIPC` PC-relative values against `base_vaddr`.
pub fn lift_riscv64_bytes_to_lean_at(code: &[u8], base_vaddr: u64) -> Vec<String> {
    if code.is_empty() || code.len() % 2 != 0 {
        return vec![String::from(".unsupported 0")];
    }
    let mut decoded: Vec<(usize, RvDecodedOp)> = Vec::new();
    let mut i = 0usize;
    let n = code.len();

    while i < n {
        let start = i;
        let lo16 = read_u16(code, i).unwrap_or(0);

        if (lo16 & 0b11) != 0b11 {
            // 16-bit RVC compressed instruction
            i += 2;
            let q = lo16 & 0b11;
            let funct3 = (lo16 >> 13) & 0b111;
            let rd_full = ((lo16 >> 7) & 0x1f) as usize;
            let rs2_full = ((lo16 >> 2) & 0x1f) as usize;
            let rdp = 8 + (((lo16 >> 7) & 0x7) as usize);
            let rs2p = 8 + (((lo16 >> 2) & 0x7) as usize);

            match (q, funct3) {
                (0b01, 0b000) => {
                    // c.nop / c.addi
                    let imm =
                        rv_sext((((lo16 >> 12) & 1) << 5 | ((lo16 >> 2) & 0x1f)) as u32, 6) as u64;
                    if rd_full == 0 {
                        decoded.push((start, RvDecodedOp::Lean(String::from(".nop"))));
                    } else {
                        decoded.push((
                            start,
                            RvDecodedOp::Lean(format!(
                                ".addImm .w64 {} {} {imm}#64",
                                RV64_REG_NAMES[rd_full], RV64_REG_NAMES[rd_full]
                            )),
                        ));
                    }
                }
                (0b01, 0b001) if rd_full != 0 => {
                    // c.addiw
                    let imm =
                        rv_sext((((lo16 >> 12) & 1) << 5 | ((lo16 >> 2) & 0x1f)) as u32, 6) as u64;
                    decoded.push((
                        start,
                        RvDecodedOp::Lean(format!(
                            ".addImm .w32 {} {} {imm}#64",
                            RV64_REG_NAMES[rd_full], RV64_REG_NAMES[rd_full]
                        )),
                    ));
                }
                (0b01, 0b010) => {
                    // c.li
                    let imm =
                        rv_sext((((lo16 >> 12) & 1) << 5 | ((lo16 >> 2) & 0x1f)) as u32, 6) as u64;
                    decoded.push((
                        start,
                        RvDecodedOp::Lean(format!(".li {} {imm}#64", RV64_REG_NAMES[rd_full])),
                    ));
                }
                (0b01, 0b011) if rd_full != 0 && rd_full != 2 => {
                    // c.lui
                    let raw = (((lo16 >> 12) & 1) << 5 | ((lo16 >> 2) & 0x1f)) as u32;
                    let imm = (rv_sext(raw, 6) << 12) as u64;
                    decoded.push((
                        start,
                        RvDecodedOp::Lean(format!(".li {} {imm}#64", RV64_REG_NAMES[rd_full])),
                    ));
                }
                (0b01, 0b100) => {
                    let sub = (lo16 >> 10) & 0b11;
                    let shamt = u64::from(((lo16 >> 12) & 1) << 5 | ((lo16 >> 2) & 0x1f));
                    match sub {
                        0b00 => decoded.push((
                            start,
                            RvDecodedOp::Lean(format!(
                                ".srlImm .w64 {} {} {shamt}#64",
                                RV64_REG_NAMES[rdp], RV64_REG_NAMES[rdp]
                            )),
                        )),
                        0b01 => decoded.push((
                            start,
                            RvDecodedOp::Lean(format!(
                                ".sraImm .w64 {} {} {shamt}#64",
                                RV64_REG_NAMES[rdp], RV64_REG_NAMES[rdp]
                            )),
                        )),
                        0b10 => {
                            let imm = rv_sext(shamt as u32, 6) as u64;
                            decoded.push((
                                start,
                                RvDecodedOp::Lean(format!(
                                    ".andImm {} {} {imm}#64",
                                    RV64_REG_NAMES[rdp], RV64_REG_NAMES[rdp]
                                )),
                            ));
                        }
                        0b11 => {
                            let bit12 = (lo16 >> 12) & 1;
                            let f2 = (lo16 >> 5) & 0b11;
                            let op_s = match (bit12, f2) {
                                (0, 0b00) => Some(format!(
                                    ".subReg .w64 {} {} {}",
                                    RV64_REG_NAMES[rdp], RV64_REG_NAMES[rdp], RV64_REG_NAMES[rs2p]
                                )),
                                (0, 0b01) => Some(format!(
                                    ".xorReg {} {} {}",
                                    RV64_REG_NAMES[rdp], RV64_REG_NAMES[rdp], RV64_REG_NAMES[rs2p]
                                )),
                                (0, 0b10) => Some(format!(
                                    ".orReg {} {} {}",
                                    RV64_REG_NAMES[rdp], RV64_REG_NAMES[rdp], RV64_REG_NAMES[rs2p]
                                )),
                                (0, 0b11) => Some(format!(
                                    ".andReg {} {} {}",
                                    RV64_REG_NAMES[rdp], RV64_REG_NAMES[rdp], RV64_REG_NAMES[rs2p]
                                )),
                                (1, 0b00) => Some(format!(
                                    ".subReg .w32 {} {} {}",
                                    RV64_REG_NAMES[rdp], RV64_REG_NAMES[rdp], RV64_REG_NAMES[rs2p]
                                )),
                                (1, 0b01) => Some(format!(
                                    ".addReg .w32 {} {} {}",
                                    RV64_REG_NAMES[rdp], RV64_REG_NAMES[rdp], RV64_REG_NAMES[rs2p]
                                )),
                                _ => None,
                            };
                            if let Some(s) = op_s {
                                decoded.push((start, RvDecodedOp::Lean(s)));
                            } else {
                                decoded.push((
                                    start,
                                    RvDecodedOp::Lean(format!(".unsupported {start}")),
                                ));
                                break;
                            }
                        }
                        _ => unreachable!(),
                    }
                }
                (0b01, 0b101) => {
                    // c.j imm[11|4|9:8|10|6|7|3:1|5]
                    let u = u32::from(lo16);
                    let imm = (((u >> 12) & 1) << 11)
                        | (((u >> 11) & 1) << 4)
                        | (((u >> 9) & 0x3) << 8)
                        | (((u >> 8) & 1) << 10)
                        | (((u >> 7) & 1) << 6)
                        | (((u >> 6) & 1) << 7)
                        | (((u >> 3) & 0x7) << 1)
                        | (((u >> 2) & 1) << 5);
                    decoded.push((start, RvDecodedOp::Jump((start as i64) + rv_sext(imm, 12))));
                }
                (0b01, 0b110 | 0b111) => {
                    // c.beqz / c.bnez
                    let u = u32::from(lo16);
                    let imm = (((u >> 12) & 1) << 8)
                        | (((u >> 10) & 0x3) << 3)
                        | (((u >> 5) & 0x3) << 6)
                        | (((u >> 3) & 0x3) << 1)
                        | (((u >> 2) & 1) << 5);
                    let cc = if funct3 == 0b110 { ".eq" } else { ".ne" };
                    decoded.push((
                        start,
                        RvDecodedOp::Branch(cc, rdp, 0, (start as i64) + rv_sext(imm, 9)),
                    ));
                }
                (0b10, 0b000) => {
                    let shamt = u64::from(((lo16 >> 12) & 1) << 5 | ((lo16 >> 2) & 0x1f));
                    decoded.push((
                        start,
                        RvDecodedOp::Lean(format!(
                            ".sllImm .w64 {} {} {shamt}#64",
                            RV64_REG_NAMES[rd_full], RV64_REG_NAMES[rd_full]
                        )),
                    ));
                }
                (0b10, 0b100) => {
                    let bit12 = (lo16 >> 12) & 1;
                    if bit12 == 0 && rs2_full == 0 && rd_full == 1 {
                        // c.jr ra -> ret
                        decoded.push((start, RvDecodedOp::Lean(String::from(".ret"))));
                    } else if bit12 == 0 && rs2_full != 0 {
                        // c.mv
                        decoded.push((
                            start,
                            RvDecodedOp::Lean(format!(
                                ".mv {} {}",
                                RV64_REG_NAMES[rd_full], RV64_REG_NAMES[rs2_full]
                            )),
                        ));
                    } else if bit12 == 1 && rs2_full != 0 {
                        // c.add
                        decoded.push((
                            start,
                            RvDecodedOp::Lean(format!(
                                ".addReg .w64 {} {} {}",
                                RV64_REG_NAMES[rd_full],
                                RV64_REG_NAMES[rd_full],
                                RV64_REG_NAMES[rs2_full]
                            )),
                        ));
                    } else {
                        decoded.push((start, RvDecodedOp::Lean(format!(".unsupported {start}"))));
                        break;
                    }
                }
                _ => {
                    decoded.push((start, RvDecodedOp::Lean(format!(".unsupported {start}"))));
                    break;
                }
            }
            continue;
        }

        // 32-bit RV64IM instruction
        let Some(insn) = read_u32(code, i) else {
            decoded.push((start, RvDecodedOp::Lean(format!(".unsupported {start}"))));
            break;
        };
        i += 4;
        let opcode = insn & 0x7f;
        let rd = ((insn >> 7) & 0x1f) as usize;
        let funct3 = (insn >> 12) & 0x7;
        let rs1 = ((insn >> 15) & 0x1f) as usize;
        let rs2 = ((insn >> 20) & 0x1f) as usize;
        let funct7 = (insn >> 25) & 0x7f;

        match opcode {
            0x37 => {
                // LUI
                let imm = rv_sext(insn & 0xffff_f000, 32) as u64;
                decoded.push((
                    start,
                    RvDecodedOp::Lean(format!(".li {} {imm}#64", RV64_REG_NAMES[rd])),
                ));
            }
            0x17 => {
                // AUIPC
                let imm = rv_sext(insn & 0xffff_f000, 32) as u64;
                let val = base_vaddr.wrapping_add(start as u64).wrapping_add(imm);
                decoded.push((
                    start,
                    RvDecodedOp::Lean(format!(".auipc {} {val}#64", RV64_REG_NAMES[rd])),
                ));
            }
            0x13 | 0x1b => {
                // OP-IMM / OP-IMM-32
                let w = if opcode == 0x1b { ".w32" } else { ".w64" };
                let imm_i = rv_sext(insn >> 20, 12) as u64;
                let shamt = u64::from((insn >> 20) & if opcode == 0x1b { 0x1f } else { 0x3f });
                let op_s = match (opcode, funct3) {
                    (_, 0b000) if rd == 0 && rs1 == 0 && imm_i == 0 => Some(String::from(".nop")),
                    (0x13, 0b000) if rs1 == 0 => {
                        Some(format!(".li {} {imm_i}#64", RV64_REG_NAMES[rd]))
                    }
                    (0x13, 0b000) if imm_i == 0 => Some(format!(
                        ".mv {} {}",
                        RV64_REG_NAMES[rd], RV64_REG_NAMES[rs1]
                    )),
                    (_, 0b000) => Some(format!(
                        ".addImm {w} {} {} {imm_i}#64",
                        RV64_REG_NAMES[rd], RV64_REG_NAMES[rs1]
                    )),
                    (0x13, 0b010) => Some(format!(
                        ".sltImm {} {} {imm_i}#64",
                        RV64_REG_NAMES[rd], RV64_REG_NAMES[rs1]
                    )),
                    (0x13, 0b011) => Some(format!(
                        ".sltuImm {} {} {imm_i}#64",
                        RV64_REG_NAMES[rd], RV64_REG_NAMES[rs1]
                    )),
                    (0x13, 0b100) => Some(format!(
                        ".xorImm {} {} {imm_i}#64",
                        RV64_REG_NAMES[rd], RV64_REG_NAMES[rs1]
                    )),
                    (0x13, 0b110) => Some(format!(
                        ".orImm {} {} {imm_i}#64",
                        RV64_REG_NAMES[rd], RV64_REG_NAMES[rs1]
                    )),
                    (0x13, 0b111) => Some(format!(
                        ".andImm {} {} {imm_i}#64",
                        RV64_REG_NAMES[rd], RV64_REG_NAMES[rs1]
                    )),
                    (_, 0b001) => Some(format!(
                        ".sllImm {w} {} {} {shamt}#64",
                        RV64_REG_NAMES[rd], RV64_REG_NAMES[rs1]
                    )),
                    (_, 0b101) if (insn & 0x4000_0000) != 0 => Some(format!(
                        ".sraImm {w} {} {} {shamt}#64",
                        RV64_REG_NAMES[rd], RV64_REG_NAMES[rs1]
                    )),
                    (_, 0b101) => Some(format!(
                        ".srlImm {w} {} {} {shamt}#64",
                        RV64_REG_NAMES[rd], RV64_REG_NAMES[rs1]
                    )),
                    _ => None,
                };
                if let Some(s) = op_s {
                    decoded.push((start, RvDecodedOp::Lean(s)));
                } else {
                    decoded.push((start, RvDecodedOp::Lean(format!(".unsupported {start}"))));
                    break;
                }
            }
            0x33 | 0x3b => {
                // OP / OP-32 (RV64IM)
                let w = if opcode == 0x3b { ".w32" } else { ".w64" };
                let op_s = match (funct7, funct3) {
                    (0x00, 0b000) => Some(format!(
                        ".addReg {w} {} {} {}",
                        RV64_REG_NAMES[rd], RV64_REG_NAMES[rs1], RV64_REG_NAMES[rs2]
                    )),
                    (0x20, 0b000) => Some(format!(
                        ".subReg {w} {} {} {}",
                        RV64_REG_NAMES[rd], RV64_REG_NAMES[rs1], RV64_REG_NAMES[rs2]
                    )),
                    (0x00, 0b001) => Some(format!(
                        ".sllReg {w} {} {} {}",
                        RV64_REG_NAMES[rd], RV64_REG_NAMES[rs1], RV64_REG_NAMES[rs2]
                    )),
                    (0x00, 0b010) if opcode == 0x33 => Some(format!(
                        ".sltReg {} {} {}",
                        RV64_REG_NAMES[rd], RV64_REG_NAMES[rs1], RV64_REG_NAMES[rs2]
                    )),
                    (0x00, 0b011) if opcode == 0x33 => Some(format!(
                        ".sltuReg {} {} {}",
                        RV64_REG_NAMES[rd], RV64_REG_NAMES[rs1], RV64_REG_NAMES[rs2]
                    )),
                    (0x00, 0b100) if opcode == 0x33 => Some(format!(
                        ".xorReg {} {} {}",
                        RV64_REG_NAMES[rd], RV64_REG_NAMES[rs1], RV64_REG_NAMES[rs2]
                    )),
                    (0x00, 0b101) => Some(format!(
                        ".srlReg {w} {} {} {}",
                        RV64_REG_NAMES[rd], RV64_REG_NAMES[rs1], RV64_REG_NAMES[rs2]
                    )),
                    (0x20, 0b101) => Some(format!(
                        ".sraReg {w} {} {} {}",
                        RV64_REG_NAMES[rd], RV64_REG_NAMES[rs1], RV64_REG_NAMES[rs2]
                    )),
                    (0x00, 0b110) if opcode == 0x33 => Some(format!(
                        ".orReg {} {} {}",
                        RV64_REG_NAMES[rd], RV64_REG_NAMES[rs1], RV64_REG_NAMES[rs2]
                    )),
                    (0x00, 0b111) if opcode == 0x33 => Some(format!(
                        ".andReg {} {} {}",
                        RV64_REG_NAMES[rd], RV64_REG_NAMES[rs1], RV64_REG_NAMES[rs2]
                    )),
                    (0x01, 0b000) => Some(format!(
                        ".mulReg {w} {} {} {}",
                        RV64_REG_NAMES[rd], RV64_REG_NAMES[rs1], RV64_REG_NAMES[rs2]
                    )),
                    (0x01, 0b100) => Some(format!(
                        ".divReg {w} {} {} {}",
                        RV64_REG_NAMES[rd], RV64_REG_NAMES[rs1], RV64_REG_NAMES[rs2]
                    )),
                    (0x01, 0b101) => Some(format!(
                        ".divuReg {w} {} {} {}",
                        RV64_REG_NAMES[rd], RV64_REG_NAMES[rs1], RV64_REG_NAMES[rs2]
                    )),
                    (0x01, 0b110) => Some(format!(
                        ".remReg {w} {} {} {}",
                        RV64_REG_NAMES[rd], RV64_REG_NAMES[rs1], RV64_REG_NAMES[rs2]
                    )),
                    (0x01, 0b111) => Some(format!(
                        ".remuReg {w} {} {} {}",
                        RV64_REG_NAMES[rd], RV64_REG_NAMES[rs1], RV64_REG_NAMES[rs2]
                    )),
                    _ => None,
                };
                if let Some(s) = op_s {
                    decoded.push((start, RvDecodedOp::Lean(s)));
                } else {
                    decoded.push((start, RvDecodedOp::Lean(format!(".unsupported {start}"))));
                    break;
                }
            }
            0x63 => {
                // BRANCH (beq, bne, blt, bge, bltu, bgeu)
                let imm = (((insn >> 31) & 1) << 12)
                    | (((insn >> 7) & 1) << 11)
                    | (((insn >> 25) & 0x3f) << 5)
                    | (((insn >> 8) & 0xf) << 1);
                let cc = match funct3 {
                    0b000 => Some(".eq"),
                    0b001 => Some(".ne"),
                    0b100 => Some(".lt"),
                    0b101 => Some(".ge"),
                    0b110 => Some(".ltu"),
                    0b111 => Some(".geu"),
                    _ => None,
                };
                if let Some(c) = cc {
                    decoded.push((
                        start,
                        RvDecodedOp::Branch(c, rs1, rs2, (start as i64) + rv_sext(imm, 13)),
                    ));
                } else {
                    decoded.push((start, RvDecodedOp::Lean(format!(".unsupported {start}"))));
                    break;
                }
            }
            0x6f if rd == 0 => {
                // JAL x0, offset (unconditional jump `j`)
                let imm = (((insn >> 31) & 1) << 20)
                    | (((insn >> 12) & 0xff) << 12)
                    | (((insn >> 20) & 1) << 11)
                    | (((insn >> 21) & 0x3ff) << 1);
                decoded.push((start, RvDecodedOp::Jump((start as i64) + rv_sext(imm, 21))));
            }
            0x67 if rd == 0 && rs1 == 1 && funct3 == 0 && (insn >> 20) == 0 => {
                // JALR x0, 0(ra) -> `ret`
                decoded.push((start, RvDecodedOp::Lean(String::from(".ret"))));
            }
            _ => {
                decoded.push((start, RvDecodedOp::Lean(format!(".unsupported {start}"))));
                break;
            }
        }
    }

    let off_to_pc: BTreeMap<usize, usize> = decoded
        .iter()
        .enumerate()
        .map(|(pc, (off, _))| (*off, pc))
        .collect();

    decoded
        .into_iter()
        .map(|(off, op)| match op {
            RvDecodedOp::Lean(s) => s,
            RvDecodedOp::Jump(target) => {
                if let Some(&pc) = usize::try_from(target).ok().and_then(|t| off_to_pc.get(&t)) {
                    format!(".j {pc}")
                } else {
                    format!(".unsupported {off}")
                }
            }
            RvDecodedOp::Branch(cc, rs1, rs2, target) => {
                if let Some(&pc) = usize::try_from(target).ok().and_then(|t| off_to_pc.get(&t)) {
                    format!(
                        ".branch {cc} {} {} {pc}",
                        RV64_REG_NAMES[rs1], RV64_REG_NAMES[rs2]
                    )
                } else {
                    format!(".unsupported {off}")
                }
            }
        })
        .collect()
}

fn is_signed_lean_ty(ty: &str) -> bool {
    matches!(
        ty.trim().to_ascii_lowercase().as_str(),
        "i8" | "i16" | "i32" | "i64" | "isize" | "int"
    )
}

fn is_bool_lean_ty(ty: &str) -> bool {
    matches!(ty.trim().to_ascii_lowercase().as_str(), "bool" | "boolean")
}

fn expr_to_lean_bv64_mapped(
    expr: &Expr,
    param_types: &BTreeMap<String, String>,
    var_map: &BTreeMap<String, String>,
    signed_default: bool,
) -> Result<String, String> {
    match expr {
        Expr::Int(v) => {
            if *v < 0 {
                Ok(format!("(-({} : BitVec 64))", v.unsigned_abs()))
            } else {
                Ok(format!("({v} : BitVec 64)"))
            }
        }
        Expr::Bool(b) => Ok(String::from(if *b { "true" } else { "false" })),
        Expr::Str(_) => Err(String::from("string literals unsupported in V4 bv_decide")),
        Expr::Var(name) => {
            let ident = if let Some(mapped) = var_map.get(name) {
                mapped.clone()
            } else if param_types.contains_key(name) {
                name.clone()
            } else {
                return Err(format!("unknown variable '{name}' in V4 contract"));
            };
            if param_types.get(name).is_some_and(|t| is_bool_lean_ty(t)) {
                Ok(format!("(({ident}) != 0#64)"))
            } else {
                Ok(ident)
            }
        }
        Expr::Unary(UnaryOp::Not, inner) => Ok(format!(
            "(!({}))",
            expr_to_lean_bv64_mapped(inner, param_types, var_map, signed_default)?
        )),
        Expr::Unary(UnaryOp::Neg, inner) => Ok(format!(
            "(-({}))",
            expr_to_lean_bv64_mapped(inner, param_types, var_map, signed_default)?
        )),
        Expr::Unary(UnaryOp::BitNot, inner) => Ok(format!(
            "(~~~({}))",
            expr_to_lean_bv64_mapped(inner, param_types, var_map, signed_default)?
        )),
        Expr::Binary(op, l, r) => {
            let ls = expr_to_lean_bv64_mapped(l, param_types, var_map, signed_default)?;
            let rs = expr_to_lean_bv64_mapped(r, param_types, var_map, signed_default)?;
            let signed = match (l.as_ref(), r.as_ref()) {
                (Expr::Var(n), _) => param_types.get(n).is_some_and(|t| is_signed_lean_ty(t)),
                (_, Expr::Var(n)) => param_types.get(n).is_some_and(|t| is_signed_lean_ty(t)),
                _ => signed_default,
            };
            let s = match op {
                BinaryOp::Implies => format!("((!({ls})) || ({rs}))"),
                BinaryOp::Or => format!("(({ls}) || ({rs}))"),
                BinaryOp::And => format!("(({ls}) && ({rs}))"),
                BinaryOp::Eq => format!("(({ls}) == ({rs}))"),
                BinaryOp::Ne => format!("(({ls}) != ({rs}))"),
                BinaryOp::Lt => format!(
                    "(BitVec.{} ({ls}) ({rs}))",
                    if signed { "slt" } else { "ult" }
                ),
                BinaryOp::Le => format!(
                    "(BitVec.{} ({ls}) ({rs}))",
                    if signed { "sle" } else { "ule" }
                ),
                BinaryOp::Gt => format!(
                    "(BitVec.{} ({rs}) ({ls}))",
                    if signed { "slt" } else { "ult" }
                ),
                BinaryOp::Ge => format!(
                    "(BitVec.{} ({rs}) ({ls}))",
                    if signed { "sle" } else { "ule" }
                ),
                BinaryOp::Add => format!("(({ls}) + ({rs}))"),
                BinaryOp::Sub => format!("(({ls}) - ({rs}))"),
                BinaryOp::Mul => format!("(({ls}) * ({rs}))"),
                BinaryOp::Div => {
                    if signed {
                        format!("(BitVec.sdiv ({ls}) ({rs}))")
                    } else {
                        format!("(({ls}) / ({rs}))")
                    }
                }
                BinaryOp::Mod => {
                    if signed {
                        format!("(BitVec.srem ({ls}) ({rs}))")
                    } else {
                        format!("(({ls}) % ({rs}))")
                    }
                }
                BinaryOp::BitAnd => format!("(({ls}) &&& ({rs}))"),
                BinaryOp::BitOr => format!("(({ls}) ||| ({rs}))"),
                BinaryOp::BitXor => format!("(({ls}) ^^^ ({rs}))"),
                BinaryOp::Shl => format!("(({ls}) <<< ({rs}))"),
                BinaryOp::Shr => {
                    if signed {
                        format!("(BitVec.sshiftRight ({ls}) ({rs}).toNat)")
                    } else {
                        format!("(({ls}) >>> ({rs}))")
                    }
                }
            };
            Ok(s)
        }
        Expr::Call(name, args) => match name.as_str() {
            "min" if args.len() == 2 => {
                let a = expr_to_lean_bv64_mapped(&args[0], param_types, var_map, signed_default)?;
                let b = expr_to_lean_bv64_mapped(&args[1], param_types, var_map, signed_default)?;
                let cmp = if signed_default { "sle" } else { "ule" };
                Ok(format!(
                    "(if BitVec.{cmp} ({a}) ({b}) then ({a}) else ({b}))"
                ))
            }
            "max" if args.len() == 2 => {
                let a = expr_to_lean_bv64_mapped(&args[0], param_types, var_map, signed_default)?;
                let b = expr_to_lean_bv64_mapped(&args[1], param_types, var_map, signed_default)?;
                let cmp = if signed_default { "sle" } else { "ule" };
                Ok(format!(
                    "(if BitVec.{cmp} ({b}) ({a}) then ({a}) else ({b}))"
                ))
            }
            "abs" if args.len() == 1 => {
                let a = expr_to_lean_bv64_mapped(&args[0], param_types, var_map, signed_default)?;
                Ok(format!(
                    "(if BitVec.slt ({a}) 0#64 then (-({a})) else ({a}))"
                ))
            }
            _ => Err(format!("builtin '{name}' unsupported in V4 auto synthesis")),
        },
    }
}

/// Translate a `.spec.toml` contract `Expr` into a Lean 4 `BitVec 64` / `Bool` expression
/// compatible with `Std.Tactic.BVDecide` (`bv_decide`) for Zero-Manual-Proof `V4` theorems.
pub fn expr_to_lean_bv64(
    expr: &Expr,
    param_types: &BTreeMap<String, String>,
    result_ident: &str,
    signed_default: bool,
) -> Result<String, String> {
    let mut var_map = BTreeMap::new();
    var_map.insert(String::from("result"), String::from(result_ident));
    expr_to_lean_bv64_mapped(expr, param_types, &var_map, signed_default)
}

/// Automatically synthesize a complete, kernel-checkable Lean 4 `V4` driver (`bv_decide`)
/// directly from a compiled binary (`ELF64` / `PE32+` / `Mach-O 64` across `x86_64`, `aarch64`,
/// or `riscv64`) and a `.spec.toml` `ContractSpec` — zero manual `.lean` files required!
///
/// Supports full ABI register arities (`0..=6` SysV, `0..=4` Win64, `0..=8` AAPCS64/LP64),
/// `bool` parameters/returns, and 2-register immutable struct/tuple parameters & returns.
/// Fails closed on `&mut`, arrays, and `Option`/`Result` (`#[repr(Rust)]` ABI unspecified).
///
/// Returns `(driver_lean_source, theorem_name, arch_label, instruction_count)`.
pub fn synthesize_auto_v4_lean_driver(
    binary_bytes: &[u8],
    ctx: &VerifyRequestContext,
) -> Result<(String, String, String, usize), String> {
    let (raw_name, arch, abi, fn_vaddr, code_bytes): (String, BinaryArch, CallingAbi, u64, &[u8]) =
        match extract_binary_function(binary_bytes, &ctx.function_name) {
            Ok(f) => (f.raw_name, f.arch, f.abi, f.addr, f.bytes),
            Err(orig_err) => match extract_elf64_x86_symbol(binary_bytes, &ctx.function_name) {
                Ok(s) => (
                    s.raw_name,
                    BinaryArch::X86_64,
                    CallingAbi::SysVAmd64,
                    s.vaddr,
                    s.bytes,
                ),
                Err(_) => return Err(format!("V4 auto extract failed: {orig_err}")),
            },
        };
    let (lean_pkg, state_ty, instr_ty, arch_label, lifted) = match arch {
        BinaryArch::X86_64 => (
            "CellProofX86",
            "CellProofX86.MachineState",
            "CellProofX86.Instr",
            "x86-64",
            lift_x86_64_bytes_to_lean(code_bytes),
        ),
        BinaryArch::Aarch64 => (
            "CellProofArm64",
            "CellProofArm64.ArmState",
            "CellProofArm64.Instr",
            "aarch64",
            lift_aarch64_bytes_to_lean(code_bytes),
        ),
        BinaryArch::Riscv64 => (
            "CellProofRiscv64",
            "CellProofRiscv64.RvState",
            "CellProofRiscv64.Instr",
            "riscv64",
            lift_riscv64_bytes_to_lean_at(code_bytes, fn_vaddr),
        ),
        other => {
            return Err(format!(
                "V4 auto requires x86_64, aarch64, or riscv64 binary (got {})",
                other.as_str()
            ));
        }
    };
    if lifted.is_empty() {
        return Err(String::from("V4 auto lifted instruction list is empty"));
    }
    if let Some(bad) = lifted.iter().find(|ins| ins.contains(".unsupported")) {
        return Err(format!(
            "V4 auto fail-closed: unmodeled machine instruction ({bad}) in {raw_name}"
        ));
    }

    let ordered_params: Vec<String> = if !ctx.param_order.is_empty() {
        ctx.param_order.clone()
    } else {
        ctx.contract.params.keys().cloned().collect()
    };

    // Flatten scalar and 1-2 field immutable struct/tuple parameters into ABI register binders.
    let mut reg_binders: Vec<String> = Vec::new();
    let mut bool_binders: Vec<String> = Vec::new();
    let mut all_types: BTreeMap<String, String> = BTreeMap::new();
    let mut var_map: BTreeMap<String, String> = BTreeMap::new();

    for pname in &ordered_params {
        let Some(ty_str) = ctx.contract.params.get(pname) else {
            return Err(format!("V4 auto missing type for parameter '{pname}'"));
        };
        if is_mutable_param_type(ty_str) {
            return Err(format!(
                "V4 auto does not support mutable reference/pointer parameter '{pname}: {ty_str}'; use offline B2 or split V4 spec"
            ));
        }
        match parse_composite_type(ty_str) {
            None => {
                reg_binders.push(pname.clone());
                if is_bool_lean_ty(ty_str) {
                    bool_binders.push(pname.clone());
                }
                var_map.insert(pname.clone(), pname.clone());
                all_types.insert(pname.clone(), ty_str.clone());
            }
            Some(CompositeType::Struct { fields, mutable }) => {
                if mutable {
                    return Err(format!(
                        "V4 auto does not support mutable struct parameter '{pname}: {ty_str}'"
                    ));
                }
                if fields.is_empty() || fields.len() > 2 {
                    return Err(format!(
                        "V4 auto supports 1-2 register struct parameters, got {} field(s) for '{pname}'",
                        fields.len()
                    ));
                }
                for (fname, fty) in fields {
                    if is_mutable_param_type(&fty) || parse_composite_type(&fty).is_some() {
                        return Err(format!(
                            "V4 auto requires scalar fields in struct parameter '{pname}.{fname}: {fty}'"
                        ));
                    }
                    let binder = format!("{pname}__{fname}");
                    let key = format!("{pname}.{fname}");
                    reg_binders.push(binder.clone());
                    if is_bool_lean_ty(&fty) {
                        bool_binders.push(binder.clone());
                    }
                    var_map.insert(key.clone(), binder);
                    all_types.insert(key, fty);
                }
            }
            Some(CompositeType::Tuple(elems)) => {
                if elems.len() > 2 {
                    return Err(format!(
                        "V4 auto supports up to 2-register tuple parameters, got {} elements for '{pname}'",
                        elems.len()
                    ));
                }
                for (idx, ety) in elems.into_iter().enumerate() {
                    if is_mutable_param_type(&ety) || parse_composite_type(&ety).is_some() {
                        return Err(format!(
                            "V4 auto requires scalar elements in tuple parameter '{pname}.{idx}: {ety}'"
                        ));
                    }
                    let binder = format!("{pname}__{idx}");
                    let key = format!("{pname}.{idx}");
                    reg_binders.push(binder.clone());
                    if is_bool_lean_ty(&ety) {
                        bool_binders.push(binder.clone());
                    }
                    var_map.insert(key.clone(), binder);
                    all_types.insert(key, ety);
                }
            }
            Some(CompositeType::Option(_)) | Some(CompositeType::Result { .. }) => {
                return Err(format!(
                    "V4 auto refuses Option/Result parameter '{pname}: {ty_str}' (unspecified #[repr(Rust)] ABI layout); use a #[repr(C)] 2-field struct {{ ... }}"
                ));
            }
            Some(CompositeType::FixedArray { .. }) | Some(CompositeType::MutScalar(_)) => {
                return Err(format!(
                    "V4 auto does not support memory/array/&mut parameter '{pname}: {ty_str}'"
                ));
            }
        }
    }

    // Bind scalar or 2-register struct/tuple return values.
    let is_pair_return: bool;
    let signed_ret: bool;
    match parse_composite_type(&ctx.return_type) {
        None => {
            is_pair_return = false;
            signed_ret = is_signed_lean_ty(&ctx.return_type);
            var_map.insert(String::from("result"), String::from("__out.2"));
            all_types.insert(String::from("result"), ctx.return_type.clone());
        }
        Some(CompositeType::Struct {
            fields,
            mutable: false,
        }) if fields.len() == 1 => {
            let (f0, t0) = &fields[0];
            if is_mutable_param_type(t0) || parse_composite_type(t0).is_some() {
                return Err(format!(
                    "V4 auto requires scalar fields in return struct '{f0}: {t0}'"
                ));
            }
            is_pair_return = false;
            signed_ret = is_signed_lean_ty(t0);
            var_map.insert(format!("result.{f0}"), String::from("__out.2"));
            all_types.insert(format!("result.{f0}"), t0.clone());
        }
        Some(CompositeType::Struct {
            fields,
            mutable: false,
        }) if fields.len() == 2 => {
            for (fname, fty) in &fields {
                if is_mutable_param_type(fty) || parse_composite_type(fty).is_some() {
                    return Err(format!(
                        "V4 auto requires scalar fields in return struct '{fname}: {fty}'"
                    ));
                }
            }
            is_pair_return = true;
            signed_ret = is_signed_lean_ty(&fields[0].1) && is_signed_lean_ty(&fields[1].1);
            var_map.insert(format!("result.{}", fields[0].0), String::from("__out.2.1"));
            var_map.insert(format!("result.{}", fields[1].0), String::from("__out.2.2"));
            all_types.insert(format!("result.{}", fields[0].0), fields[0].1.clone());
            all_types.insert(format!("result.{}", fields[1].0), fields[1].1.clone());
        }
        Some(CompositeType::Tuple(elems)) if elems.len() == 2 => {
            for (idx, ety) in elems.iter().enumerate() {
                if is_mutable_param_type(ety) || parse_composite_type(ety).is_some() {
                    return Err(format!(
                        "V4 auto requires scalar elements in return tuple 'result.{idx}: {ety}'"
                    ));
                }
            }
            is_pair_return = true;
            signed_ret = is_signed_lean_ty(&elems[0]) && is_signed_lean_ty(&elems[1]);
            var_map.insert(String::from("result.0"), String::from("__out.2.1"));
            var_map.insert(String::from("result.1"), String::from("__out.2.2"));
            all_types.insert(String::from("result.0"), elems[0].clone());
            all_types.insert(String::from("result.1"), elems[1].clone());
        }
        Some(CompositeType::Option(_)) | Some(CompositeType::Result { .. }) => {
            return Err(format!(
                "V4 auto refuses Option/Result return type '{}' (unspecified #[repr(Rust)] ABI layout); use a #[repr(C)] 2-field struct {{ ... }}",
                ctx.return_type
            ));
        }
        _ => {
            return Err(format!(
                "V4 auto unsupported return type '{}' (supports scalar or 2-register struct/tuple)",
                ctx.return_type
            ));
        }
    }

    let arity = reg_binders.len();
    let fuel = lifted.len().saturating_mul(4).saturating_add(8);
    let args_spaced = reg_binders.join(" ");
    let args_suffix = if args_spaced.is_empty() {
        String::new()
    } else {
        format!(" {args_spaced}")
    };

    let run_call = match (abi, is_pair_return, arity) {
        (CallingAbi::SysVAmd64, false, 0..=6) => {
            format!("CellProofX86.runSysV{arity} extractedProg {fuel} s0{args_suffix}")
        }
        (CallingAbi::SysVAmd64, true, 0..=6) => {
            format!("CellProofX86.runSysVPair{arity} extractedProg {fuel} s0{args_suffix}")
        }
        (CallingAbi::Win64, false, 0..=4) => {
            format!("CellProofX86.runWin64_{arity} extractedProg {fuel} s0{args_suffix}")
        }
        (CallingAbi::Win64, true, 0..=4) => {
            format!("CellProofX86.runWin64Pair{arity} extractedProg {fuel} s0{args_suffix}")
        }
        (CallingAbi::Aapcs64, false, 0..=8) => {
            format!("CellProofArm64.runAapcs{arity} extractedProg {fuel} s0{args_suffix}")
        }
        (CallingAbi::Aapcs64, true, 0..=8) => {
            format!("CellProofArm64.runAapcsPair{arity} extractedProg {fuel} s0{args_suffix}")
        }
        (CallingAbi::Riscv64Lp64, false, 0..=8) => {
            format!("CellProofRiscv64.runLp64_{arity} extractedProg {fuel} s0{args_suffix}")
        }
        (CallingAbi::Riscv64Lp64, true, 0..=8) => {
            format!("CellProofRiscv64.runLp64Pair{arity} extractedProg {fuel} s0{args_suffix}")
        }
        (abi, _, n) => {
            return Err(format!(
                "V4 auto ABI runner for {} with {n} register param(s) exceeds modeled register arity",
                abi.as_str()
            ));
        }
    };

    let req_ast = parse_predicate(&ctx.contract.requires_expr)?;
    let ens_ast = parse_predicate(&ctx.contract.ensures_expr)?;
    let mut req_lean = expr_to_lean_bv64_mapped(&req_ast, &all_types, &var_map, signed_ret)?;
    for bb in &bool_binders {
        req_lean = format!("(({req_lean}) && (({bb} == 0#64) || ({bb} == 1#64)))");
    }
    let ens_lean = expr_to_lean_bv64_mapped(&ens_ast, &all_types, &var_map, signed_ret)?;

    let sanitized_fn: String = ctx
        .function_name
        .chars()
        .map(|c| {
            if c.is_ascii_alphanumeric() || c == '_' {
                c
            } else {
                '_'
            }
        })
        .collect();
    let theorem_name = ctx
        .theorem_name
        .clone()
        .unwrap_or_else(|| format!("{sanitized_fn}_v4_auto"));

    let param_binders = if reg_binders.is_empty() {
        String::new()
    } else {
        format!(" ({args_spaced} : BitVec 64)")
    };

    let prog_def = format!(
        "@[simp] def extractedProg : List {instr_ty} := [\n  {}\n]\n",
        lifted.join(",\n  ")
    );
    let driver_src = format!(
        "import Std.Tactic.BVDecide\nimport {lean_pkg}\n\n{prog_def}\ntheorem {theorem_name} (s0 : {state_ty}){param_binders} :\n    ({req_lean}) = true →\n    (let __out := {run_call}; __out.1 = true ∧ ({ens_lean}) = true) := by\n  simp\n  bv_decide\n\n#print axioms {theorem_name}\n"
    );

    Ok((
        driver_src,
        theorem_name,
        String::from(arch_label),
        lifted.len(),
    ))
}

impl VerifierAdapter for X86ElfLeanV4Adapter {
    fn name(&self) -> &'static str {
        "x86-elf-lean4-v4"
    }

    fn supports_language(&self, lang: &str) -> bool {
        matches!(
            lang.to_ascii_lowercase().as_str(),
            "x86-elf-v4" | "arm64-v4" | "riscv64-elf-v4" | "v4" | "elf64"
        )
    }

    fn verify(
        &self,
        runner: &dyn CommandRunner,
        ctx: &VerifyRequestContext,
    ) -> AdapterVerifyResult {
        let Ok(elf_bytes) = std::fs::read(&ctx.entry_file) else {
            return AdapterVerifyResult::blocked(
                AdapterStatus::Failed,
                "x86-elf-v4",
                "cannot read binary artifact",
            );
        };
        let elf_sha = sha256_hex(&elf_bytes);

        // Mode A: Zero-Manual-Proof Automated V4 (`--v4-auto`, Lean 4 `bv_decide` + `leanchecker`)
        if ctx.v4_auto && ctx.v4_spec_path.is_none() && ctx.v4_proof_path.is_none() {
            let vac = match check_non_vacuous_smt(runner, &ctx.contract, &ctx.limits) {
                Ok(v) if v.satisfiable => v,
                Ok(v) => {
                    return AdapterVerifyResult::blocked(
                        AdapterStatus::VacuousSpec,
                        &v.engine,
                        v.reason,
                    );
                }
                Err(e) => {
                    return AdapterVerifyResult::blocked(AdapterStatus::VacuousSpec, "vacuity", e);
                }
            };
            let mut weak_warning = vac.weak_spec_warning.clone();
            if let Ok(wv) = check_weak_spec(
                runner,
                &ctx.contract,
                &ctx.return_type,
                ctx.strict_spec,
                &ctx.limits,
            ) {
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
            let (driver_src, theorem_name, arch_label, instr_count) =
                match synthesize_auto_v4_lean_driver(&elf_bytes, ctx) {
                    Ok(v) => v,
                    Err(e) => {
                        return AdapterVerifyResult::blocked(
                            AdapterStatus::SubsetRefused,
                            "x86-elf-v4-auto",
                            e,
                        );
                    }
                };
            let Ok(tmp) = tempfile::tempdir() else {
                return AdapterVerifyResult::blocked(
                    AdapterStatus::Failed,
                    "x86-elf-v4-auto",
                    "tempdir failed",
                );
            };
            let driver = tmp.path().join("v4_auto_driver.lean");
            if std::fs::write(&driver, &driver_src).is_err() {
                return AdapterVerifyResult::blocked(
                    AdapterStatus::Failed,
                    "x86-elf-v4-auto",
                    "write v4_auto_driver.lean failed",
                );
            }
            let lean_cmd = if let Some(pkg) = &ctx.x86_lean_pkg_dir {
                CommandSpec::new(
                    "lake",
                    ["env", "lean", "--trust=0", &driver.to_string_lossy()],
                )
                .with_cwd(pkg.clone())
            } else {
                CommandSpec::new("lean", ["--trust=0", &driver.to_string_lossy()])
            };
            let lean_out = runner.run(&lean_cmd, &ctx.limits);
            let combined = format!("{}\n{}", lean_out.stdout, lean_out.stderr)
                .trim()
                .to_string();
            match lean_out.status {
                RunStatus::ToolUnavailable => {
                    return AdapterVerifyResult::blocked(
                        AdapterStatus::ToolUnavailable,
                        "lean4",
                        combined,
                    );
                }
                RunStatus::Timeout => {
                    return AdapterVerifyResult::blocked(
                        AdapterStatus::Timeout,
                        "x86-elf-v4-auto",
                        combined,
                    );
                }
                RunStatus::Success => {}
                _ => {
                    return AdapterVerifyResult::blocked(
                        AdapterStatus::Failed,
                        "x86-elf-v4-auto",
                        combined,
                    );
                }
            }
            let ax = audit_lean_axioms(
                &lean_out.stdout,
                &[theorem_name.as_str()],
                DEFAULT_ALLOWED_LEAN_AXIOMS,
                "<lean-v4-auto>",
            );
            if !ax.passed {
                return AdapterVerifyResult::blocked(
                    AdapterStatus::AntiCheatBlocked,
                    "lean4-axiom-auditor",
                    ax.violations
                        .iter()
                        .map(|v| format!("[{}] {}", v.rule_id, v.message))
                        .collect::<Vec<_>>()
                        .join("\n"),
                );
            }
            let replay = replay_module(
                runner,
                &driver,
                &ctx.limits,
                ctx.x86_lean_pkg_dir.as_deref(),
            );
            if !replay.ok {
                return AdapterVerifyResult::blocked(
                    AdapterStatus::AntiCheatBlocked,
                    "leanchecker",
                    format!(
                        "leanchecker replay failed ({:?}): {}",
                        replay.status, replay.message
                    ),
                );
            }
            return AdapterVerifyResult {
                status: AdapterStatus::Proved,
                assurance_level: String::from("V4"),
                obligations: vec![
                    ObligationRecord {
                        detail: format!("witness={:?}", vac.witness),
                        elapsed_ms: 1,
                        function: ctx.function_name.clone(),
                        kind: String::from("vacuity_sat"),
                        obligation_id: format!("{}::vacuity_sat", ctx.function_name),
                        solver: vac.engine,
                        status: String::from("Proved"),
                    },
                    ObligationRecord {
                        detail: format!(
                            "auto-synthesized V4 bv_decide over {instr_count} {arch_label} instructions"
                        ),
                        elapsed_ms: lean_out.elapsed_ms + replay.elapsed_ms,
                        function: ctx.function_name.clone(),
                        kind: String::from("binary_equiv"),
                        obligation_id: format!("{}::{theorem_name}", ctx.function_name),
                        solver: String::from("lean4-bv_decide+leanchecker"),
                        status: String::from("Proved"),
                    },
                ],
                counterexamples: Vec::new(),
                subset_findings: Vec::new(),
                verifier_tool: format!("cellproof-{arch_label}-lean4-auto"),
                verifier_version: String::from("lean4-trust0"),
                artifact_path: Some(ctx.entry_file.to_string_lossy().replace('\\', "/")),
                artifact_sha256: Some(elf_sha),
                raw_output: combined,
                weak_spec_warning: weak_warning,
            };
        }

        // Mode B: Split human-pinned v4_spec_file vs untrusted AI v4_proof_file
        let (Some(spec_path), Some(expected_spec_sha), Some(proof_path), Some(theorem_name)) = (
            &ctx.v4_spec_path,
            &ctx.v4_spec_sha256,
            &ctx.v4_proof_path,
            &ctx.theorem_name,
        ) else {
            return AdapterVerifyResult::blocked(
                AdapterStatus::SecurityRefused,
                "x86-elf-v4",
                "V4 requires split v4_spec_file + pinned v4_spec_sha256 + v4_proof_file + theorem_name",
            );
        };
        if spec_path == proof_path {
            return AdapterVerifyResult::blocked(
                AdapterStatus::SecurityRefused,
                "x86-elf-v4",
                "v4_spec_file and v4_proof_file must be strictly distinct files",
            );
        }
        let Ok(spec_bytes) = std::fs::read(spec_path) else {
            return AdapterVerifyResult::blocked(
                AdapterStatus::SecurityRefused,
                "x86-elf-v4",
                "missing v4_spec_file",
            );
        };
        if sha256_hex(&spec_bytes) != expected_spec_sha.to_ascii_lowercase() {
            return AdapterVerifyResult::blocked(
                AdapterStatus::SecurityRefused,
                "x86-elf-v4",
                "v4_spec_file SHA-256 does not match pinned v4_spec_sha256",
            );
        }
        let spec_text = String::from_utf8_lossy(&spec_bytes);
        let Ok(proof_text) = std::fs::read_to_string(proof_path) else {
            return AdapterVerifyResult::blocked(
                AdapterStatus::Failed,
                "x86-elf-v4",
                "missing v4_proof_file",
            );
        };

        let ac_spec = scan_source(
            &spec_text,
            "lean4",
            &spec_path.to_string_lossy(),
            ScanOptions::default(),
        )
        .unwrap();
        let ac_proof = scan_source(
            &proof_text,
            "lean4",
            &proof_path.to_string_lossy(),
            ScanOptions::default(),
        )
        .unwrap();
        if !ac_spec.passed || !ac_proof.passed {
            let msg = ac_spec
                .violations
                .iter()
                .chain(ac_proof.violations.iter())
                .map(|v| format!("[{}] {}", v.rule_id, v.message))
                .collect::<Vec<_>>()
                .join("\n");
            return AdapterVerifyResult::blocked(
                AdapterStatus::AntiCheatBlocked,
                "x86-elf-v4",
                msg,
            );
        }

        let vac = match check_non_vacuous_smt(runner, &ctx.contract, &ctx.limits) {
            Ok(v) if v.satisfiable => v,
            Ok(v) => {
                return AdapterVerifyResult::blocked(
                    AdapterStatus::VacuousSpec,
                    &v.engine,
                    v.reason,
                );
            }
            Err(e) => {
                return AdapterVerifyResult::blocked(AdapterStatus::VacuousSpec, "vacuity", e);
            }
        };

        let (sym_raw_name, sym_arch, sym_vaddr, sym_bytes): (String, BinaryArch, u64, &[u8]) =
            match extract_elf64_x86_symbol(&elf_bytes, &ctx.function_name) {
                Ok(s) => (s.raw_name, BinaryArch::X86_64, s.vaddr, s.bytes),
                Err(_) => match extract_binary_function(&elf_bytes, &ctx.function_name) {
                    Ok(f)
                        if matches!(
                            f.arch,
                            BinaryArch::X86_64 | BinaryArch::Aarch64 | BinaryArch::Riscv64
                        ) =>
                    {
                        (f.raw_name, f.arch, f.addr, f.bytes)
                    }
                    Ok(f) => {
                        return AdapterVerifyResult::blocked(
                            AdapterStatus::SubsetRefused,
                            "x86-elf-v4",
                            format!(
                                "V4 Lean requires x86_64, aarch64, or riscv64 binary (got {} {})",
                                f.format.as_str(),
                                f.arch.as_str()
                            ),
                        );
                    }
                    Err(e) => {
                        return AdapterVerifyResult::blocked(
                            AdapterStatus::Failed,
                            "x86-elf-v4",
                            e.to_string(),
                        );
                    }
                },
            };
        let (lean_pkg, instr_ty, arch_label, lifted) = match sym_arch {
            BinaryArch::X86_64 => (
                "CellProofX86",
                "CellProofX86.Instr",
                "x86-64",
                lift_x86_64_bytes_to_lean(sym_bytes),
            ),
            BinaryArch::Aarch64 => (
                "CellProofArm64",
                "CellProofArm64.Instr",
                "aarch64",
                lift_aarch64_bytes_to_lean(sym_bytes),
            ),
            BinaryArch::Riscv64 => (
                "CellProofRiscv64",
                "CellProofRiscv64.Instr",
                "riscv64",
                lift_riscv64_bytes_to_lean_at(sym_bytes, sym_vaddr),
            ),
            _ => unreachable!(),
        };
        if lifted.is_empty() {
            return AdapterVerifyResult::blocked(
                AdapterStatus::Failed,
                "x86-elf-v4",
                "lifted instruction list is empty",
            );
        }

        let Ok(tmp) = tempfile::tempdir() else {
            return AdapterVerifyResult::blocked(
                AdapterStatus::Failed,
                "x86-elf-v4",
                "tempdir failed",
            );
        };
        let prog_def = format!(
            "def extractedProg : List {instr_ty} := [\n  {}\n]\n",
            lifted.join(",\n  ")
        );
        let driver = tmp.path().join("v4_driver.lean");
        let driver_src = format!(
            "import {lean_pkg}\n{prog_def}\n{spec_text}\n{proof_text}\n#print axioms {theorem_name}\n"
        );
        if std::fs::write(&driver, driver_src).is_err() {
            return AdapterVerifyResult::blocked(
                AdapterStatus::Failed,
                "x86-elf-v4",
                "write driver failed",
            );
        }

        let lean_cmd = if let Some(pkg) = &ctx.x86_lean_pkg_dir {
            CommandSpec::new(
                "lake",
                ["env", "lean", "--trust=0", &driver.to_string_lossy()],
            )
            .with_cwd(pkg.clone())
        } else {
            CommandSpec::new("lean", ["--trust=0", &driver.to_string_lossy()])
        };
        let lean_out = runner.run(&lean_cmd, &ctx.limits);
        let combined = format!("{}\n{}", lean_out.stdout, lean_out.stderr)
            .trim()
            .to_string();
        match lean_out.status {
            RunStatus::ToolUnavailable => {
                return AdapterVerifyResult::blocked(
                    AdapterStatus::ToolUnavailable,
                    "lean4",
                    combined,
                );
            }
            RunStatus::Timeout => {
                return AdapterVerifyResult::blocked(
                    AdapterStatus::Timeout,
                    "x86-elf-v4",
                    combined,
                );
            }
            RunStatus::Success => {}
            _ => {
                return AdapterVerifyResult::blocked(AdapterStatus::Failed, "x86-elf-v4", combined);
            }
        }

        let ax = audit_lean_axioms(
            &lean_out.stdout,
            &[theorem_name.as_str()],
            DEFAULT_ALLOWED_LEAN_AXIOMS,
            "<lean-v4>",
        );
        if !ax.passed {
            return AdapterVerifyResult::blocked(
                AdapterStatus::AntiCheatBlocked,
                "lean4-axiom-auditor",
                ax.violations
                    .iter()
                    .map(|v| format!("[{}] {}", v.rule_id, v.message))
                    .collect::<Vec<_>>()
                    .join("\n"),
            );
        }

        let replay = replay_module(
            runner,
            &driver,
            &ctx.limits,
            ctx.x86_lean_pkg_dir.as_deref(),
        );
        if !replay.ok {
            return AdapterVerifyResult::blocked(
                AdapterStatus::AntiCheatBlocked,
                "leanchecker",
                format!(
                    "leanchecker replay failed ({:?}): {}",
                    replay.status, replay.message
                ),
            );
        }

        AdapterVerifyResult {
            status: AdapterStatus::Proved,
            assurance_level: String::from("V4"),
            obligations: vec![
                ObligationRecord {
                    detail: format!("witness={:?}", vac.witness),
                    elapsed_ms: 1,
                    function: ctx.function_name.clone(),
                    kind: String::from("vacuity_sat"),
                    obligation_id: format!("{}::vacuity_sat", ctx.function_name),
                    solver: vac.engine,
                    status: String::from("Proved"),
                },
                ObligationRecord {
                    detail: format!(
                        "lifted {} {arch_label} instructions from {}",
                        lifted.len(),
                        sym_raw_name
                    ),
                    elapsed_ms: lean_out.elapsed_ms + replay.elapsed_ms,
                    function: ctx.function_name.clone(),
                    kind: String::from("binary_equiv"),
                    obligation_id: format!("{}::{theorem_name}", ctx.function_name),
                    solver: String::from("lean4-trust0+leanchecker"),
                    status: String::from("Proved"),
                },
            ],
            counterexamples: Vec::new(),
            subset_findings: Vec::new(),
            verifier_tool: format!("cellproof-{arch_label}-lean4"),
            verifier_version: String::from("lean4-trust0"),
            artifact_path: Some(ctx.entry_file.to_string_lossy().replace('\\', "/")),
            artifact_sha256: Some(elf_sha),
            raw_output: combined,
            weak_spec_warning: vac.weak_spec_warning,
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn build_minimal_elf64_with_sym(sym_name: &str, machine_code: &[u8]) -> Vec<u8> {
        // Minimal 4-section ELF64 LE (NULL, .text, .symtab, .strtab)
        let mut buf = vec![0u8; 64];
        buf[0..4].copy_from_slice(b"\x7fELF");
        buf[4] = 2; // 64-bit
        buf[5] = 1; // little-endian
        buf[6] = 1; // EV_CURRENT
        buf[16..18].copy_from_slice(&1u16.to_le_bytes()); // ET_REL
        buf[18..20].copy_from_slice(&62u16.to_le_bytes()); // EM_X86_64
        buf[52..54].copy_from_slice(&64u16.to_le_bytes()); // ehsize
        buf[58..60].copy_from_slice(&64u16.to_le_bytes()); // shentsize
        buf[60..62].copy_from_slice(&4u16.to_le_bytes()); // shnum
        buf[62..64].copy_from_slice(&3u16.to_le_bytes()); // shstrndx

        let text_off = buf.len();
        buf.extend_from_slice(machine_code);

        let strtab_off = buf.len();
        let mut strtab = vec![0u8];
        let sym_name_off = strtab.len() as u32;
        strtab.extend_from_slice(sym_name.as_bytes());
        strtab.push(0);
        buf.extend_from_slice(&strtab);

        let symtab_off = buf.len();
        // Symbol 0 (null) + Symbol 1 (target)
        let mut symtab = vec![0u8; 48];
        symtab[24..28].copy_from_slice(&sym_name_off.to_le_bytes());
        symtab[28] = 0x12; // STB_GLOBAL | STT_FUNC
        symtab[30..32].copy_from_slice(&1u16.to_le_bytes()); // .text section index 1
        symtab[32..40].copy_from_slice(&0x1000u64.to_le_bytes()); // st_value
        symtab[40..48].copy_from_slice(&(machine_code.len() as u64).to_le_bytes());
        buf.extend_from_slice(&symtab);

        let shoff = buf.len() as u64;
        buf[40..48].copy_from_slice(&shoff.to_le_bytes());

        let push_shdr =
            |b: &mut Vec<u8>, ty: u32, addr: u64, off: usize, sz: usize, link: u32, ent: u64| {
                let mut h = [0u8; 64];
                h[4..8].copy_from_slice(&ty.to_le_bytes());
                h[16..24].copy_from_slice(&addr.to_le_bytes());
                h[24..32].copy_from_slice(&(off as u64).to_le_bytes());
                h[32..40].copy_from_slice(&(sz as u64).to_le_bytes());
                h[40..44].copy_from_slice(&link.to_le_bytes());
                h[56..64].copy_from_slice(&ent.to_le_bytes());
                b.extend_from_slice(&h);
            };
        push_shdr(&mut buf, 0, 0, 0, 0, 0, 0); // 0: NULL
        push_shdr(&mut buf, 1, 0x1000, text_off, machine_code.len(), 0, 0); // 1: .text
        push_shdr(&mut buf, 2, 0, symtab_off, symtab.len(), 3, 24); // 2: .symtab -> link .strtab (3)
        push_shdr(&mut buf, 3, 0, strtab_off, strtab.len(), 0, 0); // 3: .strtab
        buf
    }

    #[test]
    fn pure_rust_v4_lifts_attenuate_rights_mask_and_fails_closed_on_syscall() {
        // Real x86-64 machine code for `attenuate_rights_mask(rdi, rsi)`:
        //   mov rax, rsi        (48 89 F0)
        //   not rdi             (48 F7 D7)
        //   test rsi, rdi       (48 85 FE)
        //   mov ecx, 0          (B9 00 00 00 00)
        //   cmovne rax, rcx     (48 0F 45 C1)
        //   ret                 (C3)
        let bytes = [
            0x48, 0x89, 0xf0, 0x48, 0xf7, 0xd7, 0x48, 0x85, 0xfe, 0xb9, 0x00, 0x00, 0x00, 0x00,
            0x48, 0x0f, 0x45, 0xc1, 0xc3,
        ];
        let elf = build_minimal_elf64_with_sym("attenuate_rights_mask", &bytes);
        let sym = extract_elf64_x86_symbol(&elf, "attenuate_rights_mask").unwrap();
        let lifted = lift_x86_64_bytes_to_lean(sym.bytes);
        assert_eq!(
            lifted,
            vec![
                ".mov .w64 .rax (.reg .rsi)",
                ".not_ .w64 .rdi",
                ".test .w64 .rsi (.reg .rdi)",
                ".mov .w32 .rcx (.imm 0#64)",
                ".cmov .ne .w64 .rax .rcx",
                ".ret",
            ]
        );

        // Unmodeled opcode `syscall` (0F 05) must fail closed via `.unsupported`
        let bad = lift_x86_64_bytes_to_lean(&[0x0f, 0x05, 0xc3]);
        assert!(bad.iter().any(|s| s.starts_with(".unsupported")));

        // AArch64 `cmp x0, x1; b.le +8; mov x0, x1; ret` lifts cleanly with branch PC target
        let mut arm_bytes = Vec::new();
        arm_bytes.extend_from_slice(&0xeb01_001fu32.to_le_bytes()); // cmp x0, x1 (subs xzr, x0, x1)
        arm_bytes.extend_from_slice(&0x5400_004du32.to_le_bytes()); // b.le +2 insns -> pc 3
        arm_bytes.extend_from_slice(&0xaa01_03e0u32.to_le_bytes()); // mov x0, x1
        arm_bytes.extend_from_slice(&0xd65f_03c0u32.to_le_bytes()); // ret
        let arm_lifted = lift_aarch64_bytes_to_lean(&arm_bytes);
        assert_eq!(
            arm_lifted,
            vec![
                ".cmpReg .w64 .x0 .x1",
                ".bcond .le 3",
                ".mov .w64 .x0 .x1",
                ".ret",
            ]
        );

        // RISC-V 64 (`RV64IM` + 16-bit `RVC`) lifts to `CellProofRiscv64.Instr` with exact branch PC
        //   bltu a0, a1, +6 (to ret at pc 2)  -> 0x00b56363 (4 bytes, off 0)
        //   c.mv a0, a1                       -> 0x852e     (2 bytes, off 4)
        //   c.jr ra (ret)                     -> 0x8082     (2 bytes, off 6)
        let mut rv_bytes = Vec::new();
        rv_bytes.extend_from_slice(&0x00b5_6363u32.to_le_bytes());
        rv_bytes.extend_from_slice(&0x852eu16.to_le_bytes());
        rv_bytes.extend_from_slice(&0x8082u16.to_le_bytes());
        let rv_lifted = lift_riscv64_bytes_to_lean(&rv_bytes);
        assert_eq!(
            rv_lifted,
            vec![".branch .ltu .x10 .x11 2", ".mv .x10 .x11", ".ret"]
        );

        // RISC-V `ecall` (0x00000073) must fail closed via `.unsupported`
        let rv_bad = lift_riscv64_bytes_to_lean(&0x0000_0073u32.to_le_bytes());
        assert!(rv_bad.iter().any(|s| s.starts_with(".unsupported")));
    }

    #[test]
    fn v4_auto_synthesizes_bv_decide_driver_and_proves_v4_with_leanchecker() {
        use crate::runner::{MockRunner, RunOutcome, RunnerLimits};
        use cellproof_core::vacuity_ast::ContractSpec;

        let tmp = tempfile::tempdir().unwrap();
        let elf_path = tmp.path().join("attenuate.elf");
        let bytes = [
            0x48, 0x89, 0xf0, 0x48, 0xf7, 0xd7, 0x48, 0x85, 0xfe, 0xb9, 0x00, 0x00, 0x00, 0x00,
            0x48, 0x0f, 0x45, 0xc1, 0xc3,
        ];
        let elf = build_minimal_elf64_with_sym("attenuate_rights_mask", &bytes);
        std::fs::write(&elf_path, &elf).unwrap();

        let ctx = VerifyRequestContext {
            language: String::from("x86-elf-v4"),
            entry_file: elf_path,
            function_name: String::from("attenuate_rights_mask"),
            contract: ContractSpec {
                function: String::from("attenuate_rights_mask"),
                params: BTreeMap::from([
                    (String::from("parent"), String::from("u64")),
                    (String::from("req"), String::from("u64")),
                ]),
                requires_expr: String::from("parent <= 255 && req <= 255"),
                ensures_expr: String::from(
                    "((req & (~parent)) != 0 ==> result == 0) && ((req & (~parent)) == 0 ==> result == req)",
                ),
            },
            param_order: vec![String::from("parent"), String::from("req")],
            return_type: String::from("u64"),
            strict_spec: true,
            unwind: 16,
            lean_model_path: None,
            theorem_name: None,
            v4_spec_path: None,
            v4_spec_sha256: None,
            v4_proof_path: None,
            v4_auto: true,
            x86_lean_pkg_dir: None,
            binary_artifact: None,
            limits: RunnerLimits::default(),
        };

        // 1. Verify synthesized Lean 4 `bv_decide` driver structure
        let (driver, thm, arch, count) = synthesize_auto_v4_lean_driver(&elf, &ctx).unwrap();
        assert_eq!(thm, "attenuate_rights_mask_v4_auto");
        assert_eq!(arch, "x86-64");
        assert_eq!(count, 6);
        assert!(driver.contains("import Std.Tactic.BVDecide"));
        assert!(driver.contains("import CellProofX86"));
        assert!(driver.contains("CellProofX86.runSysV2 extractedProg"));
        assert!(driver.contains("bv_decide"));
        assert!(driver.contains("#print axioms attenuate_rights_mask_v4_auto"));

        // 2. Full V4 adapter execution with MockRunner simulating clean `lean --trust=0` + `leanchecker`
        //    (vacuity & WeakSpec resolve offline via cellproof-qfbv-cdcl without invoking z3)
        let mock = MockRunner::new(
            ["lean", "leanchecker"],
            vec![
                // z3 vacuity -> ToolUnavailable (falls back to built-in cellproof-qfbv-cdcl)
                RunOutcome {
                    status: RunStatus::ToolUnavailable,
                    stdout: String::new(),
                    stderr: String::new(),
                    elapsed_ms: 0,
                },
                // lean --trust=0 driver -> clean axioms
                RunOutcome {
                    status: RunStatus::Success,
                    stdout: String::from(
                        "'attenuate_rights_mask_v4_auto' depends on axioms: [propext, Lean.ofReduceBool, Lean.trustCompiler, Quot.sound]\n",
                    ),
                    stderr: String::new(),
                    elapsed_ms: 12,
                },
                // lean --trust=0 -o olean driver -> Success
                RunOutcome {
                    status: RunStatus::Success,
                    stdout: String::new(),
                    stderr: String::new(),
                    elapsed_ms: 4,
                },
                // lean --print-libdir
                RunOutcome {
                    status: RunStatus::Success,
                    stdout: String::from("/opt/lean/lib\n"),
                    stderr: String::new(),
                    elapsed_ms: 1,
                },
                // leanchecker -> Success
                RunOutcome {
                    status: RunStatus::Success,
                    stdout: String::new(),
                    stderr: String::new(),
                    elapsed_ms: 3,
                },
            ],
        );

        let res = X86ElfLeanV4Adapter.verify(&mock, &ctx);
        assert_eq!(res.status, AdapterStatus::Proved, "raw={}", res.raw_output);
        assert_eq!(res.assurance_level, "V4");
        assert_eq!(res.verifier_tool, "cellproof-x86-64-lean4-auto");
    }

    fn build_minimal_elf64_arch(e_machine: u16, sym_name: &str, machine_code: &[u8]) -> Vec<u8> {
        let mut buf = build_minimal_elf64_with_sym(sym_name, machine_code);
        buf[18..20].copy_from_slice(&e_machine.to_le_bytes());
        // Mark .text section header (index 1) with SHF_ALLOC | SHF_EXECINSTR (0x6)
        let shoff = read_u64(&buf, 40).unwrap() as usize;
        let text_sh = shoff + 64;
        buf[text_sh + 8..text_sh + 16].copy_from_slice(&6u64.to_le_bytes());
        buf
    }

    #[test]
    fn v4_auto_lifts_extended_arm64_riscv64_and_synthesizes_pair_struct_and_high_arity() {
        use crate::runner::RunnerLimits;
        use cellproof_core::vacuity_ast::ContractSpec;

        // 1. Extended AArch64 ISA lifting: MOVN, MOVK, MVN, BIC, ANDS, TST, MUL, UDIV, SDIV,
        //    LSLV, LSRV, ASRV, LSL imm, LSR imm, ASR imm, CSINC, CSINV, CSNEG, CBZ, CBNZ, RET
        let arm_insns: [u32; 17] = [
            0x9280_0020, // movn x0, #1
            0xf2a0_0040, // movk x0, #2, lsl #16
            0xaa21_03e2, // mvn x2, x1
            0x8a21_0000, // bic x0, x0, x1
            0xea01_0003, // ands x3, x0, x1
            0xea01_001f, // tst x0, x1
            0x9b01_7c00, // mul x0, x0, x1
            0x9ac1_0800, // udiv x0, x0, x1
            0x9ac1_0c00, // sdiv x0, x0, x1
            0x9ac1_2000, // lsl x0, x0, x1
            0x9ac1_2400, // lsr x0, x0, x1
            0x9ac1_2800, // asr x0, x0, x1
            0xd37d_f000, // lsl x0, x0, #3 (UBFM sf=1, immr=61, imms=60)
            0xd342_fc00, // lsr x0, x0, #2 (UBFM sf=1, immr=2, imms=63)
            0x9342_fc00, // asr x0, x0, #2 (SBFM sf=1, immr=2, imms=63)
            0x9a81_0400, // csinc x0, x0, x1, eq
            0xb400_0020, // cbz x0, +1 -> pc 17 (out of bounds unless followed by ret)
        ];
        let mut arm_bytes = Vec::new();
        for w in arm_insns {
            arm_bytes.extend_from_slice(&w.to_le_bytes());
        }
        arm_bytes.extend_from_slice(&0xd65f_03c0u32.to_le_bytes()); // ret at pc 17
        let arm_lifted = lift_aarch64_bytes_to_lean(&arm_bytes);
        assert!(
            !arm_lifted.iter().any(|s| s.contains(".unsupported")),
            "unexpected unsupported in arm_lifted={arm_lifted:?}"
        );
        assert_eq!(arm_lifted[0], ".movn .w64 .x0 1#64");
        assert_eq!(arm_lifted[1], ".movk .w64 .x0 2#64 16");
        assert_eq!(arm_lifted[2], ".mvn .w64 .x2 .x1");
        assert_eq!(arm_lifted[3], ".bicReg .w64 .x0 .x0 .x1");
        assert_eq!(arm_lifted[4], ".andsReg .w64 .x3 .x0 .x1");
        assert_eq!(arm_lifted[5], ".tstReg .w64 .x0 .x1");
        assert_eq!(arm_lifted[6], ".mulReg .w64 .x0 .x0 .x1");
        assert_eq!(arm_lifted[7], ".udivReg .w64 .x0 .x0 .x1");
        assert_eq!(arm_lifted[8], ".sdivReg .w64 .x0 .x0 .x1");
        assert_eq!(arm_lifted[12], ".lslImm .w64 .x0 .x0 3#64");
        assert_eq!(arm_lifted[13], ".lsrImm .w64 .x0 .x0 2#64");
        assert_eq!(arm_lifted[14], ".asrImm .w64 .x0 .x0 2#64");
        assert_eq!(arm_lifted[15], ".csinc .eq .w64 .x0 .x0 .x1");
        assert_eq!(arm_lifted[16], ".cbz .w64 .x0 17");

        // 2. RISC-V AUIPC lifting with base_vaddr
        let mut rv_auipc = Vec::new();
        rv_auipc.extend_from_slice(&0x0000_1517u32.to_le_bytes()); // auipc x10, 0x1000
        rv_auipc.extend_from_slice(&0x0000_8067u32.to_le_bytes()); // ret
        let rv_lifted = lift_riscv64_bytes_to_lean_at(&rv_auipc, 0x4000);
        assert_eq!(rv_lifted, vec![".auipc .x10 20480#64", ".ret"]);

        // 3. 2-register struct parameter + 2-register struct return across SysV, AAPCS64, LP64
        let cap_contract = ContractSpec {
            function: String::from("attenuate_cap"),
            params: BTreeMap::from([
                (
                    String::from("cap"),
                    String::from("{ rights: u64, badge: u64 }"),
                ),
                (String::from("mask"), String::from("u64")),
            ]),
            requires_expr: String::from("cap.rights <= 255 && mask <= 255"),
            ensures_expr: String::from(
                "result.rights == (cap.rights & mask) && result.badge == cap.badge",
            ),
        };
        let mk_ctx = |lang: &str| VerifyRequestContext {
            language: String::from(lang),
            entry_file: std::path::PathBuf::from("dummy.elf"),
            function_name: String::from("attenuate_cap"),
            contract: cap_contract.clone(),
            param_order: vec![String::from("cap"), String::from("mask")],
            return_type: String::from("{ rights: u64, badge: u64 }"),
            strict_spec: true,
            unwind: 16,
            lean_model_path: None,
            theorem_name: None,
            v4_spec_path: None,
            v4_spec_sha256: None,
            v4_proof_path: None,
            v4_auto: true,
            x86_lean_pkg_dir: None,
            binary_artifact: None,
            limits: RunnerLimits::default(),
        };

        // x86_64: mov rax, rdi; and rax, rdx; mov rdx, rsi; ret
        let x86_cap = [0x48, 0x89, 0xf8, 0x48, 0x21, 0xd0, 0x48, 0x89, 0xf2, 0xc3];
        let elf_x86 = build_minimal_elf64_arch(62, "attenuate_cap", &x86_cap);
        let (drv_x86, _, _, _) =
            synthesize_auto_v4_lean_driver(&elf_x86, &mk_ctx("x86-elf-v4")).unwrap();
        assert!(drv_x86.contains("CellProofX86.runSysVPair3 extractedProg"));
        assert!(drv_x86.contains("(cap__rights cap__badge mask : BitVec 64)"));
        assert!(drv_x86.contains("__out.2.1"));
        assert!(drv_x86.contains("__out.2.2"));

        // aarch64: and x0, x0, x2; ret (badge already in x1!)
        let mut arm_cap = Vec::new();
        arm_cap.extend_from_slice(&0x8a02_0000u32.to_le_bytes()); // and x0, x0, x2
        arm_cap.extend_from_slice(&0xd65f_03c0u32.to_le_bytes()); // ret
        let elf_arm = build_minimal_elf64_arch(183, "attenuate_cap", &arm_cap);
        let (drv_arm, _, _, _) =
            synthesize_auto_v4_lean_driver(&elf_arm, &mk_ctx("arm64-v4")).unwrap();
        assert!(drv_arm.contains("CellProofArm64.runAapcsPair3 extractedProg"));

        // riscv64: and a0, a0, a2; ret (badge already in a1!)
        let mut rv_cap = Vec::new();
        rv_cap.extend_from_slice(&0x00c5_7533u32.to_le_bytes()); // and x10, x10, x12
        rv_cap.extend_from_slice(&0x0000_8067u32.to_le_bytes()); // ret
        let elf_rv = build_minimal_elf64_arch(243, "attenuate_cap", &rv_cap);
        let (drv_rv, _, _, _) =
            synthesize_auto_v4_lean_driver(&elf_rv, &mk_ctx("riscv64-elf-v4")).unwrap();
        assert!(drv_rv.contains("CellProofRiscv64.runLp64Pair3 extractedProg"));

        // 4. High arity (5-arg SysV + 6-arg AAPCS6 + bool param) and fail-closed Option<u64>
        let mut ctx5 = mk_ctx("x86-elf-v4");
        ctx5.return_type = String::from("u64");
        ctx5.param_order = vec![
            String::from("a"),
            String::from("b"),
            String::from("c"),
            String::from("d"),
            String::from("flag"),
        ];
        ctx5.contract.params = BTreeMap::from([
            (String::from("a"), String::from("u64")),
            (String::from("b"), String::from("u64")),
            (String::from("c"), String::from("u64")),
            (String::from("d"), String::from("u64")),
            (String::from("flag"), String::from("bool")),
        ]);
        ctx5.contract.requires_expr = String::from("a < 100");
        ctx5.contract.ensures_expr = String::from("flag ==> result == a");
        let (drv5, _, _, _) = synthesize_auto_v4_lean_driver(&elf_x86, &ctx5).unwrap();
        assert!(drv5.contains("CellProofX86.runSysV5 extractedProg"));
        assert!(drv5.contains("((flag == 0#64) || (flag == 1#64))"));
        assert!(drv5.contains("((flag) != 0#64)"));

        let mut ctx6 = ctx5.clone();
        ctx6.language = String::from("arm64-v4");
        ctx6.param_order.push(String::from("e"));
        ctx6.contract
            .params
            .insert(String::from("e"), String::from("u64"));
        let (drv6, _, _, _) = synthesize_auto_v4_lean_driver(&elf_arm, &ctx6).unwrap();
        assert!(drv6.contains("CellProofArm64.runAapcs6 extractedProg"));

        // Option<u64> must fail closed in V4 auto
        let mut ctx_opt = ctx5;
        ctx_opt.return_type = String::from("Option<u64>");
        let opt_err = synthesize_auto_v4_lean_driver(&elf_x86, &ctx_opt).unwrap_err();
        assert!(opt_err.contains("Option/Result"));
    }
}
