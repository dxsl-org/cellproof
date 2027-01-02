// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Pure Safe-Rust tri-architecture machine-code lifters (`x86_64`, `aarch64`, `riscv64` RV64IMAC)
//! targeting Lean 4 `CellProofX86`, `CellProofArm64`, and `CellProofRiscv64` ISA models.

use std::collections::BTreeMap;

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
    let end = off.checked_add(2)?;
    Some(u16::from_le_bytes(buf.get(off..end)?.try_into().ok()?))
}
fn read_u32(buf: &[u8], off: usize) -> Option<u32> {
    let end = off.checked_add(4)?;
    Some(u32::from_le_bytes(buf.get(off..end)?.try_into().ok()?))
}
pub(super) fn read_u64(buf: &[u8], off: usize) -> Option<u64> {
    let end = off.checked_add(8)?;
    Some(u64::from_le_bytes(buf.get(off..end)?.try_into().ok()?))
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
            } else if set_flags && !is_sub && rd == 31 {
                out.push(format!(
                    ".cmnImm {w_str} {} {imm12}#64",
                    ARM64_REG_NAMES[rn]
                ));
            } else {
                let op = match (is_sub, set_flags) {
                    (true, true) => ".subsImm",
                    (true, false) => ".subImm",
                    (false, true) => ".addsImm",
                    (false, false) => ".addImm",
                };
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
            } else if set_flags && !is_sub && rd == 31 {
                out.push(format!(
                    ".cmnReg {w_str} {} {}",
                    ARM64_REG_NAMES[rn], ARM64_REG_NAMES[rm]
                ));
            } else {
                let op = match (is_sub, set_flags) {
                    (true, true) => ".subsReg",
                    (true, false) => ".subReg",
                    (false, true) => ".addsReg",
                    (false, false) => ".addReg",
                };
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
    if bits == 0 {
        return 0;
    }
    if bits >= 64 {
        return i64::from(val);
    }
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
