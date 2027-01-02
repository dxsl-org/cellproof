// SPDX-License-Identifier: Apache-2.0 OR MIT
//! ELF64 (x86_64, AArch64, RISC-V 64) binary parser, `.note.cellproof` embedder, and `.rodata` extractor.

use alloc::string::String;
use alloc::vec::Vec;

use crate::receipt::{extract_elf64_proof_note, unpack_elf_note, NOTE_SIZE};

use super::{
    check_banned_name, normalize_symbol_name, read_cstr, read_u16_le, read_u32_le, read_u64_le,
    BinaryArch, BinaryError, BinaryFormat, BinaryInspection, BinarySymbol, CallingAbi,
    ReadOnlySection, ResolvedIndirectTarget, SecurityHardeningReport,
};

pub(super) fn try_embed_elf64_note_section(base: &[u8], note: &[u8; NOTE_SIZE]) -> Option<Vec<u8>> {
    if base.len() < 64 || &base[0..4] != b"\x7fELF" || base[4] != 2 || base[5] != 1 {
        return None;
    }
    let shoff = read_u64_le(base, 40)? as usize;
    let shentsize = read_u16_le(base, 58)? as usize;
    let shnum = read_u16_le(base, 60)? as usize;
    let shstrndx = read_u16_le(base, 62)? as usize;
    if shoff == 0 || shentsize != 64 || shnum == 0 || shstrndx >= shnum {
        return None;
    }
    let sh_table_end = shoff.checked_add(shnum.checked_mul(64)?)?;
    if sh_table_end > base.len() {
        return None;
    }

    let str_hdr = shoff + shstrndx * 64;
    let str_off = read_u64_le(base, str_hdr + 24)? as usize;
    let str_sz = read_u64_le(base, str_hdr + 32)? as usize;
    let strtab = base.get(str_off..str_off.checked_add(str_sz)?)?;

    // Check if `.note.cellproof` already exists with exact 64B size -> overwrite in place
    for idx in 0..shnum {
        let h = shoff + idx * 64;
        let name_off = read_u32_le(base, h)? as usize;
        if name_off < strtab.len() {
            let end = strtab[name_off..]
                .iter()
                .position(|&b| b == 0)
                .map_or(strtab.len(), |p| name_off + p);
            if &strtab[name_off..end] == b".note.cellproof" {
                let sec_off = read_u64_le(base, h + 24)? as usize;
                let sec_sz = read_u64_le(base, h + 32)? as usize;
                if sec_sz == NOTE_SIZE && sec_off.checked_add(NOTE_SIZE)? <= base.len() {
                    let mut out = base.to_vec();
                    out[sec_off..sec_off + NOTE_SIZE].copy_from_slice(note);
                    return (extract_elf64_proof_note(&out) == Some(note.as_slice()))
                        .then_some(out);
                }
            }
        }
    }

    if shnum >= usize::from(u16::MAX) - 1 {
        return None;
    }

    // Append strictly at EOF so existing PT_LOAD / dynamic offsets stay 100% untouched:
    //   [original bytes][8B-aligned new .shstrtab][4B-aligned 64B .note.cellproof][new section header table]
    let mut out = Vec::with_capacity(base.len() + str_sz + 32 + NOTE_SIZE + (shnum + 1) * 64);
    out.extend_from_slice(base);
    while out.len() % 8 != 0 {
        out.push(0);
    }
    let new_shstr_off = out.len();
    out.extend_from_slice(strtab);
    if !strtab.ends_with(&[0]) {
        out.push(0);
    }
    let note_name_off = (out.len() - new_shstr_off) as u32;
    out.extend_from_slice(b".note.cellproof\0");
    let new_shstr_sz = out.len() - new_shstr_off;

    while out.len() % 4 != 0 {
        out.push(0);
    }
    let note_sec_off = out.len();
    out.extend_from_slice(note);

    while out.len() % 8 != 0 {
        out.push(0);
    }
    let new_shoff = out.len();
    // Copy original section headers, updating the `.shstrtab` entry
    let orig_sh_table = &base[shoff..sh_table_end];
    out.extend_from_slice(orig_sh_table);
    let updated_str_hdr = new_shoff + shstrndx * 64;
    out[updated_str_hdr + 24..updated_str_hdr + 32]
        .copy_from_slice(&(new_shstr_off as u64).to_le_bytes());
    out[updated_str_hdr + 32..updated_str_hdr + 40]
        .copy_from_slice(&(new_shstr_sz as u64).to_le_bytes());

    // Append new `.note.cellproof` section header (`SHT_NOTE = 7`)
    let mut note_sh = [0u8; 64];
    note_sh[0..4].copy_from_slice(&note_name_off.to_le_bytes());
    note_sh[4..8].copy_from_slice(&7u32.to_le_bytes()); // SHT_NOTE
    note_sh[24..32].copy_from_slice(&(note_sec_off as u64).to_le_bytes());
    note_sh[32..40].copy_from_slice(&(NOTE_SIZE as u64).to_le_bytes());
    note_sh[48..56].copy_from_slice(&4u64.to_le_bytes()); // sh_addralign
    out.extend_from_slice(&note_sh);

    // Update ELF64 header `e_shoff` and `e_shnum`
    out[40..48].copy_from_slice(&(new_shoff as u64).to_le_bytes());
    out[60..62].copy_from_slice(&((shnum + 1) as u16).to_le_bytes());

    (extract_elf64_proof_note(&out) == Some(note.as_slice())).then_some(out)
}

pub(super) fn parse_elf64(
    data: &[u8],
    trailer_note: Option<[u8; NOTE_SIZE]>,
) -> Result<BinaryInspection, BinaryError> {
    if data.len() < 64 || &data[0..4] != b"\x7fELF" || data[4] != 2 || data[5] != 1 {
        return Err(BinaryError::new("MalformedElf", "not an ELF64 LE binary"));
    }
    let e_type = read_u16_le(data, 0x10).ok_or_else(|| BinaryError::new("MalformedElf", "hdr"))?;
    let e_machine =
        read_u16_le(data, 0x12).ok_or_else(|| BinaryError::new("MalformedElf", "machine"))?;
    let e_entry =
        read_u64_le(data, 0x18).ok_or_else(|| BinaryError::new("MalformedElf", "entry"))?;
    let e_phoff =
        read_u64_le(data, 0x20).ok_or_else(|| BinaryError::new("MalformedElf", "phoff"))? as usize;
    let e_shoff =
        read_u64_le(data, 0x28).ok_or_else(|| BinaryError::new("MalformedElf", "shoff"))? as usize;
    let e_phentsize =
        read_u16_le(data, 0x36).ok_or_else(|| BinaryError::new("MalformedElf", "phent"))? as usize;
    let e_phnum =
        read_u16_le(data, 0x38).ok_or_else(|| BinaryError::new("MalformedElf", "phnum"))? as usize;
    let e_shentsize =
        read_u16_le(data, 0x3a).ok_or_else(|| BinaryError::new("MalformedElf", "shent"))? as usize;
    let e_shnum =
        read_u16_le(data, 0x3c).ok_or_else(|| BinaryError::new("MalformedElf", "shnum"))? as usize;
    let e_shstrndx = read_u16_le(data, 0x3e)
        .ok_or_else(|| BinaryError::new("MalformedElf", "shstrndx"))? as usize;

    let arch = match e_machine {
        62 => BinaryArch::X86_64,
        183 => BinaryArch::Aarch64,
        243 => BinaryArch::Riscv64,
        other => BinaryArch::Unknown(u32::from(other)),
    };
    let abi = match arch {
        BinaryArch::X86_64 => CallingAbi::SysVAmd64,
        BinaryArch::Aarch64 => CallingAbi::Aapcs64,
        BinaryArch::Riscv64 => CallingAbi::Riscv64Lp64,
        BinaryArch::Unknown(_) => CallingAbi::Unknown,
    };

    // Program headers: NX (`PT_GNU_STACK`) and RELRO (`PT_GNU_RELRO`)
    let mut nx_stack = true;
    let mut has_relro = false;
    if e_phoff > 0 && e_phentsize >= 56 {
        for idx in 0..e_phnum {
            let Some(ph) = e_phoff.checked_add(idx.saturating_mul(e_phentsize)) else {
                break;
            };
            let Some(p_type) = read_u32_le(data, ph) else {
                break;
            };
            let Some(p_flags) = read_u32_le(data, ph + 4) else {
                break;
            };
            if p_type == 0x6474_e551 {
                // PT_GNU_STACK: PF_X (1) must be clear
                nx_stack = (p_flags & 1) == 0;
            } else if p_type == 0x6474_e552 {
                // PT_GNU_RELRO
                has_relro = true;
            }
        }
    }

    struct ElfSec {
        sh_name: usize,
        sh_type: u32,
        sh_flags: u64,
        sh_addr: u64,
        sh_offset: usize,
        sh_size: usize,
        sh_link: u32,
        sh_entsize: usize,
    }
    let mut secs = Vec::new();
    if e_shoff > 0 && e_shentsize >= 64 && e_shnum > 0 {
        for idx in 0..e_shnum {
            let Some(h) = e_shoff.checked_add(idx.saturating_mul(e_shentsize)) else {
                break;
            };
            if h + 64 > data.len() {
                break;
            }
            secs.push(ElfSec {
                sh_name: read_u32_le(data, h).unwrap_or(0) as usize,
                sh_type: read_u32_le(data, h + 4).unwrap_or(0),
                sh_flags: read_u64_le(data, h + 8).unwrap_or(0),
                sh_addr: read_u64_le(data, h + 16).unwrap_or(0),
                sh_offset: read_u64_le(data, h + 24).unwrap_or(0) as usize,
                sh_size: read_u64_le(data, h + 32).unwrap_or(0) as usize,
                sh_link: read_u32_le(data, h + 40).unwrap_or(0),
                sh_entsize: read_u64_le(data, h + 56).unwrap_or(0) as usize,
            });
        }
    }

    let shstrtab: &[u8] = secs
        .get(e_shstrndx)
        .and_then(|s| data.get(s.sh_offset..s.sh_offset.saturating_add(s.sh_size)))
        .unwrap_or(&[]);

    let mut section_names = Vec::new();
    for s in &secs {
        if let Some(name) = read_cstr(shstrtab, s.sh_name) {
            if !name.is_empty() {
                section_names.push(name);
            }
        }
    }

    let mut symbols: Vec<BinarySymbol> = Vec::new();
    let mut banned_imports: Vec<String> = Vec::new();
    for sec in &secs {
        if sec.sh_type != 2 && sec.sh_type != 11 {
            continue;
        }
        let Some(str_sec) = secs.get(sec.sh_link as usize) else {
            continue;
        };
        let Some(strtab) =
            data.get(str_sec.sh_offset..str_sec.sh_offset.saturating_add(str_sec.sh_size))
        else {
            continue;
        };
        let entsize = sec.sh_entsize.max(24);
        let count = sec.sh_size / entsize;
        for i in 0..count {
            let e = sec.sh_offset.saturating_add(i.saturating_mul(entsize));
            if e + 24 > data.len() {
                break;
            }
            let st_name = read_u32_le(data, e).unwrap_or(0) as usize;
            let st_shndx = read_u16_le(data, e + 6).unwrap_or(0) as usize;
            let st_value = read_u64_le(data, e + 8).unwrap_or(0);
            let st_size = read_u64_le(data, e + 16).unwrap_or(0) as usize;
            if st_name == 0 || st_name >= strtab.len() {
                continue;
            }
            let Some(raw_name) = read_cstr(strtab, st_name) else {
                continue;
            };
            if raw_name.is_empty() {
                continue;
            }
            if st_shndx == 0 {
                // Undefined imported symbol
                check_banned_name(&raw_name, &mut banned_imports);
                continue;
            }
            let Some(target_sec) = secs.get(st_shndx) else {
                continue;
            };
            let is_exec = (target_sec.sh_flags & 0x4) != 0;
            let Some(rel_off) = st_value.checked_sub(target_sec.sh_addr) else {
                continue;
            };
            let file_offset = target_sec.sh_offset.saturating_add(rel_off as usize);
            if file_offset > data.len() {
                continue;
            }
            let normalized_name = normalize_symbol_name(&raw_name);
            if !symbols
                .iter()
                .any(|s| s.raw_name == raw_name && s.file_offset == file_offset)
            {
                symbols.push(BinarySymbol {
                    raw_name,
                    normalized_name,
                    addr: st_value,
                    file_offset,
                    size: st_size,
                    is_executable: is_exec,
                });
            }
        }
    }

    // Infer size for zero-sized executable symbols (common in hand-written asm or minimal stubs)
    infer_missing_symbol_sizes(&mut symbols, data.len(), arch);

    let note_bytes = trailer_note.or_else(|| {
        extract_elf64_proof_note(data).map(|s| {
            let mut arr = [0u8; NOTE_SIZE];
            arr.copy_from_slice(s);
            arr
        })
    });
    let proof_note = note_bytes.and_then(|n| unpack_elf_note(&n).ok());

    Ok(BinaryInspection {
        format: BinaryFormat::Elf64,
        arch,
        abi,
        entry_point: e_entry,
        sections: section_names,
        symbols,
        hardening: SecurityHardeningReport {
            nx_or_dep: nx_stack,
            pie_or_aslr: e_type == 3 || e_type == 1, // ET_DYN or ET_REL
            relro_or_cfg: has_relro,
            banned_imports,
        },
        proof_note,
    })
}

fn infer_missing_symbol_sizes(symbols: &mut [BinarySymbol], file_len: usize, arch: BinaryArch) {
    let mut exec_offsets: Vec<usize> = symbols
        .iter()
        .filter(|s| s.is_executable)
        .map(|s| s.file_offset)
        .collect();
    exec_offsets.sort_unstable();
    exec_offsets.dedup();

    for sym in symbols.iter_mut() {
        if sym.is_executable && sym.size == 0 {
            let next = exec_offsets
                .iter()
                .copied()
                .find(|&o| o > sym.file_offset)
                .unwrap_or(file_len);
            let mut sz = next.saturating_sub(sym.file_offset);
            if arch == BinaryArch::Aarch64 {
                sz &= !3usize;
            } else if arch == BinaryArch::Riscv64 {
                sz &= !1usize;
            }
            sym.size = sz;
        }
    }
}

pub(super) fn extract_elf64_readonly_sections<'a>(
    slice: &'a [u8],
) -> Option<Vec<ReadOnlySection<'a>>> {
    let mut out = Vec::new();
    // ELF64 LE
    if slice.len() >= 64 && &slice[0..4] == b"\x7fELF" && slice[4] == 2 && slice[5] == 1 {
        let e_shoff = read_u64_le(slice, 0x28).unwrap_or(0) as usize;
        let e_shentsize = read_u16_le(slice, 0x3a).unwrap_or(0) as usize;
        let e_shnum = read_u16_le(slice, 0x3c).unwrap_or(0) as usize;
        let e_shstrndx = read_u16_le(slice, 0x3e).unwrap_or(0) as usize;
        if e_shoff > 0 && e_shentsize >= 64 && e_shnum > 0 {
            let shstrtab: &[u8] = if e_shstrndx < e_shnum {
                let sh = e_shoff.saturating_add(e_shstrndx.saturating_mul(e_shentsize));
                if sh + 64 <= slice.len() {
                    let off = read_u64_le(slice, sh + 24).unwrap_or(0) as usize;
                    let sz = read_u64_le(slice, sh + 32).unwrap_or(0) as usize;
                    slice.get(off..off.saturating_add(sz)).unwrap_or(&[])
                } else {
                    &[]
                }
            } else {
                &[]
            };
            for idx in 0..e_shnum {
                let Some(h) = e_shoff.checked_add(idx.saturating_mul(e_shentsize)) else {
                    break;
                };
                if h + 64 > slice.len() {
                    break;
                }
                let sh_name = read_u32_le(slice, h).unwrap_or(0) as usize;
                let sh_type = read_u32_le(slice, h + 4).unwrap_or(0);
                let sh_flags = read_u64_le(slice, h + 8).unwrap_or(0);
                let sh_addr = read_u64_le(slice, h + 16).unwrap_or(0);
                let sh_offset = read_u64_le(slice, h + 24).unwrap_or(0) as usize;
                let sh_size = read_u64_le(slice, h + 32).unwrap_or(0) as usize;
                // SHT_PROGBITS (1), SHF_ALLOC (0x2), !SHF_WRITE (0x1)
                if sh_type == 1 && (sh_flags & 0x2) != 0 && (sh_flags & 0x1) == 0 && sh_size > 0 {
                    if let Some(end) = sh_offset.checked_add(sh_size) {
                        if let Some(bytes) = slice.get(sh_offset..end) {
                            let name = read_cstr(shstrtab, sh_name).unwrap_or_default();
                            out.push(ReadOnlySection {
                                name,
                                vaddr: sh_addr,
                                bytes,
                            });
                        }
                    }
                }
            }
        }
        return Some(out);
    }

    None
}

/// Fail closed if an ELF64 relocatable object (`ET_REL`, `e_type == 1`) contains any unapplied
/// `SHT_RELA` / `SHT_REL` relocation targeting the byte range of symbol `sym_file_offset..+sym_size`.
pub(super) fn check_elf64_symbol_relocations(
    data: &[u8],
    sym_file_offset: usize,
    sym_size: usize,
) -> Result<(), BinaryError> {
    if data.len() < 64 || &data[0..4] != b"\x7fELF" || data[4] != 2 || data[5] != 1 {
        return Ok(());
    }
    let e_type = read_u16_le(data, 0x10).unwrap_or(0);
    if e_type != 1 {
        return Ok(()); // Only ET_REL has unapplied link-time relocations in .text
    }
    let e_shoff = read_u64_le(data, 0x28).unwrap_or(0) as usize;
    let e_shentsize = read_u16_le(data, 0x3a).unwrap_or(0) as usize;
    let e_shnum = read_u16_le(data, 0x3c).unwrap_or(0) as usize;
    if e_shoff == 0 || e_shentsize < 64 || e_shnum == 0 {
        return Ok(());
    }
    // Locate which section contains `sym_file_offset`
    let mut target_shndx: Option<u32> = None;
    let mut target_sec_off = 0usize;
    for idx in 0..e_shnum {
        let Some(h) = e_shoff.checked_add(idx.saturating_mul(e_shentsize)) else {
            break;
        };
        if h + 64 > data.len() {
            break;
        }
        let sh_type = read_u32_le(data, h + 4).unwrap_or(0);
        let sh_flags = read_u64_le(data, h + 8).unwrap_or(0);
        let sh_offset = read_u64_le(data, h + 24).unwrap_or(0) as usize;
        let sh_size = read_u64_le(data, h + 32).unwrap_or(0) as usize;
        if sh_type == 1
            && (sh_flags & 0x4) != 0
            && sym_file_offset >= sh_offset
            && sym_file_offset.saturating_add(sym_size) <= sh_offset.saturating_add(sh_size)
        {
            target_shndx = Some(idx as u32);
            target_sec_off = sh_offset;
            break;
        }
    }
    let Some(shndx) = target_shndx else {
        return Ok(());
    };
    let rel_start = (sym_file_offset - target_sec_off) as u64;
    let rel_end = rel_start.saturating_add(sym_size as u64);

    for idx in 0..e_shnum {
        let Some(h) = e_shoff.checked_add(idx.saturating_mul(e_shentsize)) else {
            break;
        };
        if h + 64 > data.len() {
            break;
        }
        let sh_type = read_u32_le(data, h + 4).unwrap_or(0);
        if sh_type != 4 && sh_type != 9 {
            continue; // SHT_RELA (4) or SHT_REL (9)
        }
        let sh_info = read_u32_le(data, h + 44).unwrap_or(0);
        if sh_info != shndx {
            continue;
        }
        let sh_offset = read_u64_le(data, h + 24).unwrap_or(0) as usize;
        let sh_size = read_u64_le(data, h + 32).unwrap_or(0) as usize;
        let entsize =
            read_u64_le(data, h + 56).unwrap_or(if sh_type == 4 { 24 } else { 16 }) as usize;
        if entsize < 16 || sh_size == 0 {
            continue;
        }
        let count = sh_size / entsize;
        for r in 0..count {
            let Some(off) = sh_offset.checked_add(r.saturating_mul(entsize)) else {
                break;
            };
            let Some(r_offset) = read_u64_le(data, off) else {
                break;
            };
            if r_offset >= rel_start && r_offset < rel_end {
                return Err(BinaryError::new(
                    "UnrelocatedObject",
                    "ET_REL object symbol contains unapplied relocations; link final binary before verification",
                ));
            }
        }
    }
    Ok(())
}

/// Resolve an ELF64 GOT / PLT relocation slot at virtual address `got_vaddr` by scanning
/// `SHT_RELA` (`.rela.dyn` / `.rela.plt`) entries in pure `no_std`.
pub(super) fn resolve_elf64_got_target(
    data: &[u8],
    got_vaddr: u64,
) -> Option<ResolvedIndirectTarget> {
    if data.len() < 64 || &data[0..4] != b"\x7fELF" || data[4] != 2 || data[5] != 1 {
        return None;
    }
    let e_shoff = read_u64_le(data, 0x28)? as usize;
    let e_shentsize = read_u16_le(data, 0x3a)? as usize;
    let e_shnum = read_u16_le(data, 0x3c)? as usize;
    if e_shoff == 0 || e_shentsize < 64 || e_shnum == 0 {
        return None;
    }

    let lookup_sym_name_at = |target_addr: u64| -> Option<String> {
        for idx in 0..e_shnum {
            let h = e_shoff.checked_add(idx.checked_mul(e_shentsize)?)?;
            if h + 64 > data.len() {
                break;
            }
            let sh_type = read_u32_le(data, h + 4)?;
            if sh_type != 2 && sh_type != 11 {
                continue;
            }
            let sh_offset = read_u64_le(data, h + 24)? as usize;
            let sh_size = read_u64_le(data, h + 32)? as usize;
            let sh_link = read_u32_le(data, h + 40)? as usize;
            let entsize = (read_u64_le(data, h + 56)? as usize).max(24);
            let str_h = e_shoff.checked_add(sh_link.checked_mul(e_shentsize)?)?;
            if str_h + 64 > data.len() {
                continue;
            }
            let str_off = read_u64_le(data, str_h + 24)? as usize;
            let str_sz = read_u64_le(data, str_h + 32)? as usize;
            let strtab = data.get(str_off..str_off.checked_add(str_sz)?)?;
            let count = sh_size / entsize;
            for i in 0..count {
                let e = sh_offset.checked_add(i.checked_mul(entsize)?)?;
                if e + 24 > data.len() {
                    break;
                }
                let st_shndx = read_u16_le(data, e + 6)?;
                let st_value = read_u64_le(data, e + 8)?;
                if st_shndx != 0 && st_value == target_addr {
                    let st_name = read_u32_le(data, e)? as usize;
                    if let Some(raw) = read_cstr(strtab, st_name) {
                        if !raw.is_empty() {
                            return Some(normalize_symbol_name(&raw));
                        }
                    }
                }
            }
        }
        None
    };

    for idx in 0..e_shnum {
        let h = e_shoff.checked_add(idx.checked_mul(e_shentsize)?)?;
        if h + 64 > data.len() {
            break;
        }
        let sh_type = read_u32_le(data, h + 4)?;
        if sh_type != 4 {
            continue; // SHT_RELA
        }
        let sh_offset = read_u64_le(data, h + 24)? as usize;
        let sh_size = read_u64_le(data, h + 32)? as usize;
        let sh_link = read_u32_le(data, h + 40)? as usize;
        let entsize = (read_u64_le(data, h + 56)? as usize).max(24);
        let count = sh_size / entsize;
        for r in 0..count {
            let off = sh_offset.checked_add(r.checked_mul(entsize)?)?;
            if off + 24 > data.len() {
                break;
            }
            let r_offset = read_u64_le(data, off)?;
            if r_offset != got_vaddr {
                continue;
            }
            let r_info = read_u64_le(data, off + 8)?;
            let r_addend = read_u64_le(data, off + 16)?;
            let r_type = (r_info & 0xffff_ffff) as u32;
            let sym_idx = (r_info >> 32) as usize;
            // R_X86_64_RELATIVE (8), R_AARCH64_RELATIVE (1027), R_RISCV_RELATIVE (3)
            if matches!(r_type, 8 | 1027 | 3) {
                if r_addend != 0 {
                    let name = lookup_sym_name_at(r_addend);
                    return Some(ResolvedIndirectTarget::InternalAddr {
                        addr: r_addend,
                        name,
                    });
                }
                return None;
            }
            // Symbol-indexed relocations: GLOB_DAT / JUMP_SLOT / ABS64 across x86_64/arm64/riscv64
            if matches!(r_type, 1 | 6 | 7 | 257 | 1025 | 1026 | 2 | 5) && sym_idx > 0 {
                let sym_h = e_shoff.checked_add(sh_link.checked_mul(e_shentsize)?)?;
                if sym_h + 64 > data.len() {
                    return None;
                }
                let sym_off = read_u64_le(data, sym_h + 24)? as usize;
                let sym_entsz = (read_u64_le(data, sym_h + 56)? as usize).max(24);
                let sym_str_link = read_u32_le(data, sym_h + 40)? as usize;
                let str_h = e_shoff.checked_add(sym_str_link.checked_mul(e_shentsize)?)?;
                if str_h + 64 > data.len() {
                    return None;
                }
                let str_off = read_u64_le(data, str_h + 24)? as usize;
                let str_sz = read_u64_le(data, str_h + 32)? as usize;
                let strtab = data.get(str_off..str_off.checked_add(str_sz)?)?;
                let e = sym_off.checked_add(sym_idx.checked_mul(sym_entsz)?)?;
                if e + 24 > data.len() {
                    return None;
                }
                let st_name = read_u32_le(data, e)? as usize;
                let st_shndx = read_u16_le(data, e + 6)?;
                let st_value = read_u64_le(data, e + 8)?;
                let norm = read_cstr(strtab, st_name)
                    .filter(|s| !s.is_empty())
                    .map(|raw| normalize_symbol_name(&raw));
                if st_shndx != 0 && st_value != 0 {
                    return Some(ResolvedIndirectTarget::InternalAddr {
                        addr: st_value.wrapping_add(r_addend),
                        name: norm,
                    });
                }
                if let Some(name) = norm {
                    return Some(ResolvedIndirectTarget::ExternalSymbol { name });
                }
            }
        }
    }
    None
}
