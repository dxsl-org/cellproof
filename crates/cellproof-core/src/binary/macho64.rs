// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Mach-O 64 & Universal/Fat Mach-O (macOS x86_64 & ARM64) parser, all-slice hardening inspector,
//! `__cellproof` embedder, and read-only section extractor.

use alloc::format;
use alloc::string::String;
use alloc::vec::Vec;

use crate::receipt::{unpack_elf_note, NOTE_MAGIC, NOTE_SIZE};

use super::{
    check_banned_name, normalize_symbol_name, read_cstr, read_fixed_cstr, read_u32_be, read_u32_le,
    read_u64_le, BinaryArch, BinaryError, BinaryFormat, BinaryInspection, BinarySymbol, CallingAbi,
    ReadOnlySection, SecurityHardeningReport,
};

pub(super) fn try_overwrite_macho64_cprf_section(
    base: &[u8],
    note: &[u8; NOTE_SIZE],
) -> Option<Vec<u8>> {
    if base.len() < 32 || base[0..4] != [0xcf, 0xfa, 0xed, 0xfe] {
        return None;
    }
    let ncmds = read_u32_le(base, 16)? as usize;
    let mut off = 32usize;
    for _ in 0..ncmds.min(1024) {
        if off + 8 > base.len() {
            break;
        }
        let cmd = read_u32_le(base, off)?;
        let cmdsize = read_u32_le(base, off + 4)? as usize;
        if cmdsize < 8 || off + cmdsize > base.len() {
            break;
        }
        if cmd == 0x19 && cmdsize >= 72 {
            let nsects = read_u32_le(base, off + 64)? as usize;
            let mut s_off = off + 72;
            for _ in 0..nsects.min(256) {
                if s_off + 80 > off + cmdsize {
                    break;
                }
                let sectname = read_fixed_cstr(&base[s_off..s_off + 16]);
                if sectname == "__cellproof" {
                    let size = read_u64_le(base, s_off + 40)? as usize;
                    let foff = read_u32_le(base, s_off + 48)? as usize;
                    if size >= NOTE_SIZE && foff.checked_add(NOTE_SIZE)? <= base.len() {
                        let mut out = base.to_vec();
                        out[foff..foff + NOTE_SIZE].copy_from_slice(note);
                        return (extract_macho64_cprf_section(&out) == Some(note.as_slice()))
                            .then_some(out);
                    }
                }
                s_off += 80;
            }
        }
        off += cmdsize;
    }
    None
}

fn iter_fat_macho64_slices(data: &[u8]) -> Result<Vec<(BinaryArch, &[u8])>, BinaryError> {
    if data.len() < 8 || data[0..4] != [0xca, 0xfe, 0xba, 0xbe] {
        return Err(BinaryError::new(
            "MalformedMachO",
            "not a Fat Mach-O binary",
        ));
    }
    let nfat = read_u32_be(data, 4)
        .ok_or_else(|| BinaryError::new("MalformedMachO", "missing Fat Mach-O nfat_arch"))?
        as usize;
    if nfat == 0 || nfat > 16 {
        return Err(BinaryError::new(
            "MalformedMachO",
            format!("invalid Fat Mach-O slice count {nfat} (expected 1..=16)"),
        ));
    }
    let header_end = 8usize
        .checked_add(nfat.saturating_mul(20))
        .ok_or_else(|| BinaryError::new("MalformedMachO", "Fat Mach-O header overflow"))?;
    if header_end > data.len() {
        return Err(BinaryError::new(
            "MalformedMachO",
            "truncated Fat Mach-O arch table",
        ));
    }
    let mut slices: Vec<(BinaryArch, &[u8])> = Vec::with_capacity(nfat);
    let mut ranges: Vec<(usize, usize)> = Vec::with_capacity(nfat);
    for i in 0..nfat {
        let entry = 8 + i * 20;
        let off = read_u32_be(data, entry + 8)
            .ok_or_else(|| BinaryError::new("MalformedMachO", "fat slice offset"))?
            as usize;
        let sz = read_u32_be(data, entry + 12)
            .ok_or_else(|| BinaryError::new("MalformedMachO", "fat slice size"))?
            as usize;
        let end = off
            .checked_add(sz)
            .ok_or_else(|| BinaryError::new("MalformedMachO", "fat slice offset overflow"))?;
        if off < header_end || sz < 32 || end > data.len() {
            return Err(BinaryError::new(
                "MalformedMachO",
                format!("Fat Mach-O slice {i} out of bounds"),
            ));
        }
        if ranges.iter().any(|&(s, e)| off < e && s < end) {
            return Err(BinaryError::new(
                "MalformedMachO",
                "overlapping slices in Fat Mach-O container",
            ));
        }
        ranges.push((off, end));
        let slice = &data[off..end];
        if slice[0..4] != [0xcf, 0xfa, 0xed, 0xfe] {
            return Err(BinaryError::new(
                "MalformedMachO",
                format!("Fat Mach-O slice {i} is not 64-bit LE Mach-O"),
            ));
        }
        let cputype = read_u32_le(slice, 4).unwrap_or(0);
        let arch = match cputype {
            0x0100_0007 => BinaryArch::X86_64,
            0x0100_000c => BinaryArch::Aarch64,
            other => BinaryArch::Unknown(other),
        };
        slices.push((arch, slice));
    }
    Ok(slices)
}

pub(super) fn select_macho_slice(
    data: &[u8],
    preferred_arch: Option<BinaryArch>,
) -> Result<&[u8], BinaryError> {
    if data.len() >= 32 && data[0..4] == [0xcf, 0xfa, 0xed, 0xfe] {
        return Ok(data);
    }
    if data.len() >= 8 && data[0..4] == [0xca, 0xfe, 0xba, 0xbe] {
        let slices = iter_fat_macho64_slices(data)?;
        if let Some(want) = preferred_arch {
            return slices
                .into_iter()
                .find(|(a, _)| *a == want)
                .map(|(_, s)| s)
                .ok_or_else(|| {
                    BinaryError::new(
                        "TargetArchMissingInFatBinary",
                        format!(
                            "Fat Mach-O container does not contain requested architecture '{}'",
                            want.as_str()
                        ),
                    )
                });
        }
        return Ok(slices[0].1);
    }
    Err(BinaryError::new("MalformedMachO", "not a Mach-O 64 binary"))
}

pub(super) fn extract_macho64_cprf_section(data: &[u8]) -> Option<&[u8]> {
    if data.len() < 32 || data[0..4] != [0xcf, 0xfa, 0xed, 0xfe] {
        return None;
    }
    let slice = data;
    let ncmds = read_u32_le(slice, 16)? as usize;
    let mut off = 32usize;
    for _ in 0..ncmds.min(1024) {
        if off + 8 > slice.len() {
            break;
        }
        let cmd = read_u32_le(slice, off)?;
        let cmdsize = read_u32_le(slice, off + 4)? as usize;
        if cmdsize < 8 || off + cmdsize > slice.len() {
            break;
        }
        if cmd == 0x19 && cmdsize >= 72 {
            // LC_SEGMENT_64
            let nsects = read_u32_le(slice, off + 64)? as usize;
            let mut s_off = off + 72;
            for _ in 0..nsects.min(256) {
                if s_off + 80 > off + cmdsize {
                    break;
                }
                let sectname = read_fixed_cstr(&slice[s_off..s_off + 16]);
                if sectname == "__cellproof" {
                    let size = read_u64_le(slice, s_off + 40)? as usize;
                    let foff = read_u32_le(slice, s_off + 48)? as usize;
                    if size >= NOTE_SIZE {
                        let bytes = slice.get(foff..foff + NOTE_SIZE)?;
                        if bytes[0..4] == NOTE_MAGIC {
                            return Some(bytes);
                        }
                    }
                }
                s_off += 80;
            }
        }
        off += cmdsize;
    }
    None
}

fn parse_single_macho64_slice(
    slice: &[u8],
    trailer_note: Option<[u8; NOTE_SIZE]>,
) -> Result<BinaryInspection, BinaryError> {
    if slice.len() < 32 || slice[0..4] != [0xcf, 0xfa, 0xed, 0xfe] {
        return Err(BinaryError::new("MalformedMachO", "not a Mach-O 64 slice"));
    }
    let cputype = read_u32_le(slice, 4).unwrap_or(0);
    let filetype = read_u32_le(slice, 12).unwrap_or(0);
    let ncmds = read_u32_le(slice, 16).unwrap_or(0) as usize;
    let flags = read_u32_le(slice, 24).unwrap_or(0);

    let arch = match cputype {
        0x0100_0007 => BinaryArch::X86_64,
        0x0100_000c => BinaryArch::Aarch64,
        other => BinaryArch::Unknown(other),
    };
    let abi = match arch {
        BinaryArch::X86_64 => CallingAbi::SysVAmd64,
        BinaryArch::Aarch64 => CallingAbi::Aapcs64,
        _ => CallingAbi::Unknown,
    };

    struct MachSec {
        name: String,
        addr: u64,
        size: usize,
        offset: usize,
        is_exec: bool,
    }
    let mut secs: Vec<MachSec> = Vec::new();
    let mut has_data_const = false;
    let mut entry_point = 0u64;
    let mut symtab_cmd: Option<(usize, usize, usize, usize)> = None;

    let mut off = 32usize;
    for _ in 0..ncmds.min(2048) {
        if off + 8 > slice.len() {
            break;
        }
        let cmd = read_u32_le(slice, off).unwrap_or(0);
        let cmdsize = read_u32_le(slice, off + 4).unwrap_or(0) as usize;
        if cmdsize < 8 || off + cmdsize > slice.len() {
            break;
        }
        match cmd {
            0x19 if cmdsize >= 72 => {
                // LC_SEGMENT_64
                let segname = read_fixed_cstr(&slice[off + 8..off + 24]);
                if segname == "__DATA_CONST" {
                    has_data_const = true;
                }
                let nsects = read_u32_le(slice, off + 64).unwrap_or(0) as usize;
                let mut s_off = off + 72;
                for _ in 0..nsects.min(512) {
                    if s_off + 80 > off + cmdsize {
                        break;
                    }
                    let sectname = read_fixed_cstr(&slice[s_off..s_off + 16]);
                    let sec_seg = read_fixed_cstr(&slice[s_off + 16..s_off + 32]);
                    let addr = read_u64_le(slice, s_off + 32).unwrap_or(0);
                    let size = read_u64_le(slice, s_off + 40).unwrap_or(0) as usize;
                    let foff = read_u32_le(slice, s_off + 48).unwrap_or(0) as usize;
                    let sflags = read_u32_le(slice, s_off + 64).unwrap_or(0);
                    let is_exec = sectname == "__text" || (sflags & 0x8000_0000) != 0;
                    secs.push(MachSec {
                        name: format!("{sec_seg},{sectname}"),
                        addr,
                        size,
                        offset: foff,
                        is_exec,
                    });
                    s_off += 80;
                }
            }
            0x02 if cmdsize >= 24 => {
                // LC_SYMTAB
                let symoff = read_u32_le(slice, off + 8).unwrap_or(0) as usize;
                let nsyms = read_u32_le(slice, off + 12).unwrap_or(0) as usize;
                let stroff = read_u32_le(slice, off + 16).unwrap_or(0) as usize;
                let strsize = read_u32_le(slice, off + 20).unwrap_or(0) as usize;
                symtab_cmd = Some((symoff, nsyms, stroff, strsize));
            }
            0x8000_0028 if cmdsize >= 16 => {
                // LC_MAIN
                entry_point = read_u64_le(slice, off + 8).unwrap_or(0);
            }
            _ => {}
        }
        off += cmdsize;
    }

    let mut symbols: Vec<BinarySymbol> = Vec::new();
    let mut banned_imports: Vec<String> = Vec::new();
    if let Some((symoff, nsyms, stroff, strsize)) = symtab_cmd {
        let strtab = slice
            .get(stroff..stroff.saturating_add(strsize).min(slice.len()))
            .unwrap_or(&[]);
        for i in 0..nsyms.min(16384) {
            let e = symoff.saturating_add(i.saturating_mul(16));
            if e + 16 > slice.len() {
                break;
            }
            let n_strx = read_u32_le(slice, e).unwrap_or(0) as usize;
            let n_type = slice[e + 4];
            let n_sect = slice[e + 5] as usize;
            let n_value = read_u64_le(slice, e + 8).unwrap_or(0);
            let Some(raw_name) = read_cstr(strtab, n_strx) else {
                continue;
            };
            if raw_name.is_empty() {
                continue;
            }
            // Skip STAB debug symbols
            if (n_type & 0xe0) != 0 {
                continue;
            }
            if n_sect == 0 {
                check_banned_name(&raw_name, &mut banned_imports);
                continue;
            }
            if let Some(sec) = secs.get(n_sect - 1) {
                let Some(rel) = n_value.checked_sub(sec.addr) else {
                    continue;
                };
                let file_offset = sec.offset.saturating_add(rel as usize);
                if file_offset < slice.len() {
                    let normalized_name = normalize_symbol_name(&raw_name);
                    symbols.push(BinarySymbol {
                        raw_name,
                        normalized_name,
                        addr: n_value,
                        file_offset,
                        size: 0,
                        is_executable: sec.is_exec,
                    });
                }
            }
        }
    }

    // Infer symbol sizes bounded by each Mach-O section
    for idx in 0..symbols.len() {
        if !symbols[idx].is_executable || symbols[idx].size > 0 {
            continue;
        }
        let off_i = symbols[idx].file_offset;
        let sec_end = secs
            .iter()
            .find(|s| off_i >= s.offset && off_i < s.offset.saturating_add(s.size))
            .map_or(slice.len(), |s| {
                s.offset.saturating_add(s.size).min(slice.len())
            });
        let next_off = symbols
            .iter()
            .filter(|o| o.is_executable && o.file_offset > off_i && o.file_offset <= sec_end)
            .map(|o| o.file_offset)
            .min()
            .unwrap_or(sec_end);
        symbols[idx].size = next_off.saturating_sub(off_i);
    }

    let note_bytes = trailer_note.or_else(|| {
        extract_macho64_cprf_section(slice).map(|s| {
            let mut arr = [0u8; NOTE_SIZE];
            arr.copy_from_slice(s);
            arr
        })
    });
    let proof_note = note_bytes.and_then(|n| unpack_elf_note(&n).ok());

    Ok(BinaryInspection {
        format: BinaryFormat::MachO64,
        arch,
        abi,
        entry_point,
        sections: secs.into_iter().map(|s| s.name).collect(),
        symbols,
        hardening: SecurityHardeningReport {
            nx_or_dep: (flags & 0x0002_0000) == 0, // MH_ALLOW_STACK_EXECUTION absent
            pie_or_aslr: (flags & 0x0020_0000) != 0 || filetype == 6 || filetype == 1,
            relro_or_cfg: has_data_const || (flags & 0x1) != 0,
            banned_imports,
        },
        proof_note,
    })
}

pub(super) fn parse_macho64(
    data: &[u8],
    preferred_arch: Option<BinaryArch>,
    trailer_note: Option<[u8; NOTE_SIZE]>,
) -> Result<BinaryInspection, BinaryError> {
    if data.len() >= 32 && data[0..4] == [0xcf, 0xfa, 0xed, 0xfe] {
        return parse_single_macho64_slice(data, trailer_note);
    }
    let slices = iter_fat_macho64_slices(data)?;
    let mut parsed: Vec<BinaryInspection> = Vec::with_capacity(slices.len());
    for (_, sl) in &slices {
        parsed.push(parse_single_macho64_slice(sl, trailer_note)?);
    }
    let selected_idx = if let Some(want) = preferred_arch {
        parsed.iter().position(|i| i.arch == want).ok_or_else(|| {
            BinaryError::new(
                "TargetArchMissingInFatBinary",
                format!(
                    "Fat Mach-O container does not contain requested architecture '{}'",
                    want.as_str()
                ),
            )
        })?
    } else {
        0
    };

    // Security hardening across a Fat/Universal binary MUST hold on EVERY slice
    // (logical intersection of protections, union of banned unsafe imports).
    let nx_or_dep = parsed.iter().all(|i| i.hardening.nx_or_dep);
    let pie_or_aslr = parsed.iter().all(|i| i.hardening.pie_or_aslr);
    let relro_or_cfg = parsed.iter().all(|i| i.hardening.relro_or_cfg);
    let mut banned_imports: Vec<String> = Vec::new();
    for insp in &parsed {
        for sym in &insp.hardening.banned_imports {
            if !banned_imports.contains(sym) {
                banned_imports.push(sym.clone());
            }
        }
    }

    let mut chosen = parsed.swap_remove(selected_idx);
    chosen.hardening = SecurityHardeningReport {
        nx_or_dep,
        pie_or_aslr,
        relro_or_cfg,
        banned_imports,
    };
    Ok(chosen)
}

pub(super) fn extract_macho64_readonly_sections<'a>(
    slice: &'a [u8],
) -> Option<Vec<ReadOnlySection<'a>>> {
    let mut out = Vec::new();
    // Mach-O 64 LE
    if slice.len() >= 32 && slice[0..4] == [0xcf, 0xfa, 0xed, 0xfe] {
        let ncmds = read_u32_le(slice, 16).unwrap_or(0) as usize;
        let mut off = 32usize;
        for _ in 0..ncmds.min(1024) {
            if off + 8 > slice.len() {
                break;
            }
            let cmd = read_u32_le(slice, off).unwrap_or(0);
            let cmdsize = read_u32_le(slice, off + 4).unwrap_or(0) as usize;
            if cmdsize < 8 || off + cmdsize > slice.len() {
                break;
            }
            if cmd == 0x19 && cmdsize >= 72 {
                let segname = read_fixed_cstr(&slice[off + 8..off + 24]);
                let initprot = read_u32_le(slice, off + 60).unwrap_or(0);
                let is_ro_seg =
                    segname == "__TEXT" || segname == "__DATA_CONST" || (initprot & 2) == 0;
                if is_ro_seg {
                    let nsects = read_u32_le(slice, off + 64).unwrap_or(0) as usize;
                    let mut s_off = off + 72;
                    for _ in 0..nsects.min(256) {
                        if s_off + 80 > off + cmdsize {
                            break;
                        }
                        let sectname = read_fixed_cstr(&slice[s_off..s_off + 16]);
                        let addr = read_u64_le(slice, s_off + 32).unwrap_or(0);
                        let size = read_u64_le(slice, s_off + 40).unwrap_or(0) as usize;
                        let foff = read_u32_le(slice, s_off + 48).unwrap_or(0) as usize;
                        if size > 0 {
                            if let Some(end) = foff.checked_add(size) {
                                if let Some(bytes) = slice.get(foff..end) {
                                    out.push(ReadOnlySection {
                                        name: format!("{segname},{sectname}"),
                                        vaddr: addr,
                                        bytes,
                                    });
                                }
                            }
                        }
                        s_off += 80;
                    }
                }
            }
            off += cmdsize;
        }
        return Some(out);
    }

    None
}
