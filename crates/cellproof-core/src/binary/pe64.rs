// SPDX-License-Identifier: Apache-2.0 OR MIT
//! PE32+ (Windows x86_64 & AArch64) binary parser, `.cprf` embedder, and `.rdata` extractor.

use alloc::format;
use alloc::string::String;
use alloc::vec::Vec;

use crate::receipt::{unpack_elf_note, NOTE_MAGIC, NOTE_SIZE};

use super::{
    check_banned_name, normalize_symbol_name, read_cstr, read_fixed_cstr, read_u16_le, read_u32_le,
    read_u64_le, BinaryArch, BinaryError, BinaryFormat, BinaryInspection, BinarySymbol, CallingAbi,
    ReadOnlySection, ResolvedIndirectTarget, SecurityHardeningReport,
};

pub(super) fn try_overwrite_pe64_cprf_section(
    base: &[u8],
    note: &[u8; NOTE_SIZE],
) -> Option<Vec<u8>> {
    let (_, _, _, secs) = parse_pe_headers(base)?;
    for s in secs {
        if s.name == ".cprf" || s.name == ".note.cellproof" {
            let start = s.raw_ptr as usize;
            let len = (s.raw_size as usize).min(s.virtual_size.max(s.raw_size) as usize);
            if len >= NOTE_SIZE && start.checked_add(NOTE_SIZE)? <= base.len() {
                let mut out = base.to_vec();
                out[start..start + NOTE_SIZE].copy_from_slice(note);
                return (extract_pe64_cprf_section(&out) == Some(note.as_slice())).then_some(out);
            }
        }
    }
    None
}

struct PeSec {
    name: String,
    virtual_size: u32,
    virtual_addr: u32,
    raw_size: u32,
    raw_ptr: u32,
    characteristics: u32,
}

fn pe_rva_to_offset(secs: &[PeSec], rva: u32) -> Option<(usize, usize)> {
    for (idx, s) in secs.iter().enumerate() {
        let span = s.virtual_size.max(s.raw_size);
        if rva >= s.virtual_addr && rva < s.virtual_addr.saturating_add(span) {
            let delta = (rva - s.virtual_addr) as usize;
            return Some((idx, (s.raw_ptr as usize).checked_add(delta)?));
        }
    }
    None
}

fn parse_pe_headers(data: &[u8]) -> Option<(usize, usize, usize, Vec<PeSec>)> {
    if data.len() < 0x40 || &data[0..2] != b"MZ" {
        return None;
    }
    let pe_off = read_u32_le(data, 0x3c)? as usize;
    if data.get(pe_off..pe_off + 4)? != b"PE\0\0" {
        return None;
    }
    let coff = pe_off + 4;
    let num_secs = read_u16_le(data, coff + 2)? as usize;
    let opt_size = read_u16_le(data, coff + 16)? as usize;
    let opt = coff + 20;
    let sec_base = opt.checked_add(opt_size)?;

    let symtab_off = read_u32_le(data, coff + 8)? as usize;
    let num_syms = read_u32_le(data, coff + 12)? as usize;
    let strtab_off = symtab_off.checked_add(num_syms.checked_mul(18)?)?;
    let coff_strtab = if symtab_off > 0 && strtab_off + 4 <= data.len() {
        let str_len = read_u32_le(data, strtab_off)? as usize;
        data.get(strtab_off..strtab_off.saturating_add(str_len).min(data.len()))
            .unwrap_or(&[])
    } else {
        &[]
    };

    let mut secs = Vec::with_capacity(num_secs.min(128));
    for i in 0..num_secs {
        let h = sec_base.checked_add(i.checked_mul(40)?)?;
        if h + 40 > data.len() {
            break;
        }
        let raw_name = read_fixed_cstr(&data[h..h + 8]);
        let name = if let Some(num_str) = raw_name.strip_prefix('/') {
            num_str
                .parse::<usize>()
                .ok()
                .and_then(|off| read_cstr(coff_strtab, off))
                .unwrap_or(raw_name)
        } else {
            raw_name
        };
        secs.push(PeSec {
            name,
            virtual_size: read_u32_le(data, h + 8)?,
            virtual_addr: read_u32_le(data, h + 12)?,
            raw_size: read_u32_le(data, h + 16)?,
            raw_ptr: read_u32_le(data, h + 20)?,
            characteristics: read_u32_le(data, h + 36)?,
        });
    }
    Some((coff, opt, opt_size, secs))
}

pub(super) fn extract_pe64_cprf_section(data: &[u8]) -> Option<&[u8]> {
    let (_, _, _, secs) = parse_pe_headers(data)?;
    for s in secs {
        if s.name == ".cprf" || s.name == ".note.cellproof" {
            let start = s.raw_ptr as usize;
            let len = (s.raw_size as usize).min(s.virtual_size.max(s.raw_size) as usize);
            if len >= NOTE_SIZE {
                let slice = data.get(start..start + NOTE_SIZE)?;
                if slice[0..4] == NOTE_MAGIC {
                    return Some(slice);
                }
            }
        }
    }
    None
}

pub(super) fn parse_pe64(
    data: &[u8],
    trailer_note: Option<[u8; NOTE_SIZE]>,
) -> Result<BinaryInspection, BinaryError> {
    let (coff, opt, opt_size, secs) = parse_pe_headers(data)
        .ok_or_else(|| BinaryError::new("MalformedPe", "not a valid PE32+ binary"))?;

    let machine = read_u16_le(data, coff).ok_or_else(|| BinaryError::new("MalformedPe", "mach"))?;
    let arch = match machine {
        0x8664 => BinaryArch::X86_64,
        0xaa64 => BinaryArch::Aarch64,
        other => BinaryArch::Unknown(u32::from(other)),
    };
    let abi = match arch {
        BinaryArch::X86_64 => CallingAbi::Win64,
        BinaryArch::Aarch64 => CallingAbi::Aapcs64,
        _ => CallingAbi::Unknown,
    };

    if opt_size < 112 {
        return Err(BinaryError::new(
            "MalformedPe",
            "PE optional header too small for PE32+",
        ));
    }
    let opt_magic =
        read_u16_le(data, opt).ok_or_else(|| BinaryError::new("MalformedPe", "opt_magic"))?;
    if opt_magic != 0x020b {
        return Err(BinaryError::new(
            "MalformedPe",
            format!("expected PE32+ magic 0x20b, got {opt_magic:#x}"),
        ));
    }

    let entry_rva = read_u32_le(data, opt + 16).unwrap_or(0);
    let image_base = read_u64_le(data, opt + 24).unwrap_or(0);
    let dll_chars = read_u16_le(data, opt + 70).unwrap_or(0);
    let num_rva = read_u32_le(data, opt + 108).unwrap_or(0) as usize;

    let mut symbols: Vec<BinarySymbol> = Vec::new();
    let mut banned_imports: Vec<String> = Vec::new();

    // 1. Parse PE Export Directory (DataDirectory[0])
    if num_rva >= 1 && opt_size >= 120 {
        let export_rva = read_u32_le(data, opt + 112).unwrap_or(0);
        let export_sz = read_u32_le(data, opt + 116).unwrap_or(0);
        if export_rva > 0 && export_sz >= 40 {
            if let Some((_, exp_off)) = pe_rva_to_offset(&secs, export_rva) {
                let num_names = read_u32_le(data, exp_off + 24).unwrap_or(0) as usize;
                let funcs_rva = read_u32_le(data, exp_off + 28).unwrap_or(0);
                let names_rva = read_u32_le(data, exp_off + 32).unwrap_or(0);
                let ords_rva = read_u32_le(data, exp_off + 36).unwrap_or(0);
                if let (Some((_, funcs_off)), Some((_, names_off)), Some((_, ords_off))) = (
                    pe_rva_to_offset(&secs, funcs_rva),
                    pe_rva_to_offset(&secs, names_rva),
                    pe_rva_to_offset(&secs, ords_rva),
                ) {
                    for i in 0..num_names.min(4096) {
                        let Some(name_rva) = read_u32_le(data, names_off + i * 4) else {
                            break;
                        };
                        let Some(ord) = read_u16_le(data, ords_off + i * 2) else {
                            break;
                        };
                        let Some(fn_rva) = read_u32_le(data, funcs_off + (ord as usize) * 4) else {
                            break;
                        };
                        let Some((_, name_off)) = pe_rva_to_offset(&secs, name_rva) else {
                            continue;
                        };
                        let Some(raw_name) = read_cstr(data, name_off) else {
                            continue;
                        };
                        if let Some((sec_idx, file_offset)) = pe_rva_to_offset(&secs, fn_rva) {
                            let is_exec = (secs[sec_idx].characteristics & 0x2000_0000) != 0;
                            let normalized_name = normalize_symbol_name(&raw_name);
                            if !symbols
                                .iter()
                                .any(|s| s.raw_name == raw_name && s.file_offset == file_offset)
                            {
                                symbols.push(BinarySymbol {
                                    raw_name,
                                    normalized_name,
                                    addr: image_base.saturating_add(u64::from(fn_rva)),
                                    file_offset,
                                    size: 0,
                                    is_executable: is_exec,
                                });
                            }
                        }
                    }
                }
            }
        }
    }

    // 1b. Parse PE Import Directory (DataDirectory[1], IMAGE_IMPORT_DESCRIPTOR) for banned imports
    if num_rva >= 2 && opt_size >= 128 {
        let import_rva = read_u32_le(data, opt + 120).unwrap_or(0);
        if import_rva > 0 {
            if let Some((_, mut desc_off)) = pe_rva_to_offset(&secs, import_rva) {
                for _ in 0..256 {
                    if desc_off + 20 > data.len() {
                        break;
                    }
                    let orig_first_thunk = read_u32_le(data, desc_off).unwrap_or(0);
                    let name_rva = read_u32_le(data, desc_off + 12).unwrap_or(0);
                    let first_thunk = read_u32_le(data, desc_off + 16).unwrap_or(0);
                    if orig_first_thunk == 0 && name_rva == 0 && first_thunk == 0 {
                        break;
                    }
                    let lookup_rva = if orig_first_thunk != 0 {
                        orig_first_thunk
                    } else {
                        first_thunk
                    };
                    if let Some((_, thunk_off)) = pe_rva_to_offset(&secs, lookup_rva) {
                        for slot in 0..4096usize {
                            let Some(entry_off) = thunk_off.checked_add(slot.saturating_mul(8))
                            else {
                                break;
                            };
                            let Some(thunk) = read_u64_le(data, entry_off) else {
                                break;
                            };
                            if thunk == 0 {
                                break;
                            }
                            if (thunk & (1u64 << 63)) == 0 {
                                let hint_name_rva = (thunk as u32).saturating_add(2);
                                if let Some((_, nm_off)) = pe_rva_to_offset(&secs, hint_name_rva) {
                                    if let Some(imp_name) = read_cstr(data, nm_off) {
                                        if !imp_name.is_empty() {
                                            check_banned_name(&imp_name, &mut banned_imports);
                                        }
                                    }
                                }
                            }
                        }
                    }
                    desc_off = desc_off.saturating_add(20);
                }
            }
        }
    }

    // 2. Parse COFF Symbol Table (emitted by `zig cc` / MinGW)
    let symtab_off = read_u32_le(data, coff + 8).unwrap_or(0) as usize;
    let num_syms = read_u32_le(data, coff + 12).unwrap_or(0) as usize;
    if symtab_off > 0 && num_syms > 0 {
        let strtab_off = symtab_off.saturating_add(num_syms.saturating_mul(18));
        let coff_strtab = if strtab_off + 4 <= data.len() {
            let len = read_u32_le(data, strtab_off).unwrap_or(0) as usize;
            data.get(strtab_off..strtab_off.saturating_add(len).min(data.len()))
                .unwrap_or(&[])
        } else {
            &[]
        };
        let mut idx = 0usize;
        while idx < num_syms {
            let e = symtab_off.saturating_add(idx.saturating_mul(18));
            if e + 18 > data.len() {
                break;
            }
            let zeroes = read_u32_le(data, e).unwrap_or(0);
            let raw_name = if zeroes == 0 {
                let str_off = read_u32_le(data, e + 4).unwrap_or(0) as usize;
                read_cstr(coff_strtab, str_off).unwrap_or_default()
            } else {
                read_fixed_cstr(&data[e..e + 8])
            };
            let value = read_u32_le(data, e + 8).unwrap_or(0) as usize;
            let sec_num = read_u16_le(data, e + 12).unwrap_or(0) as i16;
            let aux_count = data[e + 17] as usize;
            idx += 1 + aux_count;

            if raw_name.is_empty() {
                continue;
            }
            if sec_num == 0 {
                check_banned_name(&raw_name, &mut banned_imports);
                continue;
            }
            if sec_num > 0 {
                if let Some(sec) = secs.get((sec_num - 1) as usize) {
                    let file_offset = (sec.raw_ptr as usize).saturating_add(value);
                    let is_exec = (sec.characteristics & 0x2000_0000) != 0;
                    if file_offset < data.len()
                        && !symbols
                            .iter()
                            .any(|s| s.raw_name == raw_name && s.file_offset == file_offset)
                    {
                        let normalized_name = normalize_symbol_name(&raw_name);
                        symbols.push(BinarySymbol {
                            raw_name,
                            normalized_name,
                            addr: image_base
                                .saturating_add(u64::from(sec.virtual_addr))
                                .saturating_add(value as u64),
                            file_offset,
                            size: 0,
                            is_executable: is_exec,
                        });
                    }
                }
            }
        }
    }

    // Compute PE function sizes within their section raw bounds
    infer_pe_symbol_sizes(&mut symbols, &secs, data, arch);

    let note_bytes = trailer_note.or_else(|| {
        extract_pe64_cprf_section(data).map(|s| {
            let mut arr = [0u8; NOTE_SIZE];
            arr.copy_from_slice(s);
            arr
        })
    });
    let proof_note = note_bytes.and_then(|n| unpack_elf_note(&n).ok());

    Ok(BinaryInspection {
        format: BinaryFormat::Pe64,
        arch,
        abi,
        entry_point: image_base.saturating_add(u64::from(entry_rva)),
        sections: secs.into_iter().map(|s| s.name).collect(),
        symbols,
        hardening: SecurityHardeningReport {
            nx_or_dep: (dll_chars & 0x0100) != 0,
            pie_or_aslr: (dll_chars & 0x0040) != 0,
            relro_or_cfg: (dll_chars & 0x4000) != 0 || (dll_chars & 0x0020) != 0,
            banned_imports,
        },
        proof_note,
    })
}

fn infer_pe_symbol_sizes(
    symbols: &mut [BinarySymbol],
    secs: &[PeSec],
    data: &[u8],
    arch: BinaryArch,
) {
    let exec_offsets: Vec<usize> = {
        let mut v: Vec<usize> = symbols
            .iter()
            .filter(|s| s.is_executable)
            .map(|s| s.file_offset)
            .collect();
        v.sort_unstable();
        v.dedup();
        v
    };
    for sym in symbols.iter_mut() {
        if !sym.is_executable || sym.size > 0 {
            continue;
        }
        let sec_end = secs
            .iter()
            .find(|s| {
                let start = s.raw_ptr as usize;
                let span = (s.virtual_size.min(s.raw_size)) as usize;
                let end = start.saturating_add(if span > 0 { span } else { s.raw_size as usize });
                sym.file_offset >= start && sym.file_offset < end
            })
            .map_or(data.len(), |s| {
                let span = if s.virtual_size > 0 && s.virtual_size <= s.raw_size {
                    s.virtual_size as usize
                } else {
                    s.raw_size as usize
                };
                (s.raw_ptr as usize).saturating_add(span).min(data.len())
            });
        let next = exec_offsets
            .iter()
            .copied()
            .find(|&o| o > sym.file_offset && o <= sec_end)
            .unwrap_or(sec_end);
        let mut sz = next.saturating_sub(sym.file_offset);
        // Trim trailing x86-64 INT3 (`0xCC`) padding emitted by MSVC/LLVM/Zig PE linkers
        if arch == BinaryArch::X86_64 {
            while sz > 1 && data.get(sym.file_offset + sz - 1) == Some(&0xcc) {
                sz -= 1;
            }
        }
        sym.size = sz;
    }
}

pub(super) fn extract_pe64_readonly_sections<'a>(
    slice: &'a [u8],
) -> Option<Vec<ReadOnlySection<'a>>> {
    let mut out = Vec::new();
    // PE32+
    if let Some((_, opt, opt_size, secs)) = parse_pe_headers(slice) {
        let image_base = if opt_size >= 32 {
            read_u64_le(slice, opt + 24).unwrap_or(0)
        } else {
            0
        };
        for s in secs {
            let readable = (s.characteristics & 0x4000_0000) != 0;
            let writable = (s.characteristics & 0x8000_0000) != 0;
            if readable && !writable {
                let start = s.raw_ptr as usize;
                let len = (s.raw_size as usize).min(s.virtual_size.max(s.raw_size) as usize);
                if len > 0 {
                    if let Some(end) = start.checked_add(len) {
                        if let Some(bytes) = slice.get(start..end) {
                            out.push(ReadOnlySection {
                                name: s.name,
                                vaddr: image_base.wrapping_add(u64::from(s.virtual_addr)),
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

/// Resolve a PE32+ Import Address Table (`FirstThunk`) slot at virtual address `iat_vaddr`
/// to its imported function symbol name in pure `no_std`.
pub(super) fn resolve_pe64_iat_target(
    data: &[u8],
    iat_vaddr: u64,
) -> Option<ResolvedIndirectTarget> {
    let (_, opt, opt_size, secs) = parse_pe_headers(data)?;
    if opt_size < 128 {
        return None;
    }
    let image_base = read_u64_le(data, opt + 24)?;
    let num_rva = read_u32_le(data, opt + 108)? as usize;
    if num_rva < 2 {
        return None;
    }
    let import_rva = read_u32_le(data, opt + 120)?;
    if import_rva == 0 {
        return None;
    }
    let (_, mut desc_off) = pe_rva_to_offset(&secs, import_rva)?;
    for _ in 0..256 {
        if desc_off + 20 > data.len() {
            break;
        }
        let orig_first_thunk = read_u32_le(data, desc_off)?;
        let name_rva = read_u32_le(data, desc_off + 12)?;
        let first_thunk = read_u32_le(data, desc_off + 16)?;
        if orig_first_thunk == 0 && name_rva == 0 && first_thunk == 0 {
            break;
        }
        if first_thunk != 0 {
            let lookup_rva = if orig_first_thunk != 0 {
                orig_first_thunk
            } else {
                first_thunk
            };
            if let Some((_, thunk_off)) = pe_rva_to_offset(&secs, lookup_rva) {
                for slot in 0..4096usize {
                    let slot_vaddr = image_base
                        .checked_add(u64::from(first_thunk))?
                        .checked_add((slot as u64).checked_mul(8)?)?;
                    let entry_off = thunk_off.checked_add(slot.checked_mul(8)?)?;
                    let thunk = read_u64_le(data, entry_off)?;
                    if thunk == 0 {
                        break;
                    }
                    if slot_vaddr == iat_vaddr {
                        if (thunk & (1u64 << 63)) == 0 {
                            let hint_name_rva = (thunk as u32).checked_add(2)?;
                            let (_, nm_off) = pe_rva_to_offset(&secs, hint_name_rva)?;
                            let imp_name = read_cstr(data, nm_off)?;
                            if !imp_name.is_empty() {
                                return Some(ResolvedIndirectTarget::ExternalSymbol {
                                    name: normalize_symbol_name(&imp_name),
                                });
                            }
                        }
                        return None;
                    }
                }
            }
        }
        desc_off = desc_off.checked_add(20)?;
    }
    None
}
