// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Pure Safe-Rust (`#![no_std]` + `alloc`, `#![forbid(unsafe_code)]`, 0 external deps)
//! DWARF v2/v3/v4/v5 `.debug_line` / `__debug_line` address-to-source-line resolver.

use alloc::format;
use alloc::string::String;
use alloc::vec::Vec;

const MAX_DWARF_CUS: usize = 4096;
const MAX_DWARF_STEPS: usize = 500_000;

/// Resolved source file, 1-based line number, and column for a binary machine-code address.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DwarfLineLocation {
    pub file: String,
    pub line: u32,
    pub column: u32,
}

struct Cursor<'a> {
    data: &'a [u8],
    pos: usize,
}

impl<'a> Cursor<'a> {
    fn new(data: &'a [u8]) -> Self {
        Self { data, pos: 0 }
    }

    fn remaining(&self) -> usize {
        self.data.len().saturating_sub(self.pos)
    }

    fn read_u8(&mut self) -> Option<u8> {
        let b = *self.data.get(self.pos)?;
        self.pos += 1;
        Some(b)
    }

    fn read_u16(&mut self) -> Option<u16> {
        let end = self.pos.checked_add(2)?;
        let sl = self.data.get(self.pos..end)?;
        self.pos = end;
        Some(u16::from_le_bytes([sl[0], sl[1]]))
    }

    fn read_u32(&mut self) -> Option<u32> {
        let end = self.pos.checked_add(4)?;
        let sl = self.data.get(self.pos..end)?;
        self.pos = end;
        Some(u32::from_le_bytes([sl[0], sl[1], sl[2], sl[3]]))
    }

    fn read_u64(&mut self) -> Option<u64> {
        let end = self.pos.checked_add(8)?;
        let sl = self.data.get(self.pos..end)?;
        self.pos = end;
        Some(u64::from_le_bytes([
            sl[0], sl[1], sl[2], sl[3], sl[4], sl[5], sl[6], sl[7],
        ]))
    }

    fn read_bytes(&mut self, len: usize) -> Option<&'a [u8]> {
        let end = self.pos.checked_add(len)?;
        let sl = self.data.get(self.pos..end)?;
        self.pos = end;
        Some(sl)
    }

    fn read_uleb128(&mut self) -> Option<u64> {
        let mut res = 0u64;
        let mut shift = 0u32;
        for _ in 0..10 {
            let b = self.read_u8()?;
            let low = u64::from(b & 0x7f);
            if shift < 64 {
                res |= low.wrapping_shl(shift);
            }
            if (b & 0x80) == 0 {
                return Some(res);
            }
            shift += 7;
        }
        None
    }

    fn read_sleb128(&mut self) -> Option<i64> {
        let mut res = 0i64;
        let mut shift = 0u32;
        for _ in 0..10 {
            let b = self.read_u8()?;
            let low = i64::from(b & 0x7f);
            if shift < 64 {
                res |= low.wrapping_shl(shift);
            }
            shift += 7;
            if (b & 0x80) == 0 {
                if shift < 64 && (b & 0x40) != 0 {
                    res |= !0i64 << shift;
                }
                return Some(res);
            }
        }
        None
    }

    fn read_cstr(&mut self) -> Option<&'a str> {
        let start = self.pos;
        while self.pos < self.data.len() {
            if self.data[self.pos] == 0 {
                let s = core::str::from_utf8(&self.data[start..self.pos]).unwrap_or("");
                self.pos += 1;
                return Some(s);
            }
            self.pos += 1;
        }
        None
    }
}

fn read_cstr_at(buf: &[u8], off: usize) -> Option<String> {
    if off >= buf.len() {
        return None;
    }
    let tail = &buf[off..];
    let end = tail.iter().position(|&b| b == 0).unwrap_or(tail.len());
    Some(String::from(
        core::str::from_utf8(&tail[..end]).unwrap_or("<non-utf8>"),
    ))
}

fn read_form_value(
    cur: &mut Cursor<'_>,
    form: u64,
    offset_size: usize,
    debug_line_str: Option<&[u8]>,
    debug_str: Option<&[u8]>,
) -> Option<(Option<String>, Option<u64>)> {
    match form {
        // DW_FORM_string
        0x08 => Some((Some(String::from(cur.read_cstr()?)), None)),
        // DW_FORM_data1 / DW_FORM_strx1 / DW_FORM_addrx1
        0x0b | 0x25 | 0x29 => Some((None, Some(u64::from(cur.read_u8()?)))),
        // DW_FORM_data2 / DW_FORM_strx2 / DW_FORM_addrx2
        0x05 | 0x26 | 0x2a => Some((None, Some(u64::from(cur.read_u16()?)))),
        // DW_FORM_data4 / DW_FORM_strx4 / DW_FORM_addrx4
        0x06 | 0x28 | 0x2c => Some((None, Some(u64::from(cur.read_u32()?)))),
        // DW_FORM_data8
        0x07 => Some((None, Some(cur.read_u64()?))),
        // DW_FORM_data16 (e.g. MD5 digest in DWARF v5)
        0x1e => {
            cur.read_bytes(16)?;
            Some((None, None))
        }
        // DW_FORM_udata / DW_FORM_strx / DW_FORM_addrx
        0x0f | 0x1a | 0x1b => Some((None, Some(cur.read_uleb128()?))),
        // DW_FORM_sdata
        0x0d => Some((None, Some(cur.read_sleb128()? as u64))),
        // DW_FORM_strp
        0x0e => {
            let off = if offset_size == 8 {
                usize::try_from(cur.read_u64()?).ok()?
            } else {
                cur.read_u32()? as usize
            };
            let s = debug_str
                .and_then(|sec| read_cstr_at(sec, off))
                .unwrap_or_else(|| String::from("<unknown>"));
            Some((Some(s), Some(off as u64)))
        }
        // DW_FORM_line_strp
        0x1f => {
            let off = if offset_size == 8 {
                usize::try_from(cur.read_u64()?).ok()?
            } else {
                cur.read_u32()? as usize
            };
            let s = debug_line_str
                .and_then(|sec| read_cstr_at(sec, off))
                .unwrap_or_else(|| String::from("<unknown>"));
            Some((Some(s), Some(off as u64)))
        }
        // DW_FORM_block1
        0x0a => {
            let n = usize::from(cur.read_u8()?);
            cur.read_bytes(n)?;
            Some((None, None))
        }
        // DW_FORM_block2
        0x03 => {
            let n = usize::from(cur.read_u16()?);
            cur.read_bytes(n)?;
            Some((None, None))
        }
        // DW_FORM_block4
        0x04 => {
            let n = cur.read_u32()? as usize;
            cur.read_bytes(n)?;
            Some((None, None))
        }
        // DW_FORM_block
        0x09 => {
            let n = usize::try_from(cur.read_uleb128()?).ok()?;
            cur.read_bytes(n)?;
            Some((None, None))
        }
        // DW_FORM_flag
        0x0c => Some((None, Some(u64::from(cur.read_u8()?)))),
        // DW_FORM_flag_present
        0x19 => Some((None, Some(1))),
        _ => None,
    }
}

fn format_dwarf_file(
    version: u16,
    dirs: &[String],
    files: &[(String, u64)],
    file_idx: u64,
) -> String {
    let entry = if version >= 5 {
        files.get(file_idx as usize)
    } else if file_idx == 0 {
        None
    } else {
        files.get((file_idx - 1) as usize)
    };
    let Some((name, dir_idx)) = entry else {
        return String::from("<unknown>");
    };
    if name.starts_with('/') || name.contains(":\\") {
        return name.clone();
    }
    let dir = if version >= 5 {
        dirs.get(*dir_idx as usize)
            .map(String::as_str)
            .unwrap_or("")
    } else if *dir_idx == 0 {
        ""
    } else {
        dirs.get((*dir_idx - 1) as usize)
            .map(String::as_str)
            .unwrap_or("")
    };
    if dir.is_empty() || dir == "." {
        name.clone()
    } else {
        format!("{}/{}", dir.trim_end_matches('/'), name)
    }
}

/// Resolve `target_vaddr` against raw DWARF `.debug_line` section bytes (supports DWARF v2–v5).
pub fn resolve_debug_line_addr(
    debug_line: &[u8],
    debug_line_str: Option<&[u8]>,
    debug_str: Option<&[u8]>,
    target_vaddr: u64,
) -> Option<DwarfLineLocation> {
    let mut cu_offset = 0usize;
    let mut cu_count = 0usize;

    while cu_offset < debug_line.len() && cu_count < MAX_DWARF_CUS {
        cu_count += 1;
        let mut hdr = Cursor::new(&debug_line[cu_offset..]);
        let initial_len = hdr.read_u32()?;
        let (unit_len, offset_size) = if initial_len == 0xffff_ffff {
            (usize::try_from(hdr.read_u64()?).ok()?, 8usize)
        } else {
            (initial_len as usize, 4usize)
        };
        let unit_start = cu_offset.checked_add(hdr.pos)?;
        let unit_end = unit_start.checked_add(unit_len)?;
        if unit_end > debug_line.len() || unit_len < 4 {
            break;
        }
        cu_offset = unit_end;

        let mut cur = Cursor::new(&debug_line[unit_start..unit_end]);
        let Some(version) = cur.read_u16() else {
            continue;
        };
        if !(2..=5).contains(&version) {
            continue;
        }
        let mut addr_size = 8u8;
        if version >= 5 {
            let Some(asz) = cur.read_u8() else {
                continue;
            };
            let Some(_seg_sz) = cur.read_u8() else {
                continue;
            };
            addr_size = asz;
        }
        let header_len = if offset_size == 8 {
            let Some(v) = cur.read_u64().and_then(|n| usize::try_from(n).ok()) else {
                continue;
            };
            v
        } else {
            let Some(v) = cur.read_u32() else {
                continue;
            };
            v as usize
        };
        let Some(program_start) = cur.pos.checked_add(header_len) else {
            continue;
        };
        if program_start > cur.data.len() {
            continue;
        }

        let Some(min_inst_len) = cur.read_u8() else {
            continue;
        };
        if min_inst_len == 0 {
            continue;
        }
        let max_ops_per_inst = if version >= 4 {
            cur.read_u8().unwrap_or(1).max(1)
        } else {
            1
        };
        let Some(default_is_stmt) = cur.read_u8() else {
            continue;
        };
        let Some(line_base_u) = cur.read_u8() else {
            continue;
        };
        let line_base = line_base_u as i8;
        let Some(line_range) = cur.read_u8() else {
            continue;
        };
        let Some(opcode_base) = cur.read_u8() else {
            continue;
        };
        let std_len_count = usize::from(opcode_base.saturating_sub(1));
        let Some(std_op_lens) = cur.read_bytes(std_len_count) else {
            continue;
        };
        let std_op_lens = std_op_lens.to_vec();

        let mut dirs: Vec<String> = Vec::new();
        let mut files: Vec<(String, u64)> = Vec::new();

        if version <= 4 {
            while let Some(d) = cur.read_cstr() {
                if d.is_empty() {
                    break;
                }
                dirs.push(String::from(d));
            }
            while let Some(fname) = cur.read_cstr() {
                if fname.is_empty() {
                    break;
                }
                let Some(dir_idx) = cur.read_uleb128() else {
                    break;
                };
                let Some(_mtime) = cur.read_uleb128() else {
                    break;
                };
                let Some(_fsize) = cur.read_uleb128() else {
                    break;
                };
                files.push((String::from(fname), dir_idx));
            }
        } else {
            // DWARF v5 directory & file tables
            let Some(dir_fmt_cnt) = cur.read_u8() else {
                continue;
            };
            let mut dir_fmts = Vec::with_capacity(usize::from(dir_fmt_cnt));
            let mut hdr_ok = true;
            for _ in 0..dir_fmt_cnt {
                match (cur.read_uleb128(), cur.read_uleb128()) {
                    (Some(ct), Some(fm)) => dir_fmts.push((ct, fm)),
                    _ => {
                        hdr_ok = false;
                        break;
                    }
                }
            }
            if !hdr_ok {
                continue;
            }
            let Some(dir_cnt) = cur.read_uleb128() else {
                continue;
            };
            for _ in 0..dir_cnt.min(4096) {
                let mut path = String::new();
                for &(ct, fm) in &dir_fmts {
                    let Some((s_opt, _)) =
                        read_form_value(&mut cur, fm, offset_size, debug_line_str, debug_str)
                    else {
                        hdr_ok = false;
                        break;
                    };
                    if ct == 1 {
                        if let Some(s) = s_opt {
                            path = s;
                        }
                    }
                }
                if !hdr_ok {
                    break;
                }
                dirs.push(path);
            }
            if !hdr_ok {
                continue;
            }

            let Some(file_fmt_cnt) = cur.read_u8() else {
                continue;
            };
            let mut file_fmts = Vec::with_capacity(usize::from(file_fmt_cnt));
            for _ in 0..file_fmt_cnt {
                match (cur.read_uleb128(), cur.read_uleb128()) {
                    (Some(ct), Some(fm)) => file_fmts.push((ct, fm)),
                    _ => {
                        hdr_ok = false;
                        break;
                    }
                }
            }
            if !hdr_ok {
                continue;
            }
            let Some(file_cnt) = cur.read_uleb128() else {
                continue;
            };
            for _ in 0..file_cnt.min(16384) {
                let mut path = String::new();
                let mut dir_idx = 0u64;
                for &(ct, fm) in &file_fmts {
                    let Some((s_opt, u_opt)) =
                        read_form_value(&mut cur, fm, offset_size, debug_line_str, debug_str)
                    else {
                        hdr_ok = false;
                        break;
                    };
                    if ct == 1 {
                        if let Some(s) = s_opt {
                            path = s;
                        }
                    } else if ct == 2 {
                        if let Some(u) = u_opt {
                            dir_idx = u;
                        }
                    }
                }
                if !hdr_ok {
                    break;
                }
                files.push((path, dir_idx));
            }
            if !hdr_ok {
                continue;
            }
        }

        // Execute DWARF line-number state machine
        let mut prog = Cursor::new(&cur.data[program_start..]);
        let mut address: u64 = 0;
        let mut op_index: u64 = 0;
        let mut file_idx: u64 = 1;
        let mut line: i64 = 1;
        let mut column: u32 = 0;
        let mut _is_stmt: bool = default_is_stmt != 0;
        let mut prev_row: Option<(u64, u64, u32, u32)> = None;
        let mut exact_match: Option<DwarfLineLocation> = None;

        let mut steps = 0usize;
        while prog.remaining() > 0 && steps < MAX_DWARF_STEPS {
            steps += 1;
            let Some(op) = prog.read_u8() else {
                break;
            };
            if op == 0 {
                // Extended opcode
                let Some(ext_len) = prog.read_uleb128().and_then(|n| usize::try_from(n).ok())
                else {
                    break;
                };
                if ext_len == 0 || ext_len > prog.remaining() {
                    break;
                }
                let ext_end = prog.pos + ext_len;
                let Some(ext_op) = prog.read_u8() else {
                    break;
                };
                match ext_op {
                    // DW_LNE_end_sequence
                    1 => {
                        if let Some((pa, pf, pl, pc)) = prev_row {
                            if pa <= target_vaddr && target_vaddr < address {
                                return Some(DwarfLineLocation {
                                    file: format_dwarf_file(version, &dirs, &files, pf),
                                    line: pl,
                                    column: pc,
                                });
                            }
                        }
                        if exact_match.is_some() {
                            return exact_match;
                        }
                        address = 0;
                        op_index = 0;
                        file_idx = 1;
                        line = 1;
                        column = 0;
                        _is_stmt = default_is_stmt != 0;
                        prev_row = None;
                    }
                    // DW_LNE_set_address
                    2 => {
                        let rem = ext_end.saturating_sub(prog.pos);
                        address = if rem == 8 || (rem != 4 && addr_size == 8) {
                            prog.read_u64().unwrap_or(0)
                        } else if rem == 4 {
                            u64::from(prog.read_u32().unwrap_or(0))
                        } else {
                            0
                        };
                        op_index = 0;
                    }
                    // DW_LNE_define_file
                    3 => {
                        if let Some(fname) = prog.read_cstr() {
                            let d = prog.read_uleb128().unwrap_or(0);
                            let _ = prog.read_uleb128();
                            let _ = prog.read_uleb128();
                            files.push((String::from(fname), d));
                        }
                    }
                    _ => {}
                }
                prog.pos = ext_end;
            } else if op < opcode_base {
                match op {
                    // DW_LNS_copy
                    1 => {
                        let cur_line = line.max(0) as u32;
                        if let Some((pa, pf, pl, pc)) = prev_row {
                            if pa <= target_vaddr && target_vaddr < address {
                                return Some(DwarfLineLocation {
                                    file: format_dwarf_file(version, &dirs, &files, pf),
                                    line: pl,
                                    column: pc,
                                });
                            }
                        }
                        if address == target_vaddr && cur_line > 0 {
                            exact_match = Some(DwarfLineLocation {
                                file: format_dwarf_file(version, &dirs, &files, file_idx),
                                line: cur_line,
                                column,
                            });
                        }
                        prev_row = Some((address, file_idx, cur_line, column));
                    }
                    // DW_LNS_advance_pc
                    2 => {
                        let Some(adv) = prog.read_uleb128() else {
                            break;
                        };
                        let total = op_index.wrapping_add(adv);
                        let mopi = u64::from(max_ops_per_inst);
                        address = address
                            .wrapping_add(u64::from(min_inst_len).wrapping_mul(total / mopi));
                        op_index = total % mopi;
                    }
                    // DW_LNS_advance_line
                    3 => {
                        let Some(delta) = prog.read_sleb128() else {
                            break;
                        };
                        line = line.wrapping_add(delta);
                    }
                    // DW_LNS_set_file
                    4 => {
                        let Some(f) = prog.read_uleb128() else {
                            break;
                        };
                        file_idx = f;
                    }
                    // DW_LNS_set_column
                    5 => {
                        let Some(c) = prog.read_uleb128() else {
                            break;
                        };
                        column = c as u32;
                    }
                    // DW_LNS_negate_stmt
                    6 => _is_stmt = !_is_stmt,
                    // DW_LNS_set_basic_block / prologue_end / epilogue_begin
                    7 | 10 | 11 => {}
                    // DW_LNS_const_add_pc
                    8 => {
                        if line_range > 0 {
                            let adj = u64::from(255u8.saturating_sub(opcode_base));
                            let adv = adj / u64::from(line_range);
                            let total = op_index.wrapping_add(adv);
                            let mopi = u64::from(max_ops_per_inst);
                            address = address
                                .wrapping_add(u64::from(min_inst_len).wrapping_mul(total / mopi));
                            op_index = total % mopi;
                        }
                    }
                    // DW_LNS_fixed_advance_pc
                    9 => {
                        let Some(inc) = prog.read_u16() else {
                            break;
                        };
                        address = address.wrapping_add(u64::from(inc));
                        op_index = 0;
                    }
                    // DW_LNS_set_isa
                    12 => {
                        let _ = prog.read_uleb128();
                    }
                    other => {
                        let n_args = std_op_lens
                            .get(usize::from(other.saturating_sub(1)))
                            .copied()
                            .unwrap_or(0);
                        for _ in 0..n_args {
                            let _ = prog.read_uleb128();
                        }
                    }
                }
            } else {
                // Special opcode
                if line_range == 0 {
                    break;
                }
                let adj = u64::from(op - opcode_base);
                let op_adv = adj / u64::from(line_range);
                let total = op_index.wrapping_add(op_adv);
                let mopi = u64::from(max_ops_per_inst);
                address = address.wrapping_add(u64::from(min_inst_len).wrapping_mul(total / mopi));
                op_index = total % mopi;
                let line_inc = i64::from(line_base) + (adj % u64::from(line_range)) as i64;
                line = line.wrapping_add(line_inc);

                let cur_line = line.max(0) as u32;
                if let Some((pa, pf, pl, pc)) = prev_row {
                    if pa <= target_vaddr && target_vaddr < address {
                        return Some(DwarfLineLocation {
                            file: format_dwarf_file(version, &dirs, &files, pf),
                            line: pl,
                            column: pc,
                        });
                    }
                }
                if address == target_vaddr && cur_line > 0 {
                    exact_match = Some(DwarfLineLocation {
                        file: format_dwarf_file(version, &dirs, &files, file_idx),
                        line: cur_line,
                        column,
                    });
                }
                prev_row = Some((address, file_idx, cur_line, column));
            }
        }
        if exact_match.is_some() {
            return exact_match;
        }
    }
    None
}

fn read_u16_le(b: &[u8], off: usize) -> Option<u16> {
    let end = off.checked_add(2)?;
    Some(u16::from_le_bytes(b.get(off..end)?.try_into().ok()?))
}

fn read_u32_le(b: &[u8], off: usize) -> Option<u32> {
    let end = off.checked_add(4)?;
    Some(u32::from_le_bytes(b.get(off..end)?.try_into().ok()?))
}

fn read_u64_le(b: &[u8], off: usize) -> Option<u64> {
    let end = off.checked_add(8)?;
    Some(u64::from_le_bytes(b.get(off..end)?.try_into().ok()?))
}

type DebugLineSections<'a> = (&'a [u8], Option<&'a [u8]>, Option<&'a [u8]>);

fn extract_elf64_debug_sections(binary: &[u8]) -> Option<DebugLineSections<'_>> {
    if binary.len() < 64 || &binary[0..4] != b"\x7fELF" || binary[4] != 2 || binary[5] != 1 {
        return None;
    }
    let shoff = usize::try_from(read_u64_le(binary, 40)?).ok()?;
    let shentsize = usize::from(read_u16_le(binary, 58)?);
    let shnum = usize::from(read_u16_le(binary, 60)?);
    let shstrndx = usize::from(read_u16_le(binary, 62)?);
    if shoff == 0 || shentsize < 64 || shnum == 0 || shstrndx >= shnum {
        return None;
    }
    let str_hdr = shoff.checked_add(shstrndx.checked_mul(shentsize)?)?;
    let str_off = usize::try_from(read_u64_le(binary, str_hdr + 24)?).ok()?;
    let str_sz = usize::try_from(read_u64_le(binary, str_hdr + 32)?).ok()?;
    let shstrtab = binary.get(str_off..str_off.checked_add(str_sz)?)?;

    let mut debug_line = None;
    let mut debug_line_str = None;
    let mut debug_str = None;
    for i in 0..shnum {
        let off = shoff.checked_add(i.checked_mul(shentsize)?)?;
        let name_off = read_u32_le(binary, off)? as usize;
        let sec_off = usize::try_from(read_u64_le(binary, off + 24)?).ok()?;
        let sec_sz = usize::try_from(read_u64_le(binary, off + 32)?).ok()?;
        let Some(name_slice) = shstrtab.get(name_off..) else {
            continue;
        };
        let end = name_slice
            .iter()
            .position(|&b| b == 0)
            .unwrap_or(name_slice.len());
        let name = core::str::from_utf8(&name_slice[..end]).unwrap_or("");
        let Some(sec_bytes) = sec_off
            .checked_add(sec_sz)
            .and_then(|e| binary.get(sec_off..e))
        else {
            continue;
        };
        match name {
            ".debug_line" => debug_line = Some(sec_bytes),
            ".debug_line_str" => debug_line_str = Some(sec_bytes),
            ".debug_str" => debug_str = Some(sec_bytes),
            _ => {}
        }
    }
    Some((debug_line?, debug_line_str, debug_str))
}

fn extract_pe64_debug_sections(binary: &[u8]) -> Option<DebugLineSections<'_>> {
    if binary.len() < 0x40 || &binary[0..2] != b"MZ" {
        return None;
    }
    let pe_off = read_u32_le(binary, 0x3c)? as usize;
    if binary.get(pe_off..pe_off + 4) != Some(b"PE\0\0") {
        return None;
    }
    let num_sections = usize::from(read_u16_le(binary, pe_off + 6)?);
    let symtab_off = read_u32_le(binary, pe_off + 12)? as usize;
    let num_syms = read_u32_le(binary, pe_off + 16)? as usize;
    let opt_size = usize::from(read_u16_le(binary, pe_off + 20)?);
    let strtab_off = if symtab_off > 0 {
        symtab_off.checked_add(num_syms.checked_mul(18)?)
    } else {
        None
    };
    let sec_start = pe_off.checked_add(24)?.checked_add(opt_size)?;
    let mut debug_line = None;
    let mut debug_line_str = None;
    let mut debug_str = None;
    for i in 0..num_sections {
        let sh = sec_start.checked_add(i.checked_mul(40)?)?;
        let raw_name = binary.get(sh..sh + 8)?;
        let raw_end = raw_name.iter().position(|&b| b == 0).unwrap_or(8);
        let short = core::str::from_utf8(&raw_name[..raw_end]).unwrap_or("");
        let resolved_name = if let Some(num_s) = short.strip_prefix('/') {
            let so = num_s.parse::<usize>().ok()?;
            strtab_off
                .and_then(|base| base.checked_add(so))
                .and_then(|pos| read_cstr_at(binary, pos))
                .unwrap_or_default()
        } else {
            String::from(short)
        };
        let raw_size = read_u32_le(binary, sh + 16)? as usize;
        let raw_ptr = read_u32_le(binary, sh + 20)? as usize;
        let Some(sec_bytes) = raw_ptr
            .checked_add(raw_size)
            .and_then(|e| binary.get(raw_ptr..e))
        else {
            continue;
        };
        match resolved_name.as_str() {
            ".debug_line" => debug_line = Some(sec_bytes),
            ".debug_line_str" => debug_line_str = Some(sec_bytes),
            ".debug_str" => debug_str = Some(sec_bytes),
            _ => {}
        }
    }
    Some((debug_line?, debug_line_str, debug_str))
}

fn extract_macho64_debug_sections(binary: &[u8]) -> Option<DebugLineSections<'_>> {
    if binary.len() < 32 || read_u32_le(binary, 0)? != 0xfeed_facf {
        return None;
    }
    let ncmds = read_u32_le(binary, 16)? as usize;
    let mut off = 32usize;
    let mut debug_line = None;
    let mut debug_line_str = None;
    let mut debug_str = None;
    for _ in 0..ncmds.min(4096) {
        let cmd = read_u32_le(binary, off)?;
        let cmdsize = read_u32_le(binary, off + 4)? as usize;
        if cmdsize < 8 || off.checked_add(cmdsize)? > binary.len() {
            break;
        }
        if cmd == 0x19 && cmdsize >= 72 {
            let nsects = read_u32_le(binary, off + 64)? as usize;
            let mut s_off = off + 72;
            for _ in 0..nsects.min(4096) {
                if s_off + 80 > off + cmdsize {
                    break;
                }
                let raw_name = binary.get(s_off..s_off + 16)?;
                let end = raw_name.iter().position(|&b| b == 0).unwrap_or(16);
                let sname = core::str::from_utf8(&raw_name[..end]).unwrap_or("");
                let sz = usize::try_from(read_u64_le(binary, s_off + 40)?).ok()?;
                let foff = read_u32_le(binary, s_off + 48)? as usize;
                if let Some(sec_bytes) = foff.checked_add(sz).and_then(|e| binary.get(foff..e)) {
                    match sname {
                        "__debug_line" => debug_line = Some(sec_bytes),
                        "__debug_line_str" => debug_line_str = Some(sec_bytes),
                        "__debug_str" => debug_str = Some(sec_bytes),
                        _ => {}
                    }
                }
                s_off += 80;
            }
        }
        off += cmdsize;
    }
    Some((debug_line?, debug_line_str, debug_str))
}

/// Resolve a machine-code virtual address `target_vaddr` to its DWARF source `(file, line, column)`
/// inside an ELF64, PE32+, or Mach-O 64 binary (pure `#![no_std]` + `alloc`, 0 external deps).
pub fn resolve_binary_addr_line(binary: &[u8], target_vaddr: u64) -> Option<DwarfLineLocation> {
    let (dl, dl_str, d_str) = extract_elf64_debug_sections(binary)
        .or_else(|| extract_pe64_debug_sections(binary))
        .or_else(|| extract_macho64_debug_sections(binary))?;
    resolve_debug_line_addr(dl, dl_str, d_str, target_vaddr)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn build_synthetic_dwarf4_line_table() -> Vec<u8> {
        let mut body = Vec::new();
        // version = 4
        body.extend_from_slice(&4u16.to_le_bytes());
        let mut header = alloc::vec![1, 1, 1, (-5i8) as u8, 14, 13];
        header.extend_from_slice(&[0, 1, 1, 1, 1, 0, 0, 0, 1, 0, 0, 1]); // std opcode lengths
                                                                         // include_directories
        header.extend_from_slice(b"src\0\0");
        // file_names: "math.c", dir_idx=1, mtime=0, size=0
        header.extend_from_slice(b"math.c\0");
        header.push(1);
        header.push(0);
        header.push(0);
        header.push(0); // terminator

        body.extend_from_slice(&(header.len() as u32).to_le_bytes());
        body.extend_from_slice(&header);

        // Line program:
        // DW_LNE_set_address 0x1000
        body.push(0);
        body.push(9);
        body.push(2);
        body.extend_from_slice(&0x1000u64.to_le_bytes());
        // DW_LNS_advance_line +41 -> line 42
        body.push(3);
        body.push(41);
        // DW_LNS_copy (row at 0x1000, line 42)
        body.push(1);
        // DW_LNS_advance_pc +16 -> 0x1010
        body.push(2);
        body.push(16);
        // DW_LNS_advance_line +1 -> line 43
        body.push(3);
        body.push(1);
        // DW_LNS_copy (row at 0x1010, line 43)
        body.push(1);
        // DW_LNS_advance_pc +16 -> 0x1020
        body.push(2);
        body.push(16);
        // DW_LNE_end_sequence
        body.push(0);
        body.push(1);
        body.push(1);

        let mut cu = Vec::new();
        cu.extend_from_slice(&(body.len() as u32).to_le_bytes());
        cu.extend_from_slice(&body);
        cu
    }

    #[test]
    fn dwarf4_line_table_resolves_exact_and_interior_addresses() {
        let dl = build_synthetic_dwarf4_line_table();
        let loc1 = resolve_debug_line_addr(&dl, None, None, 0x1004).unwrap();
        assert_eq!(loc1.file, "src/math.c");
        assert_eq!(loc1.line, 42);
        let loc2 = resolve_debug_line_addr(&dl, None, None, 0x1018).unwrap();
        assert_eq!(loc2.file, "src/math.c");
        assert_eq!(loc2.line, 43);
        assert!(resolve_debug_line_addr(&dl, None, None, 0x2000).is_none());
    }

    #[test]
    fn dwarf5_line_table_resolves_line_strp() {
        // .debug_line_str: offset 0 = "kernel", offset 7 = "cap.rs"
        let line_str = b"kernel\0cap.rs\0";
        let mut body = Vec::new();
        body.extend_from_slice(&5u16.to_le_bytes()); // version = 5
        body.push(8); // address_size
        body.push(0); // segment_selector_size

        let mut header = alloc::vec![1, 1, 1, (-5i8) as u8, 14, 13];
        header.extend_from_slice(&[0, 1, 1, 1, 1, 0, 0, 0, 1, 0, 0, 1]);
        // directory_entry_format: 1 pair (DW_LNCT_path=1, DW_FORM_line_strp=0x1f)
        header.push(1);
        header.push(1);
        header.push(0x1f);
        // directories_count = 1, offset 0 ("kernel")
        header.push(1);
        header.extend_from_slice(&0u32.to_le_bytes());
        // file_name_entry_format: 2 pairs (path=line_strp, dir_idx=udata=0x0f)
        header.push(2);
        header.push(1);
        header.push(0x1f);
        header.push(2);
        header.push(0x0f);
        // file_names_count = 1 (0-based in DWARF v5)
        header.push(1);
        header.extend_from_slice(&7u32.to_le_bytes()); // "cap.rs"
        header.push(0); // dir_idx = 0 ("kernel")

        body.extend_from_slice(&(header.len() as u32).to_le_bytes());
        body.extend_from_slice(&header);

        // DW_LNS_set_file 0 (DWARF v5 uses 0-based file table)
        body.push(4);
        body.push(0);
        // DW_LNE_set_address 0x4000
        body.push(0);
        body.push(9);
        body.push(2);
        body.extend_from_slice(&0x4000u64.to_le_bytes());
        // DW_LNS_advance_line +18 -> line 19
        body.push(3);
        body.push(18);
        // DW_LNS_copy
        body.push(1);
        // DW_LNS_advance_pc +8 -> 0x4008
        body.push(2);
        body.push(8);
        // DW_LNE_end_sequence
        body.push(0);
        body.push(1);
        body.push(1);

        let mut cu = Vec::new();
        cu.extend_from_slice(&(body.len() as u32).to_le_bytes());
        cu.extend_from_slice(&body);

        let loc = resolve_debug_line_addr(&cu, Some(line_str), None, 0x4002).unwrap();
        assert_eq!(loc.file, "kernel/cap.rs");
        assert_eq!(loc.line, 19);
    }
}
