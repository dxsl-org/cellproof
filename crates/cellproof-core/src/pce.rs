// SPDX-License-Identifier: Apache-2.0 OR MIT
//! `CPRF` v2 Ed25519-Signed Proof-Carrying Executables (PCE) for the **CellOS ELF Loader**
//! as well as PE32+ and Mach-O 64 artifacts (`#![no_std]` + `alloc`, `#![forbid(unsafe_code)]`).
//!
//! Layout of the 192-byte `CPRF` v2 attestation (`.note.cellproof.v2` on ELF64,
//! `.cprfv2` / `__cellproof_v2` in-place section or 208-byte `CPRFSIG2` trailer on PE32+/Mach-O 64):
//! - `[0..4]`    : `b"CPRF"` magic
//! - `[4]`       : `2` (`NOTE_V2_VERSION`)
//! - `[5]`       : assurance level code (`0=V0, 1=PartialVerified, 2=V1, 3=V2, 4=V3, 5=V4`)
//! - `[6..8]`    : flags `u16 LE` (bit 0: anticheat, bit 1: vacuity, bit 2: residuals, bit 3: `FLAG_SIGNED_ED25519`)
//! - `[8..10]`   : `proved_count` (`u16 LE`)
//! - `[10..12]`  : `total_count` (`u16 LE`)
//! - `[12..16]`  : reserved `0u32`
//! - `[16..48]`  : `receipt_sha256` (`[u8; 32]`)
//! - `[48..64]`  : `spec_sha256_prefix` (`[u8; 16]`)
//! - `[64..96]`  : `code_image_sha256` (`[u8; 32]`, SHA-256 of executable/loadable binary segments/sections)
//! - `[96..128]` : `signer_pubkey` (`[u8; 32]`, Ed25519 public key)
//! - `[128..192]`: `signature` (`[u8; 64]`, Ed25519 signature over `CELLPROOF-PCE-V2\0 || payload[0..128]`)

use alloc::format;
use alloc::vec::Vec;

use crate::receipt::{
    assurance_code, assurance_from_code, is_full_assurance, ReceiptError, NOTE_MAGIC,
};

pub const NOTE_V2_MAGIC: [u8; 4] = NOTE_MAGIC;
pub const NOTE_V2_VERSION: u8 = 2;
pub const NOTE_V2_SIZE: usize = 192;
pub const FLAG_SIGNED_ED25519: u16 = 0x0008;
pub const PCE_TRAILER_MAGIC: [u8; 8] = *b"CPRFSIG2";
pub const PCE_TRAILER_LEN: usize = NOTE_V2_SIZE + 8 + 8;
pub const PCE_SIGNING_DOMAIN: &[u8] = b"CELLPROOF-PCE-V2\0";

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PceNoteV2 {
    pub version: u8,
    pub assurance_level: &'static str,
    pub anticheat_passed: bool,
    pub vacuity_passed: bool,
    pub has_residuals: bool,
    pub proved_count: u16,
    pub total_count: u16,
    pub receipt_sha256: [u8; 32],
    pub spec_sha256_prefix: [u8; 16],
    pub code_image_sha256: [u8; 32],
    pub signer_pubkey: [u8; 32],
    pub signature: [u8; 64],
}

impl PceNoteV2 {
    /// Pack and validate structural invariants into the 192-byte `CPRF` v2 binary payload.
    pub fn pack(&self) -> Result<[u8; NOTE_V2_SIZE], ReceiptError> {
        let level_code = assurance_code(self.assurance_level).ok_or_else(|| {
            ReceiptError::new(
                "InvalidInvariant",
                format!("unknown assurance level {}", self.assurance_level),
            )
        })?;
        let flags: u16 = u16::from(self.anticheat_passed)
            | (u16::from(self.vacuity_passed) << 1)
            | (u16::from(self.has_residuals) << 2)
            | FLAG_SIGNED_ED25519;

        let mut out = [0u8; NOTE_V2_SIZE];
        out[0..4].copy_from_slice(&NOTE_V2_MAGIC);
        out[4] = NOTE_V2_VERSION;
        out[5] = level_code;
        out[6..8].copy_from_slice(&flags.to_le_bytes());
        out[8..10].copy_from_slice(&self.proved_count.to_le_bytes());
        out[10..12].copy_from_slice(&self.total_count.to_le_bytes());
        // [12..16] reserved = 0
        out[16..48].copy_from_slice(&self.receipt_sha256);
        out[48..64].copy_from_slice(&self.spec_sha256_prefix);
        out[64..96].copy_from_slice(&self.code_image_sha256);
        out[96..128].copy_from_slice(&self.signer_pubkey);
        out[128..192].copy_from_slice(&self.signature);

        let _ = Self::unpack(&out)?;
        Ok(out)
    }

    /// Decode and validate structural invariants of a 192-byte `CPRF` v2 payload (0 external deps).
    pub fn unpack(blob: &[u8]) -> Result<Self, ReceiptError> {
        if blob.len() != NOTE_V2_SIZE {
            return Err(ReceiptError::new(
                "MalformedPceNote",
                format!("expected {NOTE_V2_SIZE} bytes, got {}", blob.len()),
            ));
        }
        if blob[0..4] != NOTE_V2_MAGIC {
            return Err(ReceiptError::new("MalformedPceNote", "bad CPRF v2 magic"));
        }
        let version = blob[4];
        if version != NOTE_V2_VERSION {
            return Err(ReceiptError::new(
                "MalformedPceNote",
                format!("unsupported CPRF v2 version {version}"),
            ));
        }
        let level_code = blob[5];
        let level = assurance_from_code(level_code).ok_or_else(|| {
            ReceiptError::new(
                "MalformedPceNote",
                format!("unknown assurance code {level_code}"),
            )
        })?;
        let flags = u16::from_le_bytes([blob[6], blob[7]]);
        let proved_count = u16::from_le_bytes([blob[8], blob[9]]);
        let total_count = u16::from_le_bytes([blob[10], blob[11]]);
        let reserved = u32::from_le_bytes([blob[12], blob[13], blob[14], blob[15]]);
        if reserved != 0 || (flags & !0x000f) != 0 || (flags & FLAG_SIGNED_ED25519) == 0 {
            return Err(ReceiptError::new(
                "MalformedPceNote",
                "invalid flags or reserved bits in CPRF v2 note",
            ));
        }
        if is_full_assurance(level) {
            if (flags & 0x3) != 0x3
                || (flags & 0x4) != 0
                || total_count == 0
                || proved_count != total_count
            {
                return Err(ReceiptError::new(
                    "MalformedPceNote",
                    format!("inconsistent flags/counts for {level} PCE v2 note"),
                ));
            }
        } else if level == "PartialVerified"
            && ((flags & 0x7) != 0x7 || proved_count == 0 || proved_count >= total_count)
        {
            return Err(ReceiptError::new(
                "MalformedPceNote",
                "inconsistent flags/counts for PartialVerified PCE v2 note",
            ));
        }

        let mut receipt_sha256 = [0u8; 32];
        receipt_sha256.copy_from_slice(&blob[16..48]);
        let mut spec_sha256_prefix = [0u8; 16];
        spec_sha256_prefix.copy_from_slice(&blob[48..64]);
        let mut code_image_sha256 = [0u8; 32];
        code_image_sha256.copy_from_slice(&blob[64..96]);
        let mut signer_pubkey = [0u8; 32];
        signer_pubkey.copy_from_slice(&blob[96..128]);
        let mut signature = [0u8; 64];
        signature.copy_from_slice(&blob[128..192]);

        Ok(Self {
            version,
            assurance_level: level,
            anticheat_passed: (flags & 1) != 0,
            vacuity_passed: (flags & 2) != 0,
            has_residuals: (flags & 4) != 0,
            proved_count,
            total_count,
            receipt_sha256,
            spec_sha256_prefix,
            code_image_sha256,
            signer_pubkey,
            signature,
        })
    }
}

#[inline]
fn r_u16_le(d: &[u8], off: usize) -> Option<u16> {
    let end = off.checked_add(2)?;
    Some(u16::from_le_bytes(d.get(off..end)?.try_into().ok()?))
}
#[inline]
fn r_u32_le(d: &[u8], off: usize) -> Option<u32> {
    let end = off.checked_add(4)?;
    Some(u32::from_le_bytes(d.get(off..end)?.try_into().ok()?))
}
#[cfg(feature = "signing")]
#[inline]
fn r_u32_be(d: &[u8], off: usize) -> Option<u32> {
    let end = off.checked_add(4)?;
    Some(u32::from_be_bytes(d.get(off..end)?.try_into().ok()?))
}
#[inline]
fn r_u64_le(d: &[u8], off: usize) -> Option<u64> {
    let end = off.checked_add(8)?;
    Some(u64::from_le_bytes(d.get(off..end)?.try_into().ok()?))
}

fn fixed_name(slice: &[u8]) -> &[u8] {
    let end = slice.iter().position(|&b| b == 0).unwrap_or(slice.len());
    &slice[..end]
}

/// Strip an appended 208-byte `CPRFSIG2` PCE v2 trailer if present and structurally valid.
pub fn strip_pce_v2_trailer(data: &[u8]) -> (&[u8], Option<[u8; NOTE_V2_SIZE]>) {
    if data.len() < PCE_TRAILER_LEN {
        return (data, None);
    }
    let start = data.len() - PCE_TRAILER_LEN;
    if data[start + NOTE_V2_SIZE..start + NOTE_V2_SIZE + 8] != PCE_TRAILER_MAGIC {
        return (data, None);
    }
    let Some(orig_len) = r_u64_le(data, start + NOTE_V2_SIZE + 8) else {
        return (data, None);
    };
    if orig_len as usize != start {
        return (data, None);
    }
    let note_slice = &data[start..start + NOTE_V2_SIZE];
    if PceNoteV2::unpack(note_slice).is_err() {
        return (data, None);
    }
    let mut arr = [0u8; NOTE_V2_SIZE];
    arr.copy_from_slice(note_slice);
    (&data[..start], Some(arr))
}

fn extract_elf64_pce_v2_section(elf: &[u8]) -> Option<&[u8]> {
    if elf.len() < 64 || &elf[0..4] != b"\x7fELF" || elf[4] != 2 || elf[5] != 1 {
        return None;
    }
    let shoff = r_u64_le(elf, 40)? as usize;
    let shentsize = r_u16_le(elf, 58)? as usize;
    let shnum = r_u16_le(elf, 60)? as usize;
    let shstrndx = r_u16_le(elf, 62)? as usize;
    if shoff == 0 || shentsize < 64 || shnum == 0 || shstrndx >= shnum {
        return None;
    }
    let str_hdr = shoff.checked_add(shstrndx.checked_mul(shentsize)?)?;
    let str_off = r_u64_le(elf, str_hdr + 24)? as usize;
    let str_sz = r_u64_le(elf, str_hdr + 32)? as usize;
    let strtab = elf.get(str_off..str_off.checked_add(str_sz)?)?;

    for idx in 0..shnum {
        let hdr = shoff.checked_add(idx.checked_mul(shentsize)?)?;
        if hdr + 64 > elf.len() {
            return None;
        }
        let name_off = r_u32_le(elf, hdr)? as usize;
        if name_off >= strtab.len() {
            continue;
        }
        let name_end = strtab[name_off..]
            .iter()
            .position(|&b| b == 0)
            .map_or(strtab.len(), |p| name_off + p);
        if &strtab[name_off..name_end] == b".note.cellproof.v2" {
            let sec_off = r_u64_le(elf, hdr + 24)? as usize;
            let sec_sz = r_u64_le(elf, hdr + 32)? as usize;
            if sec_sz == NOTE_V2_SIZE && sec_off.checked_add(sec_sz)? <= elf.len() {
                return Some(&elf[sec_off..sec_off + sec_sz]);
            }
        }
    }
    None
}

fn try_embed_elf64_pce_v2_section(base: &[u8], note: &[u8; NOTE_V2_SIZE]) -> Option<Vec<u8>> {
    if base.len() < 64 || &base[0..4] != b"\x7fELF" || base[4] != 2 || base[5] != 1 {
        return None;
    }
    let shoff = r_u64_le(base, 40)? as usize;
    let shentsize = r_u16_le(base, 58)? as usize;
    let shnum = r_u16_le(base, 60)? as usize;
    let shstrndx = r_u16_le(base, 62)? as usize;
    if shoff == 0 || shentsize != 64 || shnum == 0 || shstrndx >= shnum {
        return None;
    }
    let sh_table_end = shoff.checked_add(shnum.checked_mul(64)?)?;
    if sh_table_end > base.len() {
        return None;
    }
    let str_hdr = shoff + shstrndx * 64;
    let str_off = r_u64_le(base, str_hdr + 24)? as usize;
    let str_sz = r_u64_le(base, str_hdr + 32)? as usize;
    let strtab = base.get(str_off..str_off.checked_add(str_sz)?)?;

    // Overwrite `.note.cellproof.v2` in place if it already exists.
    for idx in 0..shnum {
        let h = shoff + idx * 64;
        let name_off = r_u32_le(base, h)? as usize;
        if name_off < strtab.len() {
            let end = strtab[name_off..]
                .iter()
                .position(|&b| b == 0)
                .map_or(strtab.len(), |p| name_off + p);
            if &strtab[name_off..end] == b".note.cellproof.v2" {
                let sec_off = r_u64_le(base, h + 24)? as usize;
                let sec_sz = r_u64_le(base, h + 32)? as usize;
                if sec_sz == NOTE_V2_SIZE && sec_off.checked_add(NOTE_V2_SIZE)? <= base.len() {
                    let mut out = base.to_vec();
                    out[sec_off..sec_off + NOTE_V2_SIZE].copy_from_slice(note);
                    return (extract_elf64_pce_v2_section(&out) == Some(note.as_slice()))
                        .then_some(out);
                }
            }
        }
    }

    if shnum >= usize::from(u16::MAX) - 1 {
        return None;
    }

    let mut out = Vec::with_capacity(base.len() + str_sz + 40 + NOTE_V2_SIZE + (shnum + 1) * 64);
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
    out.extend_from_slice(b".note.cellproof.v2\0");
    let new_shstr_sz = out.len() - new_shstr_off;

    while out.len() % 8 != 0 {
        out.push(0);
    }
    let note_sec_off = out.len();
    out.extend_from_slice(note);

    while out.len() % 8 != 0 {
        out.push(0);
    }
    let new_shoff = out.len();
    out.extend_from_slice(&base[shoff..sh_table_end]);
    let updated_str_hdr = new_shoff + shstrndx * 64;
    out[updated_str_hdr + 24..updated_str_hdr + 32]
        .copy_from_slice(&(new_shstr_off as u64).to_le_bytes());
    out[updated_str_hdr + 32..updated_str_hdr + 40]
        .copy_from_slice(&(new_shstr_sz as u64).to_le_bytes());

    let mut note_sh = [0u8; 64];
    note_sh[0..4].copy_from_slice(&note_name_off.to_le_bytes());
    note_sh[4..8].copy_from_slice(&7u32.to_le_bytes()); // SHT_NOTE
    note_sh[24..32].copy_from_slice(&(note_sec_off as u64).to_le_bytes());
    note_sh[32..40].copy_from_slice(&(NOTE_V2_SIZE as u64).to_le_bytes());
    note_sh[48..56].copy_from_slice(&8u64.to_le_bytes());
    out.extend_from_slice(&note_sh);

    out[40..48].copy_from_slice(&(new_shoff as u64).to_le_bytes());
    out[60..62].copy_from_slice(&((shnum + 1) as u16).to_le_bytes());

    (extract_elf64_pce_v2_section(&out) == Some(note.as_slice())).then_some(out)
}

fn extract_pe64_pce_v2_section(data: &[u8]) -> Option<&[u8]> {
    if data.len() < 0x40 || &data[0..2] != b"MZ" {
        return None;
    }
    let pe_off = r_u32_le(data, 0x3c)? as usize;
    if data.get(pe_off..pe_off + 4)? != b"PE\0\0" {
        return None;
    }
    let coff = pe_off + 4;
    let num_sec = r_u16_le(data, coff + 2)? as usize;
    let opt_sz = r_u16_le(data, coff + 16)? as usize;
    let sec_start = coff + 20 + opt_sz;
    for i in 0..num_sec.min(128) {
        let s = sec_start + i * 40;
        if s + 40 > data.len() {
            break;
        }
        if fixed_name(&data[s..s + 8]) == b".cprfv2" {
            let raw_sz = r_u32_le(data, s + 16)? as usize;
            let raw_ptr = r_u32_le(data, s + 20)? as usize;
            if raw_sz >= NOTE_V2_SIZE {
                let bytes = data.get(raw_ptr..raw_ptr + NOTE_V2_SIZE)?;
                if bytes[0..4] == NOTE_V2_MAGIC && bytes[4] == NOTE_V2_VERSION {
                    return Some(bytes);
                }
            }
        }
    }
    None
}

fn try_overwrite_pe64_pce_v2_section(base: &[u8], note: &[u8; NOTE_V2_SIZE]) -> Option<Vec<u8>> {
    if base.len() < 0x40 || &base[0..2] != b"MZ" {
        return None;
    }
    let pe_off = r_u32_le(base, 0x3c)? as usize;
    if base.get(pe_off..pe_off + 4)? != b"PE\0\0" {
        return None;
    }
    let coff = pe_off + 4;
    let num_sec = r_u16_le(base, coff + 2)? as usize;
    let opt_sz = r_u16_le(base, coff + 16)? as usize;
    let sec_start = coff + 20 + opt_sz;
    for i in 0..num_sec.min(128) {
        let s = sec_start + i * 40;
        if s + 40 > base.len() {
            break;
        }
        if fixed_name(&base[s..s + 8]) == b".cprfv2" {
            let raw_sz = r_u32_le(base, s + 16)? as usize;
            let raw_ptr = r_u32_le(base, s + 20)? as usize;
            if raw_sz >= NOTE_V2_SIZE && raw_ptr.checked_add(NOTE_V2_SIZE)? <= base.len() {
                let mut out = base.to_vec();
                out[raw_ptr..raw_ptr + NOTE_V2_SIZE].copy_from_slice(note);
                return (extract_pe64_pce_v2_section(&out) == Some(note.as_slice())).then_some(out);
            }
        }
    }
    None
}

fn extract_macho64_pce_v2_section(data: &[u8]) -> Option<&[u8]> {
    // Only thin Mach-O 64 supports in-place `__cellproof_v2` section embedding;
    // Fat/Universal Mach-O (`0xCAFEBABE`) uses the whole-container `CPRFSIG2` trailer.
    if data.len() < 32 || data[0..4] != [0xcf, 0xfa, 0xed, 0xfe] {
        return None;
    }
    let slice = data;
    let ncmds = r_u32_le(slice, 16)? as usize;
    let mut off = 32usize;
    for _ in 0..ncmds.min(1024) {
        if off + 8 > slice.len() {
            break;
        }
        let cmd = r_u32_le(slice, off)?;
        let cmdsize = r_u32_le(slice, off + 4)? as usize;
        if cmdsize < 8 || off + cmdsize > slice.len() {
            break;
        }
        if cmd == 0x19 && cmdsize >= 72 {
            let nsects = r_u32_le(slice, off + 64)? as usize;
            let mut s_off = off + 72;
            for _ in 0..nsects.min(256) {
                if s_off + 80 > off + cmdsize {
                    break;
                }
                if fixed_name(&slice[s_off..s_off + 16]) == b"__cellproof_v2" {
                    let size = r_u64_le(slice, s_off + 40)? as usize;
                    let foff = r_u32_le(slice, s_off + 48)? as usize;
                    if size >= NOTE_V2_SIZE {
                        let bytes = slice.get(foff..foff + NOTE_V2_SIZE)?;
                        if bytes[0..4] == NOTE_V2_MAGIC && bytes[4] == NOTE_V2_VERSION {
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

fn try_overwrite_macho64_pce_v2_section(base: &[u8], note: &[u8; NOTE_V2_SIZE]) -> Option<Vec<u8>> {
    if base.len() < 32 || base[0..4] != [0xcf, 0xfa, 0xed, 0xfe] {
        return None;
    }
    let ncmds = r_u32_le(base, 16)? as usize;
    let mut off = 32usize;
    for _ in 0..ncmds.min(1024) {
        if off + 8 > base.len() {
            break;
        }
        let cmd = r_u32_le(base, off)?;
        let cmdsize = r_u32_le(base, off + 4)? as usize;
        if cmdsize < 8 || off + cmdsize > base.len() {
            break;
        }
        if cmd == 0x19 && cmdsize >= 72 {
            let nsects = r_u32_le(base, off + 64)? as usize;
            let mut s_off = off + 72;
            for _ in 0..nsects.min(256) {
                if s_off + 80 > off + cmdsize {
                    break;
                }
                if fixed_name(&base[s_off..s_off + 16]) == b"__cellproof_v2" {
                    let size = r_u64_le(base, s_off + 40)? as usize;
                    let foff = r_u32_le(base, s_off + 48)? as usize;
                    if size >= NOTE_V2_SIZE && foff.checked_add(NOTE_V2_SIZE)? <= base.len() {
                        let mut out = base.to_vec();
                        out[foff..foff + NOTE_V2_SIZE].copy_from_slice(note);
                        return (extract_macho64_pce_v2_section(&out) == Some(note.as_slice()))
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

/// Embed a validated 192-byte `CPRF` v2 PCE note into an ELF64, PE32+, or Mach-O 64 binary.
/// Preserves any existing 64-byte `CPRF` v1 note/trailer.
pub fn embed_binary_pce_v2(
    binary: &[u8],
    note_v2: &[u8; NOTE_V2_SIZE],
) -> Result<Vec<u8>, ReceiptError> {
    let _ = PceNoteV2::unpack(note_v2)?;
    let (base, _) = strip_pce_v2_trailer(binary);
    if let Some(elf_out) = try_embed_elf64_pce_v2_section(base, note_v2) {
        return Ok(elf_out);
    }
    if let Some(pe_out) = try_overwrite_pe64_pce_v2_section(base, note_v2) {
        return Ok(pe_out);
    }
    if let Some(mac_out) = try_overwrite_macho64_pce_v2_section(base, note_v2) {
        return Ok(mac_out);
    }
    let mut out = Vec::with_capacity(base.len() + PCE_TRAILER_LEN);
    out.extend_from_slice(base);
    out.extend_from_slice(note_v2);
    out.extend_from_slice(&PCE_TRAILER_MAGIC);
    out.extend_from_slice(&(base.len() as u64).to_le_bytes());
    Ok(out)
}

fn extract_embedded_pce_v2_section(data: &[u8]) -> Option<&[u8]> {
    if let Some(s) = extract_elf64_pce_v2_section(data) {
        if PceNoteV2::unpack(s).is_ok() {
            return Some(s);
        }
    }
    if let Some(s) = extract_pe64_pce_v2_section(data) {
        if PceNoteV2::unpack(s).is_ok() {
            return Some(s);
        }
    }
    if let Some(s) = extract_macho64_pce_v2_section(data) {
        if PceNoteV2::unpack(s).is_ok() {
            return Some(s);
        }
    }
    None
}

/// Detect ambiguous dual `CPRF` v2 attestations (both a `CPRFSIG2` trailer AND an embedded
/// ELF/PE/Mach-O section whose 192-byte payloads differ).
pub fn has_conflicting_pce_v2(data: &[u8]) -> bool {
    let (without_v2, trailer_note) = strip_pce_v2_trailer(data);
    if let Some(tn) = trailer_note {
        if let Some(sec) = extract_embedded_pce_v2_section(without_v2) {
            return sec != tn.as_slice();
        }
    }
    false
}

/// Extract a validated 192-byte `CPRF` v2 PCE note from:
/// 1. Raw 192-byte payload,
/// 2. Appended 208-byte `CPRFSIG2` trailer,
/// 3. ELF64 `.note.cellproof.v2` section,
/// 4. PE32+ `.cprfv2` section, or
/// 5. Mach-O 64 `__cellproof_v2` section.
///
/// Returns `None` if a binary carries conflicting trailer and embedded section attestations.
pub fn extract_binary_pce_v2(data: &[u8]) -> Option<[u8; NOTE_V2_SIZE]> {
    if data.len() == NOTE_V2_SIZE && data[0..4] == NOTE_V2_MAGIC && PceNoteV2::unpack(data).is_ok()
    {
        let mut out = [0u8; NOTE_V2_SIZE];
        out.copy_from_slice(data);
        return Some(out);
    }
    if has_conflicting_pce_v2(data) {
        return None;
    }
    let (without_v2, trailer_note) = strip_pce_v2_trailer(data);
    if let Some(n) = trailer_note {
        return Some(n);
    }
    if let Some(s) = extract_embedded_pce_v2_section(without_v2) {
        let mut out = [0u8; NOTE_V2_SIZE];
        out.copy_from_slice(s);
        return Some(out);
    }
    None
}

#[cfg(feature = "signing")]
mod signing_pce {
    use super::*;
    use crate::binary::{strip_proof_trailer, BinaryError};
    use crate::receipt::ProofNoteSummary;
    use ed25519_dalek::{Signature, Signer, SigningKey, Verifier, VerifyingKey};
    use sha2::{Digest, Sha256};

    /// Compute a canonical SHA-256 digest of all executable & loadable code/data segments
    /// and security-critical headers of an ELF64, PE32+, or Mach-O 64 binary.
    ///
    /// Invariant to non-loadable `.note.cellproof` / `.note.cellproof.v2` sections and
    /// `CPRFTLR1` / `CPRFSIG2` trailers, while detecting ANY single-byte tamper in `.text`,
    /// `.rodata`, `.data`, entry point, or NX/PIE flags.
    pub fn compute_executable_image_digest(binary: &[u8]) -> Result<[u8; 32], BinaryError> {
        let (base, _) = strip_proof_trailer(binary);
        let mut h = Sha256::new();

        if base.len() >= 64 && &base[0..4] == b"\x7fELF" && base[4] == 2 && base[5] == 1 {
            h.update(b"CELLPROOF-ELF64-IMG-V2\0");
            h.update(&base[16..20]); // e_type, e_machine
            h.update(&base[24..32]); // e_entry

            let phoff = r_u64_le(base, 32).unwrap_or(0) as usize;
            let phentsize = r_u16_le(base, 54).unwrap_or(0) as usize;
            let phnum = r_u16_le(base, 56).unwrap_or(0) as usize;
            if phoff > 0 && phentsize >= 56 {
                for idx in 0..phnum {
                    let Some(ph) = phoff.checked_add(idx.saturating_mul(phentsize)) else {
                        break;
                    };
                    if ph + 56 > base.len() {
                        break;
                    }
                    let p_type = r_u32_le(base, ph).unwrap_or(0);
                    if matches!(p_type, 1 | 0x6474_e551 | 0x6474_e552) {
                        h.update(b"PH");
                        h.update(&base[ph..ph + 8]); // p_type, p_flags
                        h.update(&base[ph + 16..ph + 24]); // p_vaddr
                        h.update(&base[ph + 40..ph + 48]); // p_memsz
                        if p_type == 1 {
                            let p_off = r_u64_le(base, ph + 8).unwrap_or(0) as usize;
                            let p_filesz = r_u64_le(base, ph + 32).unwrap_or(0) as usize;
                            let seg_end = p_off.saturating_add(p_filesz);
                            let seg = base.get(p_off..seg_end).ok_or_else(|| {
                                BinaryError::new("MalformedElf", "PT_LOAD out of bounds")
                            })?;
                            h.update((seg.len() as u64).to_le_bytes());
                            if p_off < 64 {
                                // Real ELF64 PT_LOAD[0] maps offset 0 (including the 64B ELF header).
                                // Mask only the non-loadable section-table pointer fields `e_shoff`
                                // (40..48) and `e_shnum` (60..62) that change when appending
                                // non-SHF_ALLOC `.note.cellproof*` sections.
                                let hdr_end = seg_end.min(64);
                                let mut hdr_slice = [0u8; 64];
                                let slice_len = hdr_end - p_off;
                                hdr_slice[..slice_len].copy_from_slice(&base[p_off..hdr_end]);
                                for file_pos in (40usize..48).chain(60usize..62) {
                                    if file_pos >= p_off && file_pos < hdr_end {
                                        hdr_slice[file_pos - p_off] = 0;
                                    }
                                }
                                h.update(&hdr_slice[..slice_len]);
                                if seg_end > hdr_end {
                                    h.update(&base[hdr_end..seg_end]);
                                }
                            } else {
                                h.update(seg);
                            }
                        }
                    }
                }
            }

            let shoff = r_u64_le(base, 40).unwrap_or(0) as usize;
            let shentsize = r_u16_le(base, 58).unwrap_or(0) as usize;
            let shnum = r_u16_le(base, 60).unwrap_or(0) as usize;
            if shoff > 0 && shentsize >= 64 {
                for idx in 0..shnum {
                    let Some(sh) = shoff.checked_add(idx.saturating_mul(shentsize)) else {
                        break;
                    };
                    if sh + 64 > base.len() {
                        break;
                    }
                    let sh_type = r_u32_le(base, sh + 4).unwrap_or(0);
                    let sh_flags = r_u64_le(base, sh + 8).unwrap_or(0);
                    // Hash all SHF_ALLOC (0x2) non-NOBITS (sh_type != 8) sections (.text, .rodata, .data)
                    if (sh_flags & 0x2) != 0 && sh_type != 8 {
                        let sh_addr = r_u64_le(base, sh + 16).unwrap_or(0);
                        let sh_offset = r_u64_le(base, sh + 24).unwrap_or(0) as usize;
                        let sh_size = r_u64_le(base, sh + 32).unwrap_or(0) as usize;
                        let bytes = base
                            .get(sh_offset..sh_offset.saturating_add(sh_size))
                            .ok_or_else(|| {
                                BinaryError::new("MalformedElf", "SHF_ALLOC section out of bounds")
                            })?;
                        h.update(b"SH");
                        h.update(sh_type.to_le_bytes());
                        h.update(sh_flags.to_le_bytes());
                        h.update(sh_addr.to_le_bytes());
                        h.update((bytes.len() as u64).to_le_bytes());
                        h.update(bytes);
                    }
                }
            }
            return Ok(h.finalize().into());
        }

        if base.len() >= 0x40 && &base[0..2] == b"MZ" {
            let pe_off = r_u32_le(base, 0x3c)
                .ok_or_else(|| BinaryError::new("MalformedPe", "pe_off"))?
                as usize;
            if base.get(pe_off..pe_off + 4) != Some(b"PE\0\0") {
                return Err(BinaryError::new("MalformedPe", "missing PE signature"));
            }
            let coff = pe_off + 4;
            let num_sec = r_u16_le(base, coff + 2).unwrap_or(0) as usize;
            let opt_sz = r_u16_le(base, coff + 16).unwrap_or(0) as usize;
            let opt = coff + 20;
            if opt + 72 > base.len() || opt.checked_add(opt_sz).is_none_or(|e| e > base.len()) {
                return Err(BinaryError::new("MalformedPe", "truncated opt header"));
            }
            h.update(b"CELLPROOF-PE64-IMG-V2\0");
            h.update(&base[coff..coff + 2]); // machine
            h.update(&base[opt + 16..opt + 32]); // entry_rva + image_base
            h.update(&base[opt + 60..opt + 64]); // SizeOfHeaders
            h.update(&base[opt + 70..opt + 72]); // dll_chars (NX/ASLR/CFG)
            if opt_sz > 112 {
                // Hash DataDirectory table (imports, exports, TLS callbacks, LoadConfig, etc.)
                h.update(b"PEDD");
                h.update(&base[opt + 112..opt + opt_sz]);
            }

            let sec_start = opt + opt_sz;
            for i in 0..num_sec.min(128) {
                let s = sec_start + i * 40;
                if s + 40 > base.len() {
                    break;
                }
                let name = fixed_name(&base[s..s + 8]);
                let chars = r_u32_le(base, s + 36).unwrap_or(0);
                if name == b".cprf" || name == b".cprfv2" || name == b".note.ce" {
                    if (chars & 0x2000_0000) != 0 {
                        return Err(BinaryError::new(
                            "SecurityRefused",
                            "executable CPRF note section forbidden in PE32+",
                        ));
                    }
                    continue;
                }
                let vaddr = r_u32_le(base, s + 12).unwrap_or(0);
                let raw_sz = r_u32_le(base, s + 16).unwrap_or(0) as usize;
                let raw_ptr = r_u32_le(base, s + 20).unwrap_or(0) as usize;
                let sec_bytes = if raw_sz > 0 {
                    let end = raw_ptr.checked_add(raw_sz).ok_or_else(|| {
                        BinaryError::new("MalformedPe", "PE section offset overflow")
                    })?;
                    base.get(raw_ptr..end).ok_or_else(|| {
                        BinaryError::new("MalformedPe", "PE section raw data out of bounds")
                    })?
                } else {
                    &[]
                };
                h.update(b"PESEC");
                h.update(name);
                h.update(vaddr.to_le_bytes());
                h.update(chars.to_le_bytes());
                h.update((sec_bytes.len() as u64).to_le_bytes());
                h.update(sec_bytes);
            }
            return Ok(h.finalize().into());
        }

        if base.len() >= 32 && base[0..4] == [0xcf, 0xfa, 0xed, 0xfe] {
            h.update(b"CELLPROOF-MACHO64-IMG-V2\0");
            hash_single_macho64_slice(&mut h, base)?;
            return Ok(h.finalize().into());
        }

        if base.len() >= 8 && base[0..4] == [0xca, 0xfe, 0xba, 0xbe] {
            let nfat = r_u32_be(base, 4)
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
            if header_end > base.len() {
                return Err(BinaryError::new(
                    "MalformedMachO",
                    "truncated Fat Mach-O arch table",
                ));
            }
            let mut ranges: Vec<(usize, usize)> = Vec::with_capacity(nfat);
            h.update(b"CELLPROOF-FATMACHO64-IMG-V2\0");
            h.update((nfat as u32).to_le_bytes());
            for i in 0..nfat {
                let entry = 8 + i * 20;
                let cputype = r_u32_be(base, entry)
                    .ok_or_else(|| BinaryError::new("MalformedMachO", "fat cputype"))?;
                let cpusubtype = r_u32_be(base, entry + 4)
                    .ok_or_else(|| BinaryError::new("MalformedMachO", "fat cpusubtype"))?;
                let off = r_u32_be(base, entry + 8)
                    .ok_or_else(|| BinaryError::new("MalformedMachO", "fat offset"))?
                    as usize;
                let sz = r_u32_be(base, entry + 12)
                    .ok_or_else(|| BinaryError::new("MalformedMachO", "fat size"))?
                    as usize;
                let end = off.checked_add(sz).ok_or_else(|| {
                    BinaryError::new("MalformedMachO", "Fat Mach-O slice offset overflow")
                })?;
                if off < header_end || sz < 32 || end > base.len() {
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
                let slice = &base[off..end];
                if slice[0..4] != [0xcf, 0xfa, 0xed, 0xfe] {
                    return Err(BinaryError::new(
                        "MalformedMachO",
                        format!("Fat Mach-O slice {i} is not 64-bit LE Mach-O"),
                    ));
                }
                h.update(b"FATSLICE");
                h.update(cputype.to_le_bytes());
                h.update(cpusubtype.to_le_bytes());
                h.update((sz as u64).to_le_bytes());
                hash_single_macho64_slice(&mut h, slice)?;
            }
            return Ok(h.finalize().into());
        }

        Err(BinaryError::new(
            "UnsupportedBinaryFormat",
            "cannot compute PCE executable image digest for unrecognized binary format",
        ))
    }

    fn hash_single_macho64_slice(h: &mut Sha256, slice: &[u8]) -> Result<(), BinaryError> {
        if slice.len() < 32 || slice[0..4] != [0xcf, 0xfa, 0xed, 0xfe] {
            return Err(BinaryError::new("MalformedMachO", "not a Mach-O 64 slice"));
        }
        h.update(&slice[4..16]); // cputype, cpusubtype, filetype
        h.update(&slice[24..28]); // flags (PIE, NX)

        let ncmds = r_u32_le(slice, 16).unwrap_or(0) as usize;
        let mut off = 32usize;
        for _ in 0..ncmds.min(1024) {
            if off + 8 > slice.len() {
                break;
            }
            let cmd = r_u32_le(slice, off).unwrap_or(0);
            let cmdsize = r_u32_le(slice, off + 4).unwrap_or(0) as usize;
            if cmdsize < 8 || off + cmdsize > slice.len() {
                break;
            }
            if cmd == 0x19 && cmdsize >= 72 {
                h.update(b"MSEG");
                h.update(fixed_name(&slice[off + 8..off + 24])); // segname
                h.update(&slice[off + 24..off + 40]); // vmaddr, vmsize
                h.update(&slice[off + 56..off + 64]); // maxprot, initprot
                let nsects = r_u32_le(slice, off + 64).unwrap_or(0) as usize;
                let mut s_off = off + 72;
                for _ in 0..nsects.min(256) {
                    if s_off + 80 > off + cmdsize {
                        break;
                    }
                    let sectname = fixed_name(&slice[s_off..s_off + 16]);
                    let segname = fixed_name(&slice[s_off + 16..s_off + 32]);
                    let flags = r_u32_le(slice, s_off + 64).unwrap_or(0);
                    if sectname == b"__cellproof" || sectname == b"__cellproof_v2" {
                        if (flags & 0x8000_0400) != 0 {
                            return Err(BinaryError::new(
                                "SecurityRefused",
                                "executable instructions forbidden in __cellproof section",
                            ));
                        }
                        s_off += 80;
                        continue;
                    }
                    let addr = r_u64_le(slice, s_off + 32).unwrap_or(0);
                    let size = r_u64_le(slice, s_off + 40).unwrap_or(0) as usize;
                    let foff = r_u32_le(slice, s_off + 48).unwrap_or(0) as usize;
                    let is_zerofill = matches!(flags & 0xff, 0x01 | 0x12);
                    let sec_bytes = if size > 0 && !is_zerofill {
                        let end = foff.checked_add(size).ok_or_else(|| {
                            BinaryError::new("MalformedMachO", "Mach-O section offset overflow")
                        })?;
                        slice.get(foff..end).ok_or_else(|| {
                            BinaryError::new(
                                "MalformedMachO",
                                "Mach-O section file range out of bounds",
                            )
                        })?
                    } else {
                        &[]
                    };
                    h.update(b"MSEC");
                    h.update(segname);
                    h.update(sectname);
                    h.update(addr.to_le_bytes());
                    h.update(flags.to_le_bytes());
                    h.update((sec_bytes.len() as u64).to_le_bytes());
                    h.update(sec_bytes);
                    s_off += 80;
                }
            } else if matches!(
                cmd,
                0x05 | 0x0c
                    | 0x0d
                    | 0x0e
                    | 0x20
                    | 0x8000_0018
                    | 0x8000_001f
                    | 0x8000_0023
                    | 0x8000_0028
            ) {
                // Hash LC_UNIXTHREAD, LC_MAIN, and dynamic linker/library load commands
                h.update(b"MCMD");
                h.update(cmd.to_le_bytes());
                h.update((cmdsize as u32).to_le_bytes());
                h.update(&slice[off + 8..off + cmdsize]);
            }
            off += cmdsize;
        }
        Ok(())
    }

    fn signing_payload(raw_note: &[u8; NOTE_V2_SIZE]) -> [u8; 17 + 128] {
        let mut msg = [0u8; 17 + 128];
        msg[0..17].copy_from_slice(PCE_SIGNING_DOMAIN);
        msg[17..145].copy_from_slice(&raw_note[0..128]);
        msg
    }

    /// Sign an ELF64, PE32+, or Mach-O 64 binary with an Ed25519 `CPRF` v2 Proof-Carrying
    /// Executable attestation binding its proof summary to `code_image_sha256`.
    pub fn sign_binary_pce_v2(
        binary: &[u8],
        summary: &ProofNoteSummary,
        signing_key: &SigningKey,
    ) -> Result<Vec<u8>, BinaryError> {
        let code_image_sha256 = compute_executable_image_digest(binary)?;
        let pubkey = signing_key.verifying_key().to_bytes();

        let mut note = PceNoteV2 {
            version: NOTE_V2_VERSION,
            assurance_level: summary.assurance_level,
            anticheat_passed: summary.anticheat_passed,
            vacuity_passed: summary.vacuity_passed,
            has_residuals: summary.has_residuals,
            proved_count: summary.proved_count,
            total_count: summary.total_count,
            receipt_sha256: summary.receipt_sha256,
            spec_sha256_prefix: summary.spec_sha256_prefix,
            code_image_sha256,
            signer_pubkey: pubkey,
            signature: [0u8; 64],
        };
        let mut raw = note
            .pack()
            .map_err(|e| BinaryError::new(e.code, e.detail))?;
        let msg = signing_payload(&raw);
        let sig: Signature = signing_key.sign(&msg);
        note.signature = sig.to_bytes();
        raw[128..192].copy_from_slice(&note.signature);

        embed_binary_pce_v2(binary, &raw).map_err(|e| BinaryError::new(e.code, e.detail))
    }

    /// **CellOS ELF Loader Exec Gate (`#![no_std]`) with Key Revocation List support:**
    /// Cryptographically verifies a Proof-Carrying Executable before mapping/executing it:
    /// 1. Extracts 192-byte `CPRF` v2 attestation (`MissingPceAttestation` if absent),
    /// 2. Rejects any `signer_pubkey` listed in `revoked_pubkeys` (`RevokedPceSigner`, overrides trust),
    /// 3. Confirms `signer_pubkey` is in `trusted_pubkeys` (`UntrustedPceSigner`),
    /// 4. Verifies Ed25519 signature over `CELLPROOF-PCE-V2\0 || payload[0..128]` (`InvalidPceSignature`),
    /// 5. Recomputes live `code_image_sha256` and rejects any modified instruction/header (`CodeImageTampered`),
    /// 6. Enforces `allow_partial` and `min_assurance` policy (`PartialNotAdmitted` / `InsufficientAssurance`).
    pub fn verify_pce_at_exec_with_revocation(
        binary: &[u8],
        trusted_pubkeys: &[[u8; 32]],
        revoked_pubkeys: &[[u8; 32]],
        min_assurance: Option<&str>,
        allow_partial: bool,
    ) -> Result<PceNoteV2, BinaryError> {
        if has_conflicting_pce_v2(binary) {
            return Err(BinaryError::new(
                "AmbiguousPceAttestation",
                "binary carries conflicting embedded section and CPRFSIG2 trailer attestations",
            ));
        }
        let raw = extract_binary_pce_v2(binary).ok_or_else(|| {
            BinaryError::new(
                "MissingPceAttestation",
                "binary lacks signed CPRF v2 Proof-Carrying Executable attestation",
            )
        })?;
        let note = PceNoteV2::unpack(&raw).map_err(|e| BinaryError::new(e.code, e.detail))?;

        if revoked_pubkeys.iter().any(|k| k == &note.signer_pubkey) {
            return Err(BinaryError::new(
                "RevokedPceSigner",
                "CPRF v2 signer public key has been revoked",
            ));
        }

        if !trusted_pubkeys.iter().any(|k| k == &note.signer_pubkey) {
            return Err(BinaryError::new(
                "UntrustedPceSigner",
                "CPRF v2 signer public key is not in trusted_pubkeys",
            ));
        }

        let vk = VerifyingKey::from_bytes(&note.signer_pubkey)
            .map_err(|_| BinaryError::new("InvalidPceSignature", "malformed Ed25519 pubkey"))?;
        let sig = Signature::from_bytes(&note.signature);
        let msg = signing_payload(&raw);
        vk.verify(&msg, &sig).map_err(|_| {
            BinaryError::new(
                "InvalidPceSignature",
                "Ed25519 signature verification failed for CPRF v2 attestation",
            )
        })?;

        let live_digest = compute_executable_image_digest(binary)?;
        if live_digest != note.code_image_sha256 {
            return Err(BinaryError::new(
                "CodeImageTampered",
                "executable code/segments modified after Ed25519 PCE v2 signing",
            ));
        }

        if note.assurance_level == "PartialVerified" && !allow_partial {
            return Err(BinaryError::new(
                "PartialNotAdmitted",
                "PCE binary is PartialVerified and allow_partial=false",
            ));
        }
        if let Some(req) = min_assurance {
            let req_c = assurance_code(req).ok_or_else(|| {
                BinaryError::new("InvalidInvariant", format!("unknown min_assurance {req}"))
            })?;
            let got_c = assurance_code(note.assurance_level).unwrap_or(0);
            if got_c < req_c {
                return Err(BinaryError::new(
                    "InsufficientAssurance",
                    format!("PCE assurance {} < required {req}", note.assurance_level),
                ));
            }
        }
        Ok(note)
    }

    /// **CellOS ELF Loader Exec Gate (`#![no_std]`):**
    /// Backward-compatible wrapper around `verify_pce_at_exec_with_revocation` with an empty
    /// revocation list.
    pub fn verify_pce_at_exec(
        binary: &[u8],
        trusted_pubkeys: &[[u8; 32]],
        min_assurance: Option<&str>,
        allow_partial: bool,
    ) -> Result<PceNoteV2, BinaryError> {
        verify_pce_at_exec_with_revocation(
            binary,
            trusted_pubkeys,
            &[],
            min_assurance,
            allow_partial,
        )
    }
}

#[cfg(feature = "signing")]
pub use signing_pce::{
    compute_executable_image_digest, sign_binary_pce_v2, verify_pce_at_exec,
    verify_pce_at_exec_with_revocation,
};

#[cfg(all(test, feature = "signing"))]
mod tests {
    use super::*;
    use crate::binary::{embed_binary_proof_note, extract_binary_proof_note, inspect_binary};
    use crate::receipt::{pack_elf_note_raw, unpack_elf_note};
    use alloc::vec;
    use ed25519_dalek::SigningKey;

    fn mk_elf64(machine: u16, code: &[u8]) -> (Vec<u8>, usize) {
        let mut buf = vec![0u8; 64];
        buf[0..4].copy_from_slice(b"\x7fELF");
        buf[4] = 2;
        buf[5] = 1;
        buf[6] = 1;
        buf[16..18].copy_from_slice(&3u16.to_le_bytes());
        buf[18..20].copy_from_slice(&machine.to_le_bytes());
        buf[20..24].copy_from_slice(&1u32.to_le_bytes());
        buf[52..54].copy_from_slice(&64u16.to_le_bytes());
        buf[58..60].copy_from_slice(&64u16.to_le_bytes());
        buf[60..62].copy_from_slice(&3u16.to_le_bytes());
        buf[62..64].copy_from_slice(&2u16.to_le_bytes());

        let text_off = buf.len();
        buf.extend_from_slice(code);

        let mut shstrtab = vec![0u8];
        let n_text = shstrtab.len() as u32;
        shstrtab.extend_from_slice(b".text\0");
        let n_shstr = shstrtab.len() as u32;
        shstrtab.extend_from_slice(b".shstrtab\0");
        let shstr_off = buf.len();
        buf.extend_from_slice(&shstrtab);

        let shoff = buf.len();
        buf[40..48].copy_from_slice(&(shoff as u64).to_le_bytes());
        let mk_sh = |name: u32, ty: u32, flags: u64, addr: u64, off: usize, sz: usize| {
            let mut h = [0u8; 64];
            h[0..4].copy_from_slice(&name.to_le_bytes());
            h[4..8].copy_from_slice(&ty.to_le_bytes());
            h[8..16].copy_from_slice(&flags.to_le_bytes());
            h[16..24].copy_from_slice(&addr.to_le_bytes());
            h[24..32].copy_from_slice(&(off as u64).to_le_bytes());
            h[32..40].copy_from_slice(&(sz as u64).to_le_bytes());
            h
        };
        buf.extend_from_slice(&[0u8; 64]);
        buf.extend_from_slice(&mk_sh(n_text, 1, 0x6, 0x1000, text_off, code.len()));
        buf.extend_from_slice(&mk_sh(n_shstr, 3, 0, 0, shstr_off, shstrtab.len()));
        (buf, text_off)
    }

    fn mk_pe64(code: &[u8]) -> (Vec<u8>, usize) {
        let mut buf = vec![0u8; 0x200];
        buf[0..2].copy_from_slice(b"MZ");
        let pe_off = 0x80usize;
        buf[0x3c..0x40].copy_from_slice(&(pe_off as u32).to_le_bytes());
        buf[pe_off..pe_off + 4].copy_from_slice(b"PE\0\0");
        let coff = pe_off + 4;
        buf[coff..coff + 2].copy_from_slice(&0x8664u16.to_le_bytes());
        buf[coff + 2..coff + 4].copy_from_slice(&1u16.to_le_bytes());
        buf[coff + 16..coff + 18].copy_from_slice(&240u16.to_le_bytes());
        let opt = coff + 20;
        buf[opt..opt + 2].copy_from_slice(&0x020bu16.to_le_bytes());
        buf[opt + 70..opt + 72].copy_from_slice(&(0x0040u16 | 0x0100 | 0x4000).to_le_bytes());
        let sec = opt + 240;
        buf[sec..sec + 5].copy_from_slice(b".text");
        buf[sec + 8..sec + 12].copy_from_slice(&(code.len() as u32).to_le_bytes());
        buf[sec + 12..sec + 16].copy_from_slice(&0x1000u32.to_le_bytes());
        buf[sec + 16..sec + 20].copy_from_slice(&(code.len() as u32).to_le_bytes());
        buf[sec + 20..sec + 24].copy_from_slice(&0x200u32.to_le_bytes());
        buf[sec + 36..sec + 40].copy_from_slice(&0x6000_0020u32.to_le_bytes());
        let text_off = buf.len();
        buf.extend_from_slice(code);
        (buf, text_off)
    }

    #[test]
    fn pce_v2_signs_and_verifies_elf64_riscv64_pe64_and_blocks_tamper_or_transplant() {
        let sk = SigningKey::from_bytes(&[0x55u8; 32]);
        let pk = sk.verifying_key().to_bytes();
        let other_pk = SigningKey::from_bytes(&[0x99u8; 32])
            .verifying_key()
            .to_bytes();

        let v1_raw =
            pack_elf_note_raw("V3", true, true, false, 3, 3, &[0x11; 32], &[0x22; 16]).unwrap();
        let summary = unpack_elf_note(&v1_raw).unwrap();

        // 1. RISC-V 64 ELF64 (CellOS target) with BOTH v1 and signed v2 notes
        let (rv_elf, text_off) = mk_elf64(243, &[0x33, 0x05, 0xb5, 0x00, 0x82, 0x80]);
        let rv_with_v1 = embed_binary_proof_note(&rv_elf, &v1_raw).unwrap();
        let rv_signed = sign_binary_pce_v2(&rv_with_v1, &summary, &sk).unwrap();

        // Both v1 and v2 are readable and pass CellOS loader gate!
        assert_eq!(extract_binary_proof_note(&rv_signed), Some(v1_raw));
        let verified = verify_pce_at_exec(&rv_signed, &[pk], Some("V3"), false).unwrap();
        assert_eq!(verified.assurance_level, "V3");
        assert_eq!(verified.signer_pubkey, pk);

        // Single-byte `.text` instruction patch MUST fail with CodeImageTampered!
        let mut tampered_code = rv_signed.clone();
        tampered_code[text_off] ^= 0x01;
        assert_eq!(
            verify_pce_at_exec(&tampered_code, &[pk], Some("V3"), false)
                .unwrap_err()
                .code,
            "CodeImageTampered"
        );

        // Transplanting signed v2 note onto a DIFFERENT binary MUST fail with CodeImageTampered!
        let (other_elf, _) = mk_elf64(243, &[0x33, 0x05, 0xb5, 0x40, 0x82, 0x80]);
        let stolen_note = extract_binary_pce_v2(&rv_signed).unwrap();
        let transplanted = embed_binary_pce_v2(&other_elf, &stolen_note).unwrap();
        assert_eq!(
            verify_pce_at_exec(&transplanted, &[pk], Some("V3"), false)
                .unwrap_err()
                .code,
            "CodeImageTampered"
        );

        // Untrusted signer key MUST fail with UntrustedPceSigner!
        assert_eq!(
            verify_pce_at_exec(&rv_signed, &[other_pk], Some("V3"), false)
                .unwrap_err()
                .code,
            "UntrustedPceSigner"
        );

        // Assurance gate V4 > V3 MUST fail with InsufficientAssurance!
        assert_eq!(
            verify_pce_at_exec(&rv_signed, &[pk], Some("V4"), false)
                .unwrap_err()
                .code,
            "InsufficientAssurance"
        );

        // 2. PE32+ x86_64 with v1 trailer + v2 CPRFSIG2 trailer coexisting cleanly
        let (pe, pe_text_off) = mk_pe64(&[0x48, 0x89, 0xc8, 0x48, 0x01, 0xd0, 0xc3]);
        let pe_v1 = embed_binary_proof_note(&pe, &v1_raw).unwrap();
        let pe_signed = sign_binary_pce_v2(&pe_v1, &summary, &sk).unwrap();
        assert_eq!(extract_binary_proof_note(&pe_signed), Some(v1_raw));
        assert!(inspect_binary(&pe_signed).is_ok());
        assert!(verify_pce_at_exec(&pe_signed, &[pk], Some("V3"), false).is_ok());

        let mut pe_tampered = pe_signed.clone();
        pe_tampered[pe_text_off] ^= 0xff;
        assert_eq!(
            verify_pce_at_exec(&pe_tampered, &[pk], Some("V3"), false)
                .unwrap_err()
                .code,
            "CodeImageTampered"
        );
    }

    fn mk_thin_macho64(cputype: u32, code: &[u8]) -> (Vec<u8>, usize) {
        let text_off = 32 + 72 + 80;
        let mut buf = vec![0u8; text_off];
        buf[0..4].copy_from_slice(&[0xcf, 0xfa, 0xed, 0xfe]);
        buf[4..8].copy_from_slice(&cputype.to_le_bytes());
        buf[12..16].copy_from_slice(&2u32.to_le_bytes());
        buf[16..20].copy_from_slice(&1u32.to_le_bytes());
        buf[20..24].copy_from_slice(&152u32.to_le_bytes());
        buf[24..28].copy_from_slice(&0x0020_0001u32.to_le_bytes());
        let seg = 32usize;
        buf[seg..seg + 4].copy_from_slice(&0x19u32.to_le_bytes());
        buf[seg + 4..seg + 8].copy_from_slice(&152u32.to_le_bytes());
        buf[seg + 8..seg + 14].copy_from_slice(b"__TEXT");
        buf[seg + 64..seg + 68].copy_from_slice(&1u32.to_le_bytes());
        let sec = seg + 72;
        buf[sec..sec + 6].copy_from_slice(b"__text");
        buf[sec + 16..sec + 22].copy_from_slice(b"__TEXT");
        buf[sec + 32..sec + 40].copy_from_slice(&0x1000u64.to_le_bytes());
        buf[sec + 40..sec + 48].copy_from_slice(&(code.len() as u64).to_le_bytes());
        buf[sec + 48..sec + 52].copy_from_slice(&(text_off as u32).to_le_bytes());
        buf[sec + 64..sec + 68].copy_from_slice(&0x8000_0000u32.to_le_bytes());
        buf.extend_from_slice(code);
        (buf, text_off)
    }

    #[test]
    fn pce_v2_fat_macho_hashes_all_slices_and_detects_secondary_slice_tamper() {
        let sk = SigningKey::from_bytes(&[0x42u8; 32]);
        let pk = sk.verifying_key().to_bytes();
        let v1_raw =
            pack_elf_note_raw("V3", true, true, false, 1, 1, &[0xaa; 32], &[0xbb; 16]).unwrap();
        let summary = unpack_elf_note(&v1_raw).unwrap();

        let (x86_slice, x86_text_rel) =
            mk_thin_macho64(0x0100_0007, &[0x48, 0x89, 0xf8, 0x48, 0x01, 0xf0, 0xc3]);
        let (arm_slice, arm_text_rel) = mk_thin_macho64(
            0x0100_000c,
            &[0x00, 0x00, 0x01, 0x8b, 0xc0, 0x03, 0x5f, 0xd6],
        );

        let s0_off = 8 + 2 * 20;
        let s1_off = s0_off + x86_slice.len();
        let mut fat = vec![0u8; s0_off];
        fat[0..4].copy_from_slice(&[0xca, 0xfe, 0xba, 0xbe]);
        fat[4..8].copy_from_slice(&2u32.to_be_bytes());
        // Slice 0: x86_64
        fat[8..12].copy_from_slice(&0x0100_0007u32.to_be_bytes());
        fat[16..20].copy_from_slice(&(s0_off as u32).to_be_bytes());
        fat[20..24].copy_from_slice(&(x86_slice.len() as u32).to_be_bytes());
        // Slice 1: arm64
        fat[28..32].copy_from_slice(&0x0100_000cu32.to_be_bytes());
        fat[36..40].copy_from_slice(&(s1_off as u32).to_be_bytes());
        fat[40..44].copy_from_slice(&(arm_slice.len() as u32).to_be_bytes());
        fat.extend_from_slice(&x86_slice);
        fat.extend_from_slice(&arm_slice);

        let signed = sign_binary_pce_v2(&fat, &summary, &sk).unwrap();
        assert!(verify_pce_at_exec(&signed, &[pk], Some("V3"), false).is_ok());

        // Single-byte flip in slice 1 (arm64) MUST fail closed with CodeImageTampered!
        let mut tampered_s1 = signed.clone();
        tampered_s1[s1_off + arm_text_rel] ^= 0x01;
        assert_eq!(
            verify_pce_at_exec(&tampered_s1, &[pk], Some("V3"), false)
                .unwrap_err()
                .code,
            "CodeImageTampered"
        );

        // Single-byte flip in slice 0 (x86_64) MUST also fail closed with CodeImageTampered!
        let mut tampered_s0 = signed.clone();
        tampered_s0[s0_off + x86_text_rel] ^= 0x01;
        assert_eq!(
            verify_pce_at_exec(&tampered_s0, &[pk], Some("V3"), false)
                .unwrap_err()
                .code,
            "CodeImageTampered"
        );

        // Overlapping Fat Mach-O slices MUST fail closed with MalformedMachO!
        let mut overlap = fat.clone();
        overlap[36..40].copy_from_slice(&(s0_off as u32).to_be_bytes());
        assert_eq!(
            compute_executable_image_digest(&overlap).unwrap_err().code,
            "MalformedMachO"
        );

        // Revoked PCE signer MUST fail closed even when still in trusted_pubkeys!
        assert_eq!(
            verify_pce_at_exec_with_revocation(&signed, &[pk], &[pk], Some("V3"), false)
                .unwrap_err()
                .code,
            "RevokedPceSigner"
        );
    }

    #[test]
    fn pce_v2_rejects_conflicting_dual_attestation() {
        let sk = SigningKey::from_bytes(&[0x51u8; 32]);
        let pk = sk.verifying_key().to_bytes();
        let v1_raw =
            pack_elf_note_raw("V3", true, true, false, 1, 1, &[0x11; 32], &[0x22; 16]).unwrap();
        let summary = unpack_elf_note(&v1_raw).unwrap();

        // Build minimal ELF64 with .note.cellproof.v2 embedded via sign_binary_pce_v2
        let mut elf = vec![0u8; 64];
        elf[0..4].copy_from_slice(b"\x7fELF");
        elf[4] = 2;
        elf[5] = 1;
        elf[6] = 1;
        elf[16..18].copy_from_slice(&3u16.to_le_bytes());
        elf[18..20].copy_from_slice(&62u16.to_le_bytes());
        let signed = sign_binary_pce_v2(&elf, &summary, &sk).unwrap();
        assert!(verify_pce_at_exec(&signed, &[pk], Some("V3"), false).is_ok());

        // Append a conflicting forged CPRFSIG2 trailer when an embedded ELF note also exists
        let mut dual = signed.clone();
        let orig_len = dual.len() as u64;
        let mut forged_note = [0u8; NOTE_V2_SIZE];
        forged_note[0..4].copy_from_slice(b"CPRF");
        forged_note[4] = NOTE_V2_VERSION;
        dual.extend_from_slice(&forged_note);
        dual.extend_from_slice(&PCE_TRAILER_MAGIC);
        dual.extend_from_slice(&orig_len.to_le_bytes());

        // When signed already used trailer (because elf had no shoff), test with ELF containing section header:
        let _ = dual;
        // Build ELF with valid section header so sign_binary_pce_v2 embeds `.note.cellproof.v2` section
        let mut elf_sh = vec![0u8; 64 + 16 + 128];
        elf_sh[0..4].copy_from_slice(b"\x7fELF");
        elf_sh[4] = 2;
        elf_sh[5] = 1;
        elf_sh[6] = 1;
        elf_sh[16..18].copy_from_slice(&3u16.to_le_bytes());
        elf_sh[18..20].copy_from_slice(&62u16.to_le_bytes());
        let shstr_off = 64u64;
        elf_sh[64..75].copy_from_slice(b"\0.shstrtab\0");
        let shoff = 80u64;
        elf_sh[40..48].copy_from_slice(&shoff.to_le_bytes());
        elf_sh[58..60].copy_from_slice(&64u16.to_le_bytes());
        elf_sh[60..62].copy_from_slice(&2u16.to_le_bytes());
        elf_sh[62..64].copy_from_slice(&1u16.to_le_bytes());
        // Section 1: .shstrtab
        let sh1 = shoff as usize + 64;
        elf_sh[sh1..sh1 + 4].copy_from_slice(&1u32.to_le_bytes());
        elf_sh[sh1 + 4..sh1 + 8].copy_from_slice(&3u32.to_le_bytes()); // SHT_STRTAB
        elf_sh[sh1 + 24..sh1 + 32].copy_from_slice(&shstr_off.to_le_bytes());
        elf_sh[sh1 + 32..sh1 + 40].copy_from_slice(&11u64.to_le_bytes());

        let embedded = sign_binary_pce_v2(&elf_sh, &summary, &sk).unwrap();
        assert!(verify_pce_at_exec(&embedded, &[pk], Some("V3"), false).is_ok());

        // Construct a syntactically valid conflicting second CPRF v2 note (different key) and append as trailer
        let sk2 = SigningKey::from_bytes(&[0x52u8; 32]);
        let other_note = PceNoteV2 {
            version: NOTE_V2_VERSION,
            assurance_level: summary.assurance_level,
            anticheat_passed: true,
            vacuity_passed: true,
            has_residuals: false,
            proved_count: 1,
            total_count: 1,
            receipt_sha256: [0x99; 32],
            spec_sha256_prefix: summary.spec_sha256_prefix,
            code_image_sha256: [0x88; 32],
            signer_pubkey: sk2.verifying_key().to_bytes(),
            signature: [0x77; 64],
        }
        .pack()
        .unwrap();

        let mut conflicting = embedded.clone();
        let emb_len = conflicting.len() as u64;
        conflicting.extend_from_slice(&other_note);
        conflicting.extend_from_slice(&PCE_TRAILER_MAGIC);
        conflicting.extend_from_slice(&emb_len.to_le_bytes());
        assert_eq!(
            verify_pce_at_exec(&conflicting, &[pk], Some("V3"), false)
                .unwrap_err()
                .code,
            "AmbiguousPceAttestation"
        );
    }
}
