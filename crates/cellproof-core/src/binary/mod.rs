// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Pure Safe-Rust (`#![no_std]` + `alloc`, `#![forbid(unsafe_code)]`, 0 external deps)
//! multi-format binary parser, target triple resolver, security hardening inspector,
//! and cross-format 64-byte `CPRF` proof-note codec for ELF64, PE32+ (COFF), and Mach-O 64.

use alloc::format;
use alloc::string::String;
use alloc::vec::Vec;

use crate::receipt::{
    extract_elf64_proof_note, unpack_elf_note, ProofNoteSummary, ReceiptError, NOTE_MAGIC,
    NOTE_SIZE,
};

/// 8-byte trailer magic appended after the 64-byte `CPRF` proof note for universal
/// post-link embedding across ELF64, PE32+, and Mach-O 64 binaries.
mod dwarf;
mod elf64;
mod macho64;
mod pe64;

pub use dwarf::{resolve_binary_addr_line, resolve_debug_line_addr, DwarfLineLocation};
use elf64::{parse_elf64, try_embed_elf64_note_section};
use macho64::{
    extract_macho64_cprf_section, parse_macho64, select_macho_slice,
    try_overwrite_macho64_cprf_section,
};
use pe64::{extract_pe64_cprf_section, parse_pe64, try_overwrite_pe64_cprf_section};

pub const PROOF_TRAILER_MAGIC: [u8; 8] = *b"CPRFTLR1";

/// Total byte size of the universal proof note trailer:
/// 64-byte `CPRF` note + 8-byte `CPRFTLR1` magic + 8-byte little-endian original binary length.
pub const PROOF_TRAILER_LEN: usize = NOTE_SIZE + 8 + 8;

const BANNED_UNSAFE_IMPORTS: &[&str] = &["gets", "mktemp", "sprintf", "vsprintf"];

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[cfg_attr(feature = "receipt-json", derive(serde::Serialize, serde::Deserialize))]
pub enum BinaryFormat {
    Elf64,
    Pe64,
    MachO64,
}

impl BinaryFormat {
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Elf64 => "elf64",
            Self::Pe64 => "pe64",
            Self::MachO64 => "macho64",
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[cfg_attr(feature = "receipt-json", derive(serde::Serialize, serde::Deserialize))]
pub enum BinaryArch {
    X86_64,
    Aarch64,
    Riscv64,
    Unknown(u32),
}

impl BinaryArch {
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::X86_64 => "x86_64",
            Self::Aarch64 => "aarch64",
            Self::Riscv64 => "riscv64",
            Self::Unknown(_) => "unknown",
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[cfg_attr(feature = "receipt-json", derive(serde::Serialize, serde::Deserialize))]
pub enum TargetOs {
    Linux,
    Windows,
    MacOs,
    CellOs,
}

impl TargetOs {
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Linux => "linux",
            Self::Windows => "windows",
            Self::MacOs => "macos",
            Self::CellOs => "cellos",
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[cfg_attr(feature = "receipt-json", derive(serde::Serialize, serde::Deserialize))]
pub enum TargetAbiEnv {
    Musl,
    Gnu,
    GnuLlvm,
    Msvc,
    None,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[cfg_attr(feature = "receipt-json", derive(serde::Serialize, serde::Deserialize))]
pub enum CallingAbi {
    SysVAmd64,
    Win64,
    Aapcs64,
    Riscv64Lp64,
    Unknown,
}

impl CallingAbi {
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::SysVAmd64 => "sysv-amd64",
            Self::Win64 => "win64",
            Self::Aapcs64 => "aapcs64",
            Self::Riscv64Lp64 => "riscv64-lp64",
            Self::Unknown => "unknown",
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[cfg_attr(feature = "receipt-json", derive(serde::Serialize, serde::Deserialize))]
pub struct TargetTriple {
    pub arch: BinaryArch,
    pub os: TargetOs,
    pub env: TargetAbiEnv,
}

impl TargetTriple {
    pub fn parse(input: &str) -> Result<Self, &'static str> {
        let norm = input.trim().to_ascii_lowercase();
        match norm.as_str() {
            "windows-x64" | "win-x64" | "x86_64-pc-windows-gnu" | "x86_64-windows-gnu" => {
                Ok(Self {
                    arch: BinaryArch::X86_64,
                    os: TargetOs::Windows,
                    env: TargetAbiEnv::Gnu,
                })
            }
            "x86_64-pc-windows-gnullvm" => Ok(Self {
                arch: BinaryArch::X86_64,
                os: TargetOs::Windows,
                env: TargetAbiEnv::GnuLlvm,
            }),
            "x86_64-pc-windows-msvc" | "x86_64-windows-msvc" => Ok(Self {
                arch: BinaryArch::X86_64,
                os: TargetOs::Windows,
                env: TargetAbiEnv::Msvc,
            }),
            "windows-arm64"
            | "win-arm64"
            | "aarch64-pc-windows-gnullvm"
            | "aarch64-windows-gnu" => Ok(Self {
                arch: BinaryArch::Aarch64,
                os: TargetOs::Windows,
                env: TargetAbiEnv::GnuLlvm,
            }),
            "aarch64-pc-windows-msvc" | "aarch64-windows-msvc" => Ok(Self {
                arch: BinaryArch::Aarch64,
                os: TargetOs::Windows,
                env: TargetAbiEnv::Msvc,
            }),
            "linux-x64" | "x86_64-unknown-linux-musl" | "x86_64-linux-musl" => Ok(Self {
                arch: BinaryArch::X86_64,
                os: TargetOs::Linux,
                env: TargetAbiEnv::Musl,
            }),
            "linux-gnu-x64" | "x86_64-unknown-linux-gnu" | "x86_64-linux-gnu" => Ok(Self {
                arch: BinaryArch::X86_64,
                os: TargetOs::Linux,
                env: TargetAbiEnv::Gnu,
            }),
            "linux-arm64" | "aarch64-unknown-linux-musl" | "aarch64-linux-musl" => Ok(Self {
                arch: BinaryArch::Aarch64,
                os: TargetOs::Linux,
                env: TargetAbiEnv::Musl,
            }),
            "linux-gnu-arm64" | "aarch64-unknown-linux-gnu" | "aarch64-linux-gnu" => Ok(Self {
                arch: BinaryArch::Aarch64,
                os: TargetOs::Linux,
                env: TargetAbiEnv::Gnu,
            }),
            "macos-x64" | "x86_64-apple-darwin" | "x86_64-macos-none" | "x86_64-macos" => {
                Ok(Self {
                    arch: BinaryArch::X86_64,
                    os: TargetOs::MacOs,
                    env: TargetAbiEnv::None,
                })
            }
            "macos-arm64" | "aarch64-apple-darwin" | "aarch64-macos-none" | "aarch64-macos" => {
                Ok(Self {
                    arch: BinaryArch::Aarch64,
                    os: TargetOs::MacOs,
                    env: TargetAbiEnv::None,
                })
            }
            "cellos-x64" | "x86_64-unknown-none" | "x86_64-freestanding" => Ok(Self {
                arch: BinaryArch::X86_64,
                os: TargetOs::CellOs,
                env: TargetAbiEnv::None,
            }),
            "cellos-arm64" | "aarch64-unknown-none" | "aarch64-freestanding" => Ok(Self {
                arch: BinaryArch::Aarch64,
                os: TargetOs::CellOs,
                env: TargetAbiEnv::None,
            }),
            "cellos-riscv64" | "riscv64gc-unknown-none-elf" | "riscv64-freestanding" => Ok(Self {
                arch: BinaryArch::Riscv64,
                os: TargetOs::CellOs,
                env: TargetAbiEnv::None,
            }),
            _ => Err("unsupported target triple (expected windows-x64|windows-arm64|linux-x64|linux-gnu-x64|linux-arm64|macos-x64|macos-arm64|cellos-x64|cellos-arm64|cellos-riscv64 or standard Rust/Zig triple)"),
        }
    }

    pub const fn host_default() -> Self {
        let arch = if cfg!(target_arch = "aarch64") {
            BinaryArch::Aarch64
        } else if cfg!(target_arch = "riscv64") {
            BinaryArch::Riscv64
        } else {
            BinaryArch::X86_64
        };
        if cfg!(target_os = "windows") {
            Self {
                arch,
                os: TargetOs::Windows,
                env: TargetAbiEnv::Gnu,
            }
        } else if cfg!(target_os = "macos") {
            Self {
                arch,
                os: TargetOs::MacOs,
                env: TargetAbiEnv::None,
            }
        } else if cfg!(target_os = "linux") {
            Self {
                arch,
                os: TargetOs::Linux,
                env: TargetAbiEnv::Gnu,
            }
        } else {
            Self {
                arch,
                os: TargetOs::CellOs,
                env: TargetAbiEnv::None,
            }
        }
    }

    pub const fn to_zig_triple(self) -> &'static str {
        match (self.arch, self.os, self.env) {
            (BinaryArch::X86_64, TargetOs::Windows, TargetAbiEnv::Msvc) => "x86_64-windows-msvc",
            (BinaryArch::X86_64, TargetOs::Windows, _) => "x86_64-windows-gnu",
            (BinaryArch::Aarch64, TargetOs::Windows, TargetAbiEnv::Msvc) => "aarch64-windows-msvc",
            (BinaryArch::Aarch64, TargetOs::Windows, _) => "aarch64-windows-gnu",
            (BinaryArch::X86_64, TargetOs::Linux, TargetAbiEnv::Gnu) => "x86_64-linux-gnu",
            (BinaryArch::X86_64, TargetOs::Linux, _) => "x86_64-linux-musl",
            (BinaryArch::Aarch64, TargetOs::Linux, TargetAbiEnv::Gnu) => "aarch64-linux-gnu",
            (BinaryArch::Aarch64, TargetOs::Linux, _) => "aarch64-linux-musl",
            (BinaryArch::X86_64, TargetOs::MacOs, _) => "x86_64-macos-none",
            (BinaryArch::Aarch64, TargetOs::MacOs, _) => "aarch64-macos-none",
            (BinaryArch::X86_64, TargetOs::CellOs, _) => "x86_64-freestanding",
            (BinaryArch::Aarch64, TargetOs::CellOs, _) => "aarch64-freestanding",
            (BinaryArch::Riscv64, TargetOs::CellOs, _) => "riscv64-freestanding",
            _ => "x86_64-linux-musl",
        }
    }

    pub const fn to_rust_triple(self) -> &'static str {
        match (self.arch, self.os, self.env) {
            (BinaryArch::X86_64, TargetOs::Windows, TargetAbiEnv::Msvc) => "x86_64-pc-windows-msvc",
            (BinaryArch::X86_64, TargetOs::Windows, TargetAbiEnv::GnuLlvm) => {
                "x86_64-pc-windows-gnullvm"
            }
            (BinaryArch::X86_64, TargetOs::Windows, _) => "x86_64-pc-windows-gnu",
            (BinaryArch::Aarch64, TargetOs::Windows, TargetAbiEnv::Msvc) => {
                "aarch64-pc-windows-msvc"
            }
            (BinaryArch::Aarch64, TargetOs::Windows, _) => "aarch64-pc-windows-gnullvm",
            (BinaryArch::X86_64, TargetOs::Linux, TargetAbiEnv::Gnu) => "x86_64-unknown-linux-gnu",
            (BinaryArch::X86_64, TargetOs::Linux, _) => "x86_64-unknown-linux-musl",
            (BinaryArch::Aarch64, TargetOs::Linux, TargetAbiEnv::Gnu) => {
                "aarch64-unknown-linux-gnu"
            }
            (BinaryArch::Aarch64, TargetOs::Linux, _) => "aarch64-unknown-linux-musl",
            (BinaryArch::X86_64, TargetOs::MacOs, _) => "x86_64-apple-darwin",
            (BinaryArch::Aarch64, TargetOs::MacOs, _) => "aarch64-apple-darwin",
            (BinaryArch::X86_64, TargetOs::CellOs, _) => "x86_64-unknown-none",
            (BinaryArch::Aarch64, TargetOs::CellOs, _) => "aarch64-unknown-none",
            (BinaryArch::Riscv64, TargetOs::CellOs, _) => "riscv64gc-unknown-none-elf",
            _ => "x86_64-unknown-linux-musl",
        }
    }

    pub const fn canonical_slug(self) -> &'static str {
        match (self.arch, self.os, self.env) {
            (BinaryArch::X86_64, TargetOs::Windows, _) => "windows-x64",
            (BinaryArch::Aarch64, TargetOs::Windows, _) => "windows-arm64",
            (BinaryArch::X86_64, TargetOs::Linux, TargetAbiEnv::Gnu) => "linux-gnu-x64",
            (BinaryArch::X86_64, TargetOs::Linux, _) => "linux-x64",
            (BinaryArch::Aarch64, TargetOs::Linux, TargetAbiEnv::Gnu) => "linux-gnu-arm64",
            (BinaryArch::Aarch64, TargetOs::Linux, _) => "linux-arm64",
            (BinaryArch::X86_64, TargetOs::MacOs, _) => "macos-x64",
            (BinaryArch::Aarch64, TargetOs::MacOs, _) => "macos-arm64",
            (BinaryArch::X86_64, TargetOs::CellOs, _) => "cellos-x64",
            (BinaryArch::Aarch64, TargetOs::CellOs, _) => "cellos-arm64",
            (BinaryArch::Riscv64, TargetOs::CellOs, _) => "cellos-riscv64",
            _ => "linux-x64",
        }
    }

    pub const fn expected_format(self) -> BinaryFormat {
        match self.os {
            TargetOs::Windows => BinaryFormat::Pe64,
            TargetOs::MacOs => BinaryFormat::MachO64,
            TargetOs::Linux | TargetOs::CellOs => BinaryFormat::Elf64,
        }
    }

    pub const fn calling_abi(self) -> CallingAbi {
        match (self.arch, self.os) {
            (BinaryArch::X86_64, TargetOs::Windows) => CallingAbi::Win64,
            (BinaryArch::X86_64, _) => CallingAbi::SysVAmd64,
            (BinaryArch::Aarch64, _) => CallingAbi::Aapcs64,
            (BinaryArch::Riscv64, _) => CallingAbi::Riscv64Lp64,
            _ => CallingAbi::Unknown,
        }
    }

    pub fn artifact_filename(self, stem: &str, is_shared_lib: bool) -> String {
        match self.os {
            TargetOs::Windows => {
                if is_shared_lib {
                    format!("{stem}.dll")
                } else {
                    format!("{stem}.exe")
                }
            }
            TargetOs::MacOs => {
                if is_shared_lib {
                    format!("lib{stem}.dylib")
                } else {
                    String::from(stem)
                }
            }
            TargetOs::Linux | TargetOs::CellOs => {
                if is_shared_lib {
                    format!("lib{stem}.so")
                } else {
                    String::from(stem)
                }
            }
        }
    }
}

/// Returns `true` for languages compiled to native machine-code binaries (`rust`, `zig`, `c`, `cpp`),
/// and `false` for interpreted / source-only languages (`python`, `typescript`).
pub fn is_compiled_binary_language(lang: &str) -> bool {
    matches!(
        lang.trim().to_ascii_lowercase().as_str(),
        "rust" | "rs" | "rust-kani" | "kani" | "zig" | "c" | "cpp" | "c++"
    )
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BinaryError {
    pub code: &'static str,
    pub detail: String,
}

impl BinaryError {
    pub fn new(code: &'static str, detail: impl Into<String>) -> Self {
        Self {
            code,
            detail: detail.into(),
        }
    }
}

impl core::fmt::Display for BinaryError {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        write!(f, "[{}] {}", self.code, self.detail)
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
#[cfg_attr(feature = "receipt-json", derive(serde::Serialize, serde::Deserialize))]
pub struct BinarySymbol {
    pub raw_name: String,
    pub normalized_name: String,
    pub addr: u64,
    pub file_offset: usize,
    pub size: usize,
    pub is_executable: bool,
}

#[derive(Clone, Debug, PartialEq, Eq)]
#[cfg_attr(feature = "receipt-json", derive(serde::Serialize, serde::Deserialize))]
pub struct SecurityHardeningReport {
    pub nx_or_dep: bool,
    pub pie_or_aslr: bool,
    pub relro_or_cfg: bool,
    pub banned_imports: Vec<String>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BinaryInspection {
    pub format: BinaryFormat,
    pub arch: BinaryArch,
    pub abi: CallingAbi,
    pub entry_point: u64,
    pub sections: Vec<String>,
    pub symbols: Vec<BinarySymbol>,
    pub hardening: SecurityHardeningReport,
    pub proof_note: Option<ProofNoteSummary>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ExtractedBinaryFunction<'a> {
    pub format: BinaryFormat,
    pub arch: BinaryArch,
    pub abi: CallingAbi,
    pub raw_name: String,
    pub normalized_name: String,
    pub addr: u64,
    pub bytes: &'a [u8],
}

fn read_u16_le(buf: &[u8], off: usize) -> Option<u16> {
    let end = off.checked_add(2)?;
    Some(u16::from_le_bytes(buf.get(off..end)?.try_into().ok()?))
}
fn read_u32_le(buf: &[u8], off: usize) -> Option<u32> {
    let end = off.checked_add(4)?;
    Some(u32::from_le_bytes(buf.get(off..end)?.try_into().ok()?))
}
fn read_u64_le(buf: &[u8], off: usize) -> Option<u64> {
    let end = off.checked_add(8)?;
    Some(u64::from_le_bytes(buf.get(off..end)?.try_into().ok()?))
}
fn read_u32_be(buf: &[u8], off: usize) -> Option<u32> {
    let end = off.checked_add(4)?;
    Some(u32::from_be_bytes(buf.get(off..end)?.try_into().ok()?))
}

fn read_cstr(buf: &[u8], off: usize) -> Option<String> {
    let slice = buf.get(off..)?;
    let end = slice
        .iter()
        .position(|&b| b == 0)
        .unwrap_or(slice.len().min(256));
    let raw = &slice[..end.min(256)];
    Some(String::from_utf8_lossy(raw).into_owned())
}

fn read_fixed_cstr(buf: &[u8]) -> String {
    let end = buf.iter().position(|&b| b == 0).unwrap_or(buf.len());
    String::from_utf8_lossy(&buf[..end]).into_owned()
}

/// Target resolved from an ELF64 GOT relocation (`.rela.dyn` / `.rela.plt`) or PE32+ IAT slot.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ResolvedIndirectTarget {
    InternalAddr { addr: u64, name: Option<String> },
    ExternalSymbol { name: String },
}

/// Classify known Rust panic, C/POSIX assert/abort, stack-protector, and UBSAN trap symbols
/// into deterministic bug classes for Layer B2 and Zero-Spec Binary Bug Hunting.
pub fn classify_panic_or_trap_symbol(name: &str) -> Option<&'static str> {
    let norm = normalize_symbol_name(name);
    let leaf = norm
        .rsplit("::")
        .next()
        .unwrap_or(norm.as_str())
        .trim_start_matches('_');
    let full = norm.as_str();
    let leaf_raw = norm.rsplit("::").next().unwrap_or(full);

    if matches!(
        leaf_raw,
        "panic_const_add_overflow"
            | "panic_const_sub_overflow"
            | "panic_const_mul_overflow"
            | "panic_const_shl_overflow"
            | "panic_const_shr_overflow"
            | "panic_const_neg_overflow"
            | "panic_const_div_overflow"
            | "panic_const_rem_overflow"
            | "panic_const_add_overflow_abort"
            | "panic_const_sub_overflow_abort"
            | "panic_const_mul_overflow_abort"
            | "panic_const_shl_overflow_abort"
            | "panic_const_shr_overflow_abort"
            | "panic_const_neg_overflow_abort"
            | "panic_const_div_overflow_abort"
            | "panic_const_rem_overflow_abort"
    ) || leaf_raw.starts_with("__ubsan_handle_add_overflow")
        || leaf_raw.starts_with("__ubsan_handle_sub_overflow")
        || leaf_raw.starts_with("__ubsan_handle_mul_overflow")
        || leaf_raw.starts_with("__ubsan_handle_negate_overflow")
        || leaf_raw.starts_with("__ubsan_handle_shift_out_of_bounds")
    {
        return Some("ArithmeticOverflow");
    }

    if matches!(
        leaf_raw,
        "panic_const_div_by_zero"
            | "panic_const_rem_by_zero"
            | "panic_const_div_by_zero_abort"
            | "panic_const_rem_by_zero_abort"
    ) || leaf_raw.starts_with("__ubsan_handle_divrem_overflow")
    {
        return Some("DivisionByZero");
    }

    if matches!(
        leaf_raw,
        "panic_bounds_check"
            | "slice_start_index_len_fail"
            | "slice_end_index_len_fail"
            | "slice_index_order_fail"
            | "slice_index_fail"
            | "panic_misaligned_pointer_dereference"
    ) || leaf_raw.starts_with("__ubsan_handle_out_of_bounds")
    {
        return Some("OutOfBoundsAccess");
    }

    if leaf_raw == "unwrap_failed" {
        return Some("UnwrapOnNoneOrErr");
    }

    if leaf_raw == "__stack_chk_fail" || leaf == "stack_chk_fail" {
        return Some("StackCorruption");
    }

    if full.starts_with("core::panicking::")
        || full.starts_with("std::rt::begin_panic")
        || full.starts_with("std::panicking::")
        || matches!(
            leaf_raw,
            "rust_begin_unwind"
                | "abort"
                | "__assert_fail"
                | "__assert_rtn"
                | "_assert"
                | "_wassert"
        )
        || leaf_raw.starts_with("__ubsan_handle_builtin_unreachable")
    {
        return Some("ExplicitPanicOrAssert");
    }

    None
}

/// Resolve an indirect GOT/PLT (ELF64) or IAT (PE32+) slot address to an intra-binary address
/// or external imported symbol name in pure `no_std`.
pub fn resolve_binary_got_target(
    data: &[u8],
    got_vaddr: u64,
    preferred_arch: Option<BinaryArch>,
) -> Option<ResolvedIndirectTarget> {
    let (base, _) = strip_proof_trailer(data);
    let slice = if base.len() >= 4 && base[0..4] == [0xca, 0xfe, 0xba, 0xbe] {
        select_macho_slice(base, preferred_arch).ok()?
    } else {
        base
    };
    if slice.len() >= 64 && &slice[0..4] == b"\x7fELF" {
        return elf64::resolve_elf64_got_target(slice, got_vaddr);
    }
    if slice.len() >= 0x40 && &slice[0..2] == b"MZ" {
        return pe64::resolve_pe64_iat_target(slice, got_vaddr);
    }
    None
}

const MAX_V0_DEPTH: usize = 32;

fn parse_v0_base62(body: &[u8], pos: &mut usize) -> Option<usize> {
    if *body.get(*pos)? == b'_' {
        *pos = pos.checked_add(1)?;
        return Some(0);
    }
    let mut val = 0usize;
    let mut digits = 0usize;
    while let Some(&b) = body.get(*pos) {
        *pos = pos.checked_add(1)?;
        if b == b'_' {
            return if digits > 0 { val.checked_add(1) } else { None };
        }
        let d = match b {
            b'0'..=b'9' => (b - b'0') as usize,
            b'a'..=b'z' => 10 + (b - b'a') as usize,
            b'A'..=b'Z' => 36 + (b - b'A') as usize,
            _ => return None,
        };
        val = val.checked_mul(62)?.checked_add(d)?;
        digits += 1;
        if digits > 12 {
            return None;
        }
    }
    None
}

fn skip_v0_disambiguator(body: &[u8], pos: &mut usize) -> Option<()> {
    if body.get(*pos) == Some(&b's') {
        *pos = pos.checked_add(1)?;
        let _ = parse_v0_base62(body, pos)?;
    }
    Some(())
}

fn parse_v0_ident(body: &[u8], pos: &mut usize) -> Option<String> {
    if body.get(*pos) == Some(&b'u') {
        *pos = pos.checked_add(1)?;
    }
    let mut len = 0usize;
    let mut has_digit = false;
    while let Some(&b) = body.get(*pos) {
        if b.is_ascii_digit() {
            len = len.checked_mul(10)?.checked_add((b - b'0') as usize)?;
            *pos = pos.checked_add(1)?;
            has_digit = true;
            if len > 4096 {
                return None;
            }
        } else {
            break;
        }
    }
    if !has_digit {
        return None;
    }
    if len > 0 && body.get(*pos) == Some(&b'_') {
        *pos = pos.checked_add(1)?;
    }
    let end = pos.checked_add(len)?;
    let slice = body.get(*pos..end)?;
    *pos = end;
    Some(String::from_utf8_lossy(slice).into_owned())
}

fn skip_v0_const(body: &[u8], pos: &mut usize, depth: usize) -> Option<()> {
    if depth > MAX_V0_DEPTH {
        return None;
    }
    let tag_pos = *pos;
    let tag = *body.get(*pos)?;
    *pos = pos.checked_add(1)?;
    match tag {
        b'p' => Some(()),
        b'B' => {
            let off = parse_v0_base62(body, pos)?;
            if off >= tag_pos {
                return None;
            }
            let mut tmp = off;
            skip_v0_const(body, &mut tmp, depth + 1)
        }
        b'a' | b'b' | b'c' | b'h' | b'i' | b'j' | b'l' | b'm' | b'n' | b'o' | b's' | b't'
        | b'x' | b'y' => {
            if body.get(*pos) == Some(&b'n') {
                *pos = pos.checked_add(1)?;
            }
            while let Some(&b) = body.get(*pos) {
                *pos = pos.checked_add(1)?;
                if b == b'_' {
                    return Some(());
                }
                if !b.is_ascii_hexdigit() {
                    return None;
                }
            }
            None
        }
        _ => None,
    }
}

fn skip_v0_generic_arg(body: &[u8], pos: &mut usize, depth: usize) -> Option<()> {
    if depth > MAX_V0_DEPTH {
        return None;
    }
    match *body.get(*pos)? {
        b'L' => {
            *pos = pos.checked_add(1)?;
            let _ = parse_v0_base62(body, pos)?;
            Some(())
        }
        b'K' => {
            *pos = pos.checked_add(1)?;
            skip_v0_const(body, pos, depth + 1)
        }
        _ => {
            let _ = parse_v0_type(body, pos, depth + 1)?;
            Some(())
        }
    }
}

fn parse_v0_type(body: &[u8], pos: &mut usize, depth: usize) -> Option<String> {
    if depth > MAX_V0_DEPTH {
        return None;
    }
    let tag_pos = *pos;
    let tag = *body.get(*pos)?;
    match tag {
        b'a' => {
            *pos += 1;
            Some(String::from("i8"))
        }
        b'b' => {
            *pos += 1;
            Some(String::from("bool"))
        }
        b'c' => {
            *pos += 1;
            Some(String::from("char"))
        }
        b'd' => {
            *pos += 1;
            Some(String::from("f64"))
        }
        b'e' => {
            *pos += 1;
            Some(String::from("str"))
        }
        b'f' => {
            *pos += 1;
            Some(String::from("f32"))
        }
        b'h' => {
            *pos += 1;
            Some(String::from("u8"))
        }
        b'i' => {
            *pos += 1;
            Some(String::from("isize"))
        }
        b'j' => {
            *pos += 1;
            Some(String::from("usize"))
        }
        b'l' => {
            *pos += 1;
            Some(String::from("i32"))
        }
        b'm' => {
            *pos += 1;
            Some(String::from("u32"))
        }
        b'n' => {
            *pos += 1;
            Some(String::from("i128"))
        }
        b'o' => {
            *pos += 1;
            Some(String::from("u128"))
        }
        b'p' => {
            *pos += 1;
            Some(String::from("_"))
        }
        b's' => {
            *pos += 1;
            Some(String::from("i16"))
        }
        b't' => {
            *pos += 1;
            Some(String::from("u16"))
        }
        b'u' => {
            *pos += 1;
            Some(String::from("()"))
        }
        b'v' => {
            *pos += 1;
            Some(String::from("..."))
        }
        b'x' => {
            *pos += 1;
            Some(String::from("i64"))
        }
        b'y' => {
            *pos += 1;
            Some(String::from("u64"))
        }
        b'z' => {
            *pos += 1;
            Some(String::from("!"))
        }
        b'R' | b'Q' => {
            *pos += 1;
            if body.get(*pos) == Some(&b'L') {
                *pos += 1;
                let _ = parse_v0_base62(body, pos)?;
            }
            parse_v0_type(body, pos, depth + 1)
        }
        b'P' | b'O' | b'S' => {
            *pos += 1;
            parse_v0_type(body, pos, depth + 1)
        }
        b'A' => {
            *pos += 1;
            let inner = parse_v0_type(body, pos, depth + 1)?;
            skip_v0_const(body, pos, depth + 1)?;
            Some(inner)
        }
        b'T' => {
            *pos += 1;
            while let Some(&b) = body.get(*pos) {
                if b == b'E' {
                    *pos += 1;
                    return Some(String::from("tuple"));
                }
                let _ = parse_v0_type(body, pos, depth + 1)?;
            }
            None
        }
        b'F' => {
            *pos += 1;
            if body.get(*pos) == Some(&b'G') {
                *pos += 1;
                let _ = parse_v0_base62(body, pos)?;
            }
            if body.get(*pos) == Some(&b'U') {
                *pos += 1;
            }
            if body.get(*pos) == Some(&b'K') {
                *pos += 1;
                if body.get(*pos) == Some(&b'C') {
                    *pos += 1;
                } else {
                    let _ = parse_v0_ident(body, pos)?;
                }
            }
            while let Some(&b) = body.get(*pos) {
                if b == b'E' {
                    *pos += 1;
                    break;
                }
                let _ = parse_v0_type(body, pos, depth + 1)?;
            }
            let _ = parse_v0_type(body, pos, depth + 1)?;
            Some(String::from("fn"))
        }
        b'D' => {
            *pos += 1;
            if body.get(*pos) == Some(&b'G') {
                *pos += 1;
                let _ = parse_v0_base62(body, pos)?;
            }
            while let Some(&b) = body.get(*pos) {
                if b == b'E' {
                    *pos += 1;
                    break;
                }
                let _ = parse_v0_path(body, pos, depth + 1)?;
                while body.get(*pos) == Some(&b'p') {
                    *pos += 1;
                    let _ = parse_v0_ident(body, pos)?;
                    let _ = parse_v0_type(body, pos, depth + 1)?;
                }
            }
            if body.get(*pos) == Some(&b'L') {
                *pos += 1;
                let _ = parse_v0_base62(body, pos)?;
            }
            Some(String::from("dyn"))
        }
        b'B' => {
            *pos += 1;
            let off = parse_v0_base62(body, pos)?;
            if off >= tag_pos {
                return None;
            }
            let mut tmp = off;
            parse_v0_type(body, &mut tmp, depth + 1)
        }
        b'C' | b'N' | b'M' | b'X' | b'Y' | b'I' => parse_v0_path(body, pos, depth + 1),
        _ => None,
    }
}

fn parse_v0_path(body: &[u8], pos: &mut usize, depth: usize) -> Option<String> {
    if depth > MAX_V0_DEPTH {
        return None;
    }
    let tag_pos = *pos;
    let tag = *body.get(*pos)?;
    *pos = pos.checked_add(1)?;
    match tag {
        b'C' => {
            skip_v0_disambiguator(body, pos)?;
            parse_v0_ident(body, pos)
        }
        b'N' => {
            let ns = *body.get(*pos)?;
            if !ns.is_ascii_alphabetic() {
                return None;
            }
            *pos = pos.checked_add(1)?;
            let parent = parse_v0_path(body, pos, depth + 1)?;
            skip_v0_disambiguator(body, pos)?;
            let ident = parse_v0_ident(body, pos)?;
            if !ident.is_empty() {
                Some(format!("{parent}::{ident}"))
            } else if ns == b'C' {
                Some(format!("{parent}::{{closure}}"))
            } else if ns == b'S' {
                Some(format!("{parent}::{{shim}}"))
            } else {
                Some(parent)
            }
        }
        b'M' => {
            skip_v0_disambiguator(body, pos)?;
            let _impl_path = parse_v0_path(body, pos, depth + 1)?;
            parse_v0_type(body, pos, depth + 1)
        }
        b'X' => {
            skip_v0_disambiguator(body, pos)?;
            let _impl_path = parse_v0_path(body, pos, depth + 1)?;
            let ty = parse_v0_type(body, pos, depth + 1)?;
            let _trait_path = parse_v0_path(body, pos, depth + 1)?;
            Some(ty)
        }
        b'Y' => {
            let ty = parse_v0_type(body, pos, depth + 1)?;
            let _trait_path = parse_v0_path(body, pos, depth + 1)?;
            Some(ty)
        }
        b'I' => {
            let base = parse_v0_path(body, pos, depth + 1)?;
            while let Some(&b) = body.get(*pos) {
                if b == b'E' {
                    *pos += 1;
                    return Some(base);
                }
                skip_v0_generic_arg(body, pos, depth + 1)?;
            }
            None
        }
        b'B' => {
            let off = parse_v0_base62(body, pos)?;
            if off >= tag_pos {
                return None;
            }
            let mut tmp = off;
            parse_v0_path(body, &mut tmp, depth + 1)
        }
        _ => None,
    }
}

/// Pure `#![no_std]` RFC 2603 Rust v0 symbol demangler (`_R...` / `__R...`).
pub fn demangle_rust_v0(raw: &str) -> Option<String> {
    let rest = raw.strip_prefix("_R").or_else(|| raw.strip_prefix("__R"))?;
    let body = rest.as_bytes();
    let mut pos = 0usize;
    // Skip optional decimal encoding version (RFC 2603 reserves leading digits)
    while body.get(pos).is_some_and(u8::is_ascii_digit) {
        pos += 1;
    }
    parse_v0_path(body, &mut pos, 0)
}

/// Normalize C, Rust v0 (`_R...`), Legacy Rust (`_ZN...E`), C++ Itanium (`_Z...`), MSVC (`?foo@@...`),
/// Mach-O (`_foo`), and Zig symbol names into a clean human/queryable identifier in pure `no_std`.
pub fn normalize_symbol_name(raw: &str) -> String {
    let s = if raw.starts_with("__Z") || raw.starts_with("__R") {
        &raw[1..]
    } else {
        raw
    };

    // Rust v0 symbol mangling (RFC 2603): `_R...`
    if s.starts_with("_R") {
        if let Some(demangled) = demangle_rust_v0(s) {
            if !demangled.is_empty() {
                return demangled;
            }
        }
    }

    // MSVC C++ mangled symbol: `?ident@Scope@@...` or `?ident@@...`
    if let Some(rest) = s.strip_prefix('?') {
        if let Some(at) = rest.find('@') {
            if at > 0 {
                return String::from(&rest[..at]);
            }
        }
    }

    // Itanium C++ / Legacy Rust nested name: `_ZN<len><seg>...E`
    if let Some(rest) = s.strip_prefix("_ZN") {
        let mut parts: Vec<&str> = Vec::new();
        let bytes = rest.as_bytes();
        let mut i = 0usize;
        while i < bytes.len() && bytes[i] != b'E' {
            let num_start = i;
            while i < bytes.len() && bytes[i].is_ascii_digit() {
                i += 1;
            }
            if i == num_start {
                break;
            }
            let Ok(len) = rest[num_start..i].parse::<usize>() else {
                break;
            };
            if i + len > bytes.len() {
                break;
            }
            parts.push(&rest[i..i + len]);
            i += len;
        }
        if !parts.is_empty() {
            // Strip Rust legacy trailing hash `h<16 hex>`
            if let Some(last) = parts.last() {
                if last.len() == 17
                    && last.starts_with('h')
                    && last.as_bytes()[1..].iter().all(u8::is_ascii_hexdigit)
                {
                    parts.pop();
                }
            }
            if !parts.is_empty() {
                return parts.join("::");
            }
        }
    }

    // Single Itanium C++ function: `_Z<len><ident><params>`
    if let Some(rest) = s.strip_prefix("_Z") {
        let bytes = rest.as_bytes();
        let mut i = 0usize;
        while i < bytes.len() && bytes[i].is_ascii_digit() {
            i += 1;
        }
        if i > 0 {
            if let Ok(len) = rest[..i].parse::<usize>() {
                if i + len <= bytes.len() && len > 0 {
                    return String::from(&rest[i..i + len]);
                }
            }
        }
    }

    // Leading underscore from Mach-O or Win32 C ABI (`_add_u64` -> `add_u64`)
    if let Some(stripped) = s.strip_prefix('_') {
        if !stripped.is_empty() && !stripped.starts_with('_') {
            return String::from(stripped);
        }
    }

    String::from(s)
}

/// Returns `true` if a binary symbol matches `query` either directly, via normalized name,
/// via multi-segment `Type::method` suffix, or via its leaf identifier after `::` or `.`.
pub fn symbol_matches(sym: &BinarySymbol, query: &str) -> bool {
    if sym.raw_name == query || sym.normalized_name == query {
        return true;
    }
    if sym.raw_name.strip_prefix('_') == Some(query) {
        return true;
    }
    if query.contains("::") {
        if let Some(prefix) = sym.normalized_name.strip_suffix(query) {
            if prefix.ends_with("::") {
                return true;
            }
        }
    }
    if sym.normalized_name.rsplit("::").next() == Some(query) {
        return true;
    }
    if sym.normalized_name.rsplit('.').next() == Some(query) {
        return true;
    }
    false
}

/// Strip an appended 80-byte universal `CPRFTLR1` proof trailer (after first peeling any
/// outer 208-byte `CPRFSIG2` PCE v2 trailer) if present and valid.
pub fn strip_proof_trailer(data: &[u8]) -> (&[u8], Option<[u8; NOTE_SIZE]>) {
    let (data, _) = crate::pce::strip_pce_v2_trailer(data);
    if data.len() < PROOF_TRAILER_LEN {
        return (data, None);
    }
    let trailer_start = data.len() - PROOF_TRAILER_LEN;
    let magic = &data[trailer_start + NOTE_SIZE..trailer_start + NOTE_SIZE + 8];
    if magic != PROOF_TRAILER_MAGIC {
        return (data, None);
    }
    let Some(orig_len_u64) = read_u64_le(data, trailer_start + NOTE_SIZE + 8) else {
        return (data, None);
    };
    if orig_len_u64 as usize != trailer_start {
        return (data, None);
    }
    let note_slice = &data[trailer_start..trailer_start + NOTE_SIZE];
    if unpack_elf_note(note_slice).is_err() {
        return (data, None);
    }
    let mut note = [0u8; NOTE_SIZE];
    note.copy_from_slice(note_slice);
    (&data[..trailer_start], Some(note))
}

/// Append a validated 64-byte `CPRF` proof note as an idempotent 80-byte `CPRFTLR1` trailer.
/// Preserves existing binary headers and works across ELF64, PE32+, and Mach-O 64 artifacts.
pub fn embed_proof_note_trailer(
    binary: &[u8],
    note: &[u8; NOTE_SIZE],
) -> Result<Vec<u8>, ReceiptError> {
    let _ = unpack_elf_note(note)?;
    let (base, _) = strip_proof_trailer(binary);
    let mut out = Vec::with_capacity(base.len() + PROOF_TRAILER_LEN);
    out.extend_from_slice(base);
    out.extend_from_slice(note);
    out.extend_from_slice(&PROOF_TRAILER_MAGIC);
    out.extend_from_slice(&(base.len() as u64).to_le_bytes());
    Ok(out)
}

/// Embed a validated 64-byte `CPRF` proof note into an ELF64, PE32+, or Mach-O 64 binary.
///
/// - For ELF64 binaries, writes or updates a native `.note.cellproof` (`SHT_NOTE`) section.
/// - For PE32+ / Mach-O 64 binaries with a pre-allocated `.cprf` / `__cellproof` section,
///   overwrites those 64 bytes in-place without changing file length or appending past `__LINKEDIT`.
/// - Otherwise appends an idempotent 80-byte `CPRFTLR1` trailer.
pub fn embed_binary_proof_note(
    binary: &[u8],
    note: &[u8; NOTE_SIZE],
) -> Result<Vec<u8>, ReceiptError> {
    let _ = unpack_elf_note(note)?;
    let (base, _) = strip_proof_trailer(binary);
    if let Some(elf_with_note) = try_embed_elf64_note_section(base, note) {
        return Ok(elf_with_note);
    }
    if let Some(pe_in_place) = try_overwrite_pe64_cprf_section(base, note) {
        return Ok(pe_in_place);
    }
    if let Some(macho_in_place) = try_overwrite_macho64_cprf_section(base, note) {
        return Ok(macho_in_place);
    }
    embed_proof_note_trailer(base, note)
}

/// Extract a validated 64-byte `CPRF` proof note from:
/// 1. Raw 64-byte `CPRF` payload,
/// 2. Appended `CPRFTLR1` universal trailer,
/// 3. ELF64 `.note.cellproof` section,
/// 4. PE32+ `.cprf` section, or
/// 5. Mach-O 64 `__cellproof` section.
pub fn extract_binary_proof_note(data: &[u8]) -> Option<[u8; NOTE_SIZE]> {
    if data.len() == NOTE_SIZE && data[0..4] == NOTE_MAGIC && unpack_elf_note(data).is_ok() {
        let mut out = [0u8; NOTE_SIZE];
        out.copy_from_slice(data);
        return Some(out);
    }
    let (base, trailer_note) = strip_proof_trailer(data);
    if let Some(n) = trailer_note {
        return Some(n);
    }
    if let Some(elf_note) = extract_elf64_proof_note(base) {
        if unpack_elf_note(elf_note).is_ok() {
            let mut out = [0u8; NOTE_SIZE];
            out.copy_from_slice(elf_note);
            return Some(out);
        }
    }
    if let Some(pe_note) = extract_pe64_cprf_section(base) {
        if unpack_elf_note(pe_note).is_ok() {
            let mut out = [0u8; NOTE_SIZE];
            out.copy_from_slice(pe_note);
            return Some(out);
        }
    }
    if let Some(macho_note) = extract_macho64_cprf_section(base) {
        if unpack_elf_note(macho_note).is_ok() {
            let mut out = [0u8; NOTE_SIZE];
            out.copy_from_slice(macho_note);
            return Some(out);
        }
    }
    None
}

/// Quick magic-byte check indicating whether `data` looks like an ELF64, PE32+, or Mach-O 64 binary.
pub fn looks_like_binary(data: &[u8]) -> bool {
    if data.len() < 4 {
        return false;
    }
    &data[0..4] == b"\x7fELF"
        || &data[0..2] == b"MZ"
        || data[0..4] == [0xcf, 0xfa, 0xed, 0xfe]
        || data[0..4] == [0xca, 0xfe, 0xba, 0xbe]
}

fn check_banned_name(name: &str, out: &mut Vec<String>) {
    let clean = normalize_symbol_name(name);
    if BANNED_UNSAFE_IMPORTS.contains(&clean.as_str()) && !out.contains(&clean) {
        out.push(clean);
    }
}

/// Inspect any ELF64, PE32+ (Windows `.exe`/`.dll`), or Mach-O 64 (macOS / Universal) binary
/// in pure Safe Rust (`no_std`, 0 external deps).
///
/// For Fat/Universal Mach-O binaries, inspects EVERY slice (intersecting hardening flags and
/// uniting banned imports across all slices) and selects `preferred_arch` if provided.
pub fn inspect_binary_for_arch(
    data: &[u8],
    preferred_arch: Option<BinaryArch>,
) -> Result<BinaryInspection, BinaryError> {
    let (base, trailer_note) = strip_proof_trailer(data);
    if base.len() >= 4 && &base[0..4] == b"\x7fELF" {
        return parse_elf64(base, trailer_note);
    }
    if base.len() >= 2 && &base[0..2] == b"MZ" {
        return parse_pe64(base, trailer_note);
    }
    if base.len() >= 4
        && (base[0..4] == [0xcf, 0xfa, 0xed, 0xfe] || base[0..4] == [0xca, 0xfe, 0xba, 0xbe])
    {
        return parse_macho64(base, preferred_arch, trailer_note);
    }
    Err(BinaryError::new(
        "UnsupportedBinaryFormat",
        "unrecognized binary header (expected ELF64, PE32+, or Mach-O 64)",
    ))
}

/// Inspect any ELF64, PE32+ (Windows `.exe`/`.dll`), or Mach-O 64 (macOS / Universal) binary
/// in pure Safe Rust (`no_std`, 0 external deps).
pub fn inspect_binary(data: &[u8]) -> Result<BinaryInspection, BinaryError> {
    inspect_binary_for_arch(data, None)
}

/// Extract the exact executable machine-code bytes of `symbol_query` from an ELF64, PE32+,
/// or Mach-O 64 binary (selecting `preferred_arch` for Fat/Universal Mach-O).
/// Fails closed if the symbol is missing, zero-sized, or ambiguous.
pub fn extract_binary_function_for_arch<'a>(
    data: &'a [u8],
    symbol_query: &str,
    preferred_arch: Option<BinaryArch>,
) -> Result<ExtractedBinaryFunction<'a>, BinaryError> {
    let (base, _) = strip_proof_trailer(data);
    let slice = if base.len() >= 4 && base[0..4] == [0xca, 0xfe, 0xba, 0xbe] {
        select_macho_slice(base, preferred_arch)?
    } else {
        base
    };

    let inspection = inspect_binary_for_arch(data, preferred_arch)?;
    let exact: Vec<&BinarySymbol> = inspection
        .symbols
        .iter()
        .filter(|s| {
            s.is_executable && (s.raw_name == symbol_query || s.normalized_name == symbol_query)
        })
        .collect();
    let candidates: Vec<&BinarySymbol> = if !exact.is_empty() {
        exact
    } else {
        inspection
            .symbols
            .iter()
            .filter(|s| s.is_executable && symbol_matches(s, symbol_query))
            .collect()
    };

    if candidates.is_empty() {
        return Err(BinaryError::new(
            "SymbolNotFound",
            format!(
                "executable symbol '{symbol_query}' not found in {} ({})",
                inspection.format.as_str(),
                inspection.arch.as_str()
            ),
        ));
    }
    if candidates.len() > 1 {
        // Deduplicate aliases at identical file_offset
        let first_off = candidates[0].file_offset;
        if !candidates.iter().all(|c| c.file_offset == first_off) {
            return Err(BinaryError::new(
                "AmbiguousSymbol",
                format!(
                    "symbol '{symbol_query}' matched {} distinct addresses",
                    candidates.len()
                ),
            ));
        }
    }
    let sym = candidates[0];
    if sym.size == 0 {
        return Err(BinaryError::new(
            "ZeroSizedSymbol",
            format!("symbol '{}' has zero byte size", sym.raw_name),
        ));
    }
    if inspection.format == BinaryFormat::Elf64 {
        elf64::check_elf64_symbol_relocations(slice, sym.file_offset, sym.size)?;
    }
    let bytes = slice
        .get(sym.file_offset..sym.file_offset.saturating_add(sym.size))
        .ok_or_else(|| {
            BinaryError::new(
                "SymbolOutOfBounds",
                format!("symbol '{}' bytes exceed binary bounds", sym.raw_name),
            )
        })?;
    Ok(ExtractedBinaryFunction {
        format: inspection.format,
        arch: inspection.arch,
        abi: inspection.abi,
        raw_name: sym.raw_name.clone(),
        normalized_name: sym.normalized_name.clone(),
        addr: sym.addr,
        bytes,
    })
}

/// Extract the exact executable machine-code bytes of `symbol_query` from an ELF64, PE32+,
/// or Mach-O 64 binary. Fails closed if the symbol is missing, zero-sized, or ambiguous.
pub fn extract_binary_function<'a>(
    data: &'a [u8],
    symbol_query: &str,
) -> Result<ExtractedBinaryFunction<'a>, BinaryError> {
    extract_binary_function_for_arch(data, symbol_query, None)
}

/// Extract an executable function (or internal entry point) by its virtual address `target_addr`
/// for intra-binary `CALL`/`BL`/`JAL` inlining across ELF64, PE32+, and Mach-O 64,
/// selecting `preferred_arch` for Fat/Universal Mach-O containers.
pub fn extract_binary_function_by_addr_for_arch<'a>(
    data: &'a [u8],
    target_addr: u64,
    preferred_arch: Option<BinaryArch>,
) -> Result<ExtractedBinaryFunction<'a>, BinaryError> {
    let (base, _) = strip_proof_trailer(data);
    let slice = if base.len() >= 4 && base[0..4] == [0xca, 0xfe, 0xba, 0xbe] {
        select_macho_slice(base, preferred_arch)?
    } else {
        base
    };

    let inspection = inspect_binary_for_arch(data, preferred_arch)?;
    let exact = inspection
        .symbols
        .iter()
        .find(|s| s.is_executable && s.size > 0 && s.addr == target_addr);
    let sym = exact
        .or_else(|| {
            inspection.symbols.iter().find(|s| {
                s.is_executable
                    && s.size > 0
                    && s.addr <= target_addr
                    && target_addr < s.addr.saturating_add(s.size as u64)
            })
        })
        .ok_or_else(|| {
            BinaryError::new(
                "SymbolNotFound",
                format!(
                    "no executable symbol at address {target_addr:#x} in {} ({})",
                    inspection.format.as_str(),
                    inspection.arch.as_str()
                ),
            )
        })?;

    let delta = target_addr.saturating_sub(sym.addr) as usize;
    let start = sym.file_offset.saturating_add(delta);
    let end = sym.file_offset.saturating_add(sym.size);
    if inspection.format == BinaryFormat::Elf64 {
        elf64::check_elf64_symbol_relocations(slice, sym.file_offset, sym.size)?;
    }
    let bytes = slice.get(start..end).ok_or_else(|| {
        BinaryError::new(
            "SymbolOutOfBounds",
            format!(
                "symbol '{}' bytes at {target_addr:#x} exceed binary bounds",
                sym.raw_name
            ),
        )
    })?;
    Ok(ExtractedBinaryFunction {
        format: inspection.format,
        arch: inspection.arch,
        abi: inspection.abi,
        raw_name: sym.raw_name.clone(),
        normalized_name: sym.normalized_name.clone(),
        addr: target_addr,
        bytes,
    })
}

/// Extract an executable function (or internal entry point) by its virtual address `target_addr`
/// for intra-binary `CALL`/`BL`/`JAL` inlining across ELF64, PE32+, and Mach-O 64.
pub fn extract_binary_function_by_addr<'a>(
    data: &'a [u8],
    target_addr: u64,
) -> Result<ExtractedBinaryFunction<'a>, BinaryError> {
    extract_binary_function_by_addr_for_arch(data, target_addr, None)
}

/// A read-only initialized section (`.rodata`, `.rdata`, `__TEXT,__const`, `.text`) mapped at
/// its virtual address for PC-relative lookup-table and constant-pool verification in Layer B2.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ReadOnlySection<'a> {
    pub name: String,
    pub vaddr: u64,
    pub bytes: &'a [u8],
}

/// Extract all read-only, allocated, initialized sections from an ELF64, PE32+, or Mach-O 64
/// (including Universal Fat, selecting `preferred_arch` if provided) binary in pure `no_std`.
pub fn extract_readonly_sections_for_arch<'a>(
    data: &'a [u8],
    preferred_arch: Option<BinaryArch>,
) -> Result<Vec<ReadOnlySection<'a>>, BinaryError> {
    let (base, _) = strip_proof_trailer(data);
    let slice = if base.len() >= 4 && base[0..4] == [0xca, 0xfe, 0xba, 0xbe] {
        select_macho_slice(base, preferred_arch)?
    } else {
        base
    };

    if let Some(out) = elf64::extract_elf64_readonly_sections(slice) {
        return Ok(out);
    }
    if let Some(out) = pe64::extract_pe64_readonly_sections(slice) {
        return Ok(out);
    }
    if let Some(out) = macho64::extract_macho64_readonly_sections(slice) {
        return Ok(out);
    }
    Err(BinaryError::new(
        "UnsupportedBinaryFormat",
        "unrecognized binary magic for extract_readonly_sections",
    ))
}

/// Extract all read-only, allocated, initialized sections from an ELF64, PE32+, or Mach-O 64
/// (including Universal Fat) binary in pure `no_std`.
pub fn extract_readonly_sections<'a>(
    data: &'a [u8],
) -> Result<Vec<ReadOnlySection<'a>>, BinaryError> {
    extract_readonly_sections_for_arch(data, None)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::receipt::pack_elf_note_raw;
    use alloc::vec;

    fn build_minimal_elf64(machine: u16, sym_name: &str, code: &[u8]) -> Vec<u8> {
        let mut buf = vec![0u8; 64];
        buf[0..4].copy_from_slice(b"\x7fELF");
        buf[4] = 2; // 64-bit
        buf[5] = 1; // LE
        buf[6] = 1;
        buf[16..18].copy_from_slice(&3u16.to_le_bytes()); // ET_DYN (PIE)
        buf[18..20].copy_from_slice(&machine.to_le_bytes());
        buf[20..24].copy_from_slice(&1u32.to_le_bytes());
        buf[52..54].copy_from_slice(&64u16.to_le_bytes());
        buf[58..60].copy_from_slice(&64u16.to_le_bytes());
        buf[60..62].copy_from_slice(&5u16.to_le_bytes()); // null, .text, .symtab, .strtab, .shstrtab
        buf[62..64].copy_from_slice(&4u16.to_le_bytes());

        let text_off = buf.len();
        buf.extend_from_slice(code);

        let mut strtab = vec![0u8];
        let name_idx = strtab.len() as u32;
        strtab.extend_from_slice(sym_name.as_bytes());
        strtab.push(0);
        let strtab_off = buf.len();
        buf.extend_from_slice(&strtab);

        let mut symtab = vec![0u8; 24]; // null sym
        let mut sym = [0u8; 24];
        sym[0..4].copy_from_slice(&name_idx.to_le_bytes());
        sym[4] = 0x12; // STB_GLOBAL | STT_FUNC
        sym[6..8].copy_from_slice(&1u16.to_le_bytes()); // .text
        sym[8..16].copy_from_slice(&0x1000u64.to_le_bytes());
        sym[16..24].copy_from_slice(&(code.len() as u64).to_le_bytes());
        symtab.extend_from_slice(&sym);
        let symtab_off = buf.len();
        buf.extend_from_slice(&symtab);

        let mut shstrtab = vec![0u8];
        let n_text = shstrtab.len() as u32;
        shstrtab.extend_from_slice(b".text\0");
        let n_sym = shstrtab.len() as u32;
        shstrtab.extend_from_slice(b".symtab\0");
        let n_str = shstrtab.len() as u32;
        shstrtab.extend_from_slice(b".strtab\0");
        let n_shstr = shstrtab.len() as u32;
        shstrtab.extend_from_slice(b".shstrtab\0");
        let shstr_off = buf.len();
        buf.extend_from_slice(&shstrtab);

        let shoff = buf.len();
        buf[40..48].copy_from_slice(&(shoff as u64).to_le_bytes());

        let mk_sh = |name: u32,
                     ty: u32,
                     flags: u64,
                     addr: u64,
                     off: usize,
                     sz: usize,
                     link: u32,
                     entsz: u64| {
            let mut h = [0u8; 64];
            h[0..4].copy_from_slice(&name.to_le_bytes());
            h[4..8].copy_from_slice(&ty.to_le_bytes());
            h[8..16].copy_from_slice(&flags.to_le_bytes());
            h[16..24].copy_from_slice(&addr.to_le_bytes());
            h[24..32].copy_from_slice(&(off as u64).to_le_bytes());
            h[32..40].copy_from_slice(&(sz as u64).to_le_bytes());
            h[40..44].copy_from_slice(&link.to_le_bytes());
            h[56..64].copy_from_slice(&entsz.to_le_bytes());
            h
        };
        buf.extend_from_slice(&[0u8; 64]);
        buf.extend_from_slice(&mk_sh(n_text, 1, 0x6, 0x1000, text_off, code.len(), 0, 0));
        buf.extend_from_slice(&mk_sh(n_sym, 2, 0, 0, symtab_off, symtab.len(), 3, 24));
        buf.extend_from_slice(&mk_sh(n_str, 3, 0, 0, strtab_off, strtab.len(), 0, 0));
        buf.extend_from_slice(&mk_sh(n_shstr, 3, 0, 0, shstr_off, shstrtab.len(), 0, 0));
        buf
    }

    fn build_minimal_pe64(machine: u16, sym_name: &str, code: &[u8]) -> Vec<u8> {
        let mut buf = vec![0u8; 0x200];
        buf[0..2].copy_from_slice(b"MZ");
        let pe_off = 0x80usize;
        buf[0x3c..0x40].copy_from_slice(&(pe_off as u32).to_le_bytes());
        buf[pe_off..pe_off + 4].copy_from_slice(b"PE\0\0");

        let coff = pe_off + 4;
        buf[coff..coff + 2].copy_from_slice(&machine.to_le_bytes());
        buf[coff + 2..coff + 4].copy_from_slice(&1u16.to_le_bytes()); // 1 section (.text)
        buf[coff + 16..coff + 18].copy_from_slice(&240u16.to_le_bytes()); // PE32+ opt hdr size

        let opt = coff + 20;
        buf[opt..opt + 2].copy_from_slice(&0x020bu16.to_le_bytes()); // PE32+
        buf[opt + 16..opt + 20].copy_from_slice(&0x1000u32.to_le_bytes()); // EntryPoint RVA
        buf[opt + 24..opt + 32].copy_from_slice(&0x1_4000_0000u64.to_le_bytes()); // ImageBase
        let dll_chars: u16 = 0x0040 | 0x0100 | 0x4000; // DYNAMIC_BASE | NX_COMPAT | GUARD_CF
        buf[opt + 70..opt + 72].copy_from_slice(&dll_chars.to_le_bytes());
        buf[opt + 108..opt + 112].copy_from_slice(&16u32.to_le_bytes());

        let sec = opt + 240;
        let text_raw_ptr = 0x200usize;
        buf[sec..sec + 5].copy_from_slice(b".text");
        buf[sec + 8..sec + 12].copy_from_slice(&(code.len() as u32).to_le_bytes());
        buf[sec + 12..sec + 16].copy_from_slice(&0x1000u32.to_le_bytes());
        buf[sec + 16..sec + 20].copy_from_slice(&(code.len() as u32).to_le_bytes());
        buf[sec + 20..sec + 24].copy_from_slice(&(text_raw_ptr as u32).to_le_bytes());
        buf[sec + 36..sec + 40].copy_from_slice(&0x6000_0020u32.to_le_bytes()); // CODE|EXEC|READ

        buf.extend_from_slice(code);

        // Append COFF symbol table + string table
        let symtab_off = buf.len();
        buf[coff + 8..coff + 12].copy_from_slice(&(symtab_off as u32).to_le_bytes());
        buf[coff + 12..coff + 16].copy_from_slice(&1u32.to_le_bytes());

        let mut sym = [0u8; 18];
        if sym_name.len() <= 8 {
            sym[..sym_name.len()].copy_from_slice(sym_name.as_bytes());
            buf.extend_from_slice(&sym);
            buf.extend_from_slice(&4u32.to_le_bytes()); // empty COFF string table
        } else {
            sym[4..8].copy_from_slice(&4u32.to_le_bytes()); // offset 4 in string table
            sym[12..14].copy_from_slice(&1u16.to_le_bytes()); // section 1 (.text)
            buf.extend_from_slice(&sym);
            let total_str = (4 + sym_name.len() + 1) as u32;
            buf.extend_from_slice(&total_str.to_le_bytes());
            buf.extend_from_slice(sym_name.as_bytes());
            buf.push(0);
            return buf;
        }
        // Fix section number for short name case
        buf[symtab_off + 12..symtab_off + 14].copy_from_slice(&1u16.to_le_bytes());
        buf
    }

    fn build_minimal_macho64(cputype: u32, sym_name: &str, code: &[u8]) -> Vec<u8> {
        // Header (32) + LC_SEGMENT_64 (72 + 80 = 152) + LC_SYMTAB (24) = 208 bytes
        let text_off = 208usize;
        let mut buf = vec![0u8; text_off];
        buf[0..4].copy_from_slice(&[0xcf, 0xfa, 0xed, 0xfe]);
        buf[4..8].copy_from_slice(&cputype.to_le_bytes());
        buf[12..16].copy_from_slice(&2u32.to_le_bytes()); // MH_EXECUTE
        buf[16..20].copy_from_slice(&2u32.to_le_bytes()); // ncmds = 2
        buf[20..24].copy_from_slice(&(152u32 + 24u32).to_le_bytes());
        buf[24..28].copy_from_slice(&0x0020_0001u32.to_le_bytes()); // MH_PIE | MH_NOUNDEFS

        // LC_SEGMENT_64 at 32
        let seg = 32usize;
        buf[seg..seg + 4].copy_from_slice(&0x19u32.to_le_bytes());
        buf[seg + 4..seg + 8].copy_from_slice(&152u32.to_le_bytes());
        buf[seg + 8..seg + 14].copy_from_slice(b"__TEXT");
        buf[seg + 64..seg + 68].copy_from_slice(&1u32.to_le_bytes()); // nsects = 1

        // section_64 at 104
        let sec = seg + 72;
        buf[sec..sec + 6].copy_from_slice(b"__text");
        buf[sec + 16..sec + 22].copy_from_slice(b"__TEXT");
        buf[sec + 32..sec + 40].copy_from_slice(&0x1000u64.to_le_bytes());
        buf[sec + 40..sec + 48].copy_from_slice(&(code.len() as u64).to_le_bytes());
        buf[sec + 48..sec + 52].copy_from_slice(&(text_off as u32).to_le_bytes());
        buf[sec + 64..sec + 68].copy_from_slice(&0x8000_0000u32.to_le_bytes());

        buf.extend_from_slice(code);

        let symoff = buf.len();
        let mut nlist = [0u8; 16];
        nlist[0..4].copy_from_slice(&1u32.to_le_bytes()); // n_strx = 1
        nlist[4] = 0x0f; // N_SECT | N_EXT
        nlist[5] = 1; // section 1
        nlist[8..16].copy_from_slice(&0x1000u64.to_le_bytes());
        buf.extend_from_slice(&nlist);

        let stroff = buf.len();
        buf.push(0);
        buf.extend_from_slice(sym_name.as_bytes());
        buf.push(0);
        let strsize = 1 + sym_name.len() + 1;

        // LC_SYMTAB at 184
        let lc_sym = 184usize;
        buf[lc_sym..lc_sym + 4].copy_from_slice(&0x02u32.to_le_bytes());
        buf[lc_sym + 4..lc_sym + 8].copy_from_slice(&24u32.to_le_bytes());
        buf[lc_sym + 8..lc_sym + 12].copy_from_slice(&(symoff as u32).to_le_bytes());
        buf[lc_sym + 12..lc_sym + 16].copy_from_slice(&1u32.to_le_bytes());
        buf[lc_sym + 16..lc_sym + 20].copy_from_slice(&(stroff as u32).to_le_bytes());
        buf[lc_sym + 20..lc_sym + 24].copy_from_slice(&(strsize as u32).to_le_bytes());
        buf
    }

    #[test]
    fn target_triple_parses_shorthands_rust_and_zig_triples() {
        let win = TargetTriple::parse("windows-x64").unwrap();
        assert_eq!(win.to_zig_triple(), "x86_64-windows-gnu");
        assert_eq!(win.to_rust_triple(), "x86_64-pc-windows-gnu");
        assert_eq!(win.expected_format(), BinaryFormat::Pe64);
        assert_eq!(win.calling_abi(), CallingAbi::Win64);
        assert_eq!(win.artifact_filename("app", false), "app.exe");

        let mac = TargetTriple::parse("aarch64-apple-darwin").unwrap();
        assert_eq!(mac.to_zig_triple(), "aarch64-macos-none");
        assert_eq!(mac.expected_format(), BinaryFormat::MachO64);
        assert_eq!(mac.calling_abi(), CallingAbi::Aapcs64);
        assert_eq!(mac.artifact_filename("demo", true), "libdemo.dylib");

        let cellos = TargetTriple::parse("cellos-riscv64").unwrap();
        assert_eq!(cellos.to_rust_triple(), "riscv64gc-unknown-none-elf");
        assert_eq!(cellos.to_zig_triple(), "riscv64-freestanding");

        assert!(is_compiled_binary_language("rust"));
        assert!(is_compiled_binary_language("zig"));
        assert!(is_compiled_binary_language("c"));
        assert!(is_compiled_binary_language("cpp"));
        assert!(!is_compiled_binary_language("python"));
        assert!(!is_compiled_binary_language("typescript"));
    }

    #[test]
    fn symbol_normalization_handles_rust_cpp_msvc_and_macho() {
        assert_eq!(normalize_symbol_name("_add_u64"), "add_u64");
        assert_eq!(
            normalize_symbol_name("_ZN4demo7add_u6417h0123456789abcdefE"),
            "demo::add_u64"
        );
        assert_eq!(
            normalize_symbol_name("__ZN4demo7add_u6417h0123456789abcdefE"),
            "demo::add_u64"
        );
        assert_eq!(normalize_symbol_name("_Z7add_u64mm"), "add_u64");
        assert_eq!(normalize_symbol_name("?add_u64@@YA_K_K0@Z"), "add_u64");
    }

    #[test]
    fn inspects_and_embeds_cprf_across_elf64_pe64_and_macho64_fat() {
        let x86_code = [0x48, 0x89, 0xf8, 0x48, 0x01, 0xf0, 0xc3]; // mov rax, rdi; add rax, rsi; ret
        let arm_code = [0x00, 0x00, 0x01, 0x8b, 0xc0, 0x03, 0x5f, 0xd6]; // add x0, x0, x1; ret
        let note = pack_elf_note_raw("V3", true, true, false, 2, 2, &[0x44; 32], &[0x22; 16])
            .expect("valid note");

        // 1. ELF64 x86_64 — native `.note.cellproof` SHT_NOTE section embedding
        let elf = build_minimal_elf64(62, "add_u64", &x86_code);
        let elf_embedded = embed_binary_proof_note(&elf, &note).unwrap();
        // Readable directly via v0.1.0 `extract_elf64_proof_note` (no trailer!)
        assert_eq!(
            extract_elf64_proof_note(&elf_embedded),
            Some(note.as_slice())
        );
        let elf_info = inspect_binary(&elf_embedded).unwrap();
        assert_eq!(elf_info.format, BinaryFormat::Elf64);
        assert_eq!(elf_info.arch, BinaryArch::X86_64);
        assert_eq!(elf_info.abi, CallingAbi::SysVAmd64);
        assert!(elf_info.sections.iter().any(|s| s == ".note.cellproof"));
        assert!(elf_info.hardening.nx_or_dep && elf_info.hardening.pie_or_aslr);
        assert_eq!(
            elf_info.proof_note.as_ref().map(|n| n.assurance_level),
            Some("V3")
        );
        let ext_elf = extract_binary_function(&elf_embedded, "add_u64").unwrap();
        assert_eq!(ext_elf.bytes, &x86_code);

        // 2. PE32+ x86_64
        let pe = build_minimal_pe64(0x8664, "clamp_add_u64", &x86_code);
        let pe_embedded = embed_proof_note_trailer(&pe, &note).unwrap();
        let pe_info = inspect_binary(&pe_embedded).unwrap();
        assert_eq!(pe_info.format, BinaryFormat::Pe64);
        assert_eq!(pe_info.arch, BinaryArch::X86_64);
        assert_eq!(pe_info.abi, CallingAbi::Win64);
        assert!(
            pe_info.hardening.nx_or_dep
                && pe_info.hardening.pie_or_aslr
                && pe_info.hardening.relro_or_cfg
        );
        assert_eq!(extract_binary_proof_note(&pe_embedded), Some(note));
        let ext_pe = extract_binary_function(&pe_embedded, "clamp_add_u64").unwrap();
        assert_eq!(ext_pe.bytes, &x86_code);

        // 3. Mach-O 64 ARM64 wrapped in Universal Fat header (`0xCAFEBABE`)
        let macho = build_minimal_macho64(0x0100_000c, "_add_u64", &arm_code);
        let mut fat = vec![0u8; 28];
        fat[0..4].copy_from_slice(&[0xca, 0xfe, 0xba, 0xbe]);
        fat[4..8].copy_from_slice(&1u32.to_be_bytes());
        fat[8..12].copy_from_slice(&0x0100_000cu32.to_be_bytes());
        fat[16..20].copy_from_slice(&28u32.to_be_bytes());
        fat[20..24].copy_from_slice(&(macho.len() as u32).to_be_bytes());
        fat.extend_from_slice(&macho);
        let fat_embedded = embed_proof_note_trailer(&fat, &note).unwrap();
        let mac_info = inspect_binary(&fat_embedded).unwrap();
        assert_eq!(mac_info.format, BinaryFormat::MachO64);
        assert_eq!(mac_info.arch, BinaryArch::Aarch64);
        assert_eq!(mac_info.abi, CallingAbi::Aapcs64);
        assert!(mac_info.hardening.nx_or_dep && mac_info.hardening.pie_or_aslr);
        let ext_mac = extract_binary_function(&fat_embedded, "add_u64").unwrap();
        assert_eq!(ext_mac.bytes, &arm_code);

        // 4. Mach-O 64 with pre-allocated `__cellproof` section -> overwritten in-place (exact file size preserved!)
        let mut macho_slot = vec![0u8; 32 + 72 + 80 + 64];
        macho_slot[0..4].copy_from_slice(&[0xcf, 0xfa, 0xed, 0xfe]);
        macho_slot[4..8].copy_from_slice(&0x0100_000cu32.to_le_bytes());
        macho_slot[12..16].copy_from_slice(&2u32.to_le_bytes());
        macho_slot[16..20].copy_from_slice(&1u32.to_le_bytes());
        macho_slot[20..24].copy_from_slice(&152u32.to_le_bytes());
        let seg = 32usize;
        macho_slot[seg..seg + 4].copy_from_slice(&0x19u32.to_le_bytes());
        macho_slot[seg + 4..seg + 8].copy_from_slice(&152u32.to_le_bytes());
        macho_slot[seg + 8..seg + 14].copy_from_slice(b"__DATA");
        macho_slot[seg + 64..seg + 68].copy_from_slice(&1u32.to_le_bytes());
        let sec = seg + 72;
        macho_slot[sec..sec + 11].copy_from_slice(b"__cellproof");
        macho_slot[sec + 16..sec + 22].copy_from_slice(b"__DATA");
        macho_slot[sec + 40..sec + 48].copy_from_slice(&64u64.to_le_bytes());
        macho_slot[sec + 48..sec + 52].copy_from_slice(&((32 + 72 + 80) as u32).to_le_bytes());

        let patched = embed_binary_proof_note(&macho_slot, &note).unwrap();
        assert_eq!(patched.len(), macho_slot.len());
        assert_eq!(extract_binary_proof_note(&patched), Some(note));
    }

    #[test]
    fn extract_binary_function_by_addr_resolves_x86_and_riscv64_helpers() {
        // Build a 2-symbol RISC-V 64 ELF64 (e_machine = 243) containing `caller` at 0x1000 and `helper` at 0x1008
        let caller_code = [0xef, 0x00, 0x80, 0x00, 0x82, 0x80, 0x01, 0x00]; // jal ra, +8; c.ret; c.nop
        let helper_code = [0x13, 0x05, 0x15, 0x00, 0x82, 0x80]; // addi a0, a0, 1; c.ret
        let mut text = Vec::new();
        text.extend_from_slice(&caller_code);
        text.extend_from_slice(&helper_code);

        let mut buf = vec![0u8; 64];
        buf[0..4].copy_from_slice(b"\x7fELF");
        buf[4] = 2;
        buf[5] = 1;
        buf[6] = 1;
        buf[16..18].copy_from_slice(&3u16.to_le_bytes());
        buf[18..20].copy_from_slice(&243u16.to_le_bytes()); // EM_RISCV
        buf[20..24].copy_from_slice(&1u32.to_le_bytes());
        buf[52..54].copy_from_slice(&64u16.to_le_bytes());
        buf[58..60].copy_from_slice(&64u16.to_le_bytes());
        buf[60..62].copy_from_slice(&5u16.to_le_bytes());
        buf[62..64].copy_from_slice(&4u16.to_le_bytes());

        let text_off = buf.len();
        buf.extend_from_slice(&text);

        let mut strtab = vec![0u8];
        let n_caller = strtab.len() as u32;
        strtab.extend_from_slice(b"caller\0");
        let n_helper = strtab.len() as u32;
        strtab.extend_from_slice(b"helper\0");
        let strtab_off = buf.len();
        buf.extend_from_slice(&strtab);

        let mut symtab = vec![0u8; 24];
        let mut add_sym = |name_idx: u32, addr: u64, sz: u64| {
            let mut s = [0u8; 24];
            s[0..4].copy_from_slice(&name_idx.to_le_bytes());
            s[4] = 0x12;
            s[6..8].copy_from_slice(&1u16.to_le_bytes());
            s[8..16].copy_from_slice(&addr.to_le_bytes());
            s[16..24].copy_from_slice(&sz.to_le_bytes());
            symtab.extend_from_slice(&s);
        };
        add_sym(n_caller, 0x1000, caller_code.len() as u64);
        add_sym(n_helper, 0x1008, helper_code.len() as u64);
        let symtab_off = buf.len();
        buf.extend_from_slice(&symtab);

        let mut shstrtab = vec![0u8];
        let s_text = shstrtab.len() as u32;
        shstrtab.extend_from_slice(b".text\0");
        let s_sym = shstrtab.len() as u32;
        shstrtab.extend_from_slice(b".symtab\0");
        let s_str = shstrtab.len() as u32;
        shstrtab.extend_from_slice(b".strtab\0");
        let s_shstr = shstrtab.len() as u32;
        shstrtab.extend_from_slice(b".shstrtab\0");
        let shstr_off = buf.len();
        buf.extend_from_slice(&shstrtab);

        let shoff = buf.len();
        buf[40..48].copy_from_slice(&(shoff as u64).to_le_bytes());
        let mk_sh = |name: u32,
                     ty: u32,
                     flags: u64,
                     addr: u64,
                     off: usize,
                     sz: usize,
                     link: u32,
                     entsz: u64| {
            let mut h = [0u8; 64];
            h[0..4].copy_from_slice(&name.to_le_bytes());
            h[4..8].copy_from_slice(&ty.to_le_bytes());
            h[8..16].copy_from_slice(&flags.to_le_bytes());
            h[16..24].copy_from_slice(&addr.to_le_bytes());
            h[24..32].copy_from_slice(&(off as u64).to_le_bytes());
            h[32..40].copy_from_slice(&(sz as u64).to_le_bytes());
            h[40..44].copy_from_slice(&link.to_le_bytes());
            h[56..64].copy_from_slice(&entsz.to_le_bytes());
            h
        };
        buf.extend_from_slice(&[0u8; 64]);
        buf.extend_from_slice(&mk_sh(s_text, 1, 0x6, 0x1000, text_off, text.len(), 0, 0));
        buf.extend_from_slice(&mk_sh(s_sym, 2, 0, 0, symtab_off, symtab.len(), 3, 24));
        buf.extend_from_slice(&mk_sh(s_str, 3, 0, 0, strtab_off, strtab.len(), 0, 0));
        buf.extend_from_slice(&mk_sh(s_shstr, 3, 0, 0, shstr_off, shstrtab.len(), 0, 0));

        let extracted = extract_binary_function_by_addr(&buf, 0x1008).unwrap();
        assert_eq!(extracted.arch, BinaryArch::Riscv64);
        assert_eq!(extracted.abi, CallingAbi::Riscv64Lp64);
        assert_eq!(extracted.normalized_name, "helper");
        assert_eq!(extracted.bytes, &helper_code);
        assert!(extract_binary_function_by_addr(&buf, 0x9999).is_err());

        // Also test x86_64 lookup by address
        let x86_elf = build_minimal_elf64(62, "entry_fn", &[0x48, 0x89, 0xf8, 0xc3]);
        let ext_x86 = extract_binary_function_by_addr(&x86_elf, 0x1000).unwrap();
        assert_eq!(ext_x86.arch, BinaryArch::X86_64);
        assert_eq!(ext_x86.normalized_name, "entry_fn");
    }

    #[test]
    fn fat_macho_intersects_hardening_across_all_slices_and_selects_arch() {
        let x86_code = [0x48, 0x89, 0xf8, 0x48, 0x01, 0xf0, 0xc3];
        let arm_code = [0x00, 0x00, 0x01, 0x8b, 0xc0, 0x03, 0x5f, 0xd6];

        // Slice 0: hardened x86_64 (`MH_PIE | MH_NOUNDEFS`, NX stack)
        let x86_slice = build_minimal_macho64(0x0100_0007, "_add_u64", &x86_code);
        // Slice 1: unhardened arm64 (`MH_ALLOW_STACK_EXECUTION`, no PIE)
        let mut arm_slice = build_minimal_macho64(0x0100_000c, "_add_u64", &arm_code);
        arm_slice[24..28].copy_from_slice(&0x0002_0000u32.to_le_bytes());

        let s0_off = 8 + 2 * 20;
        let s1_off = s0_off + x86_slice.len();
        let mut fat = vec![0u8; s0_off];
        fat[0..4].copy_from_slice(&[0xca, 0xfe, 0xba, 0xbe]);
        fat[4..8].copy_from_slice(&2u32.to_be_bytes());
        fat[8..12].copy_from_slice(&0x0100_0007u32.to_be_bytes());
        fat[16..20].copy_from_slice(&(s0_off as u32).to_be_bytes());
        fat[20..24].copy_from_slice(&(x86_slice.len() as u32).to_be_bytes());
        fat[28..32].copy_from_slice(&0x0100_000cu32.to_be_bytes());
        fat[36..40].copy_from_slice(&(s1_off as u32).to_be_bytes());
        fat[40..44].copy_from_slice(&(arm_slice.len() as u32).to_be_bytes());
        fat.extend_from_slice(&x86_slice);
        fat.extend_from_slice(&arm_slice);

        // Intersected hardening MUST fail closed because slice 1 lacks NX and PIE!
        let info = inspect_binary(&fat).unwrap();
        assert_eq!(info.arch, BinaryArch::X86_64);
        assert!(!info.hardening.nx_or_dep);
        assert!(!info.hardening.pie_or_aslr);

        // Arch-aware selection pulls exact slice bytes for x86_64 vs aarch64
        let ext_x86 =
            extract_binary_function_for_arch(&fat, "add_u64", Some(BinaryArch::X86_64)).unwrap();
        assert_eq!(ext_x86.arch, BinaryArch::X86_64);
        assert_eq!(ext_x86.bytes, &x86_code);

        let ext_arm =
            extract_binary_function_for_arch(&fat, "add_u64", Some(BinaryArch::Aarch64)).unwrap();
        assert_eq!(ext_arm.arch, BinaryArch::Aarch64);
        assert_eq!(ext_arm.bytes, &arm_code);

        // Requesting an arch absent from Fat Mach-O fails closed
        assert_eq!(
            inspect_binary_for_arch(&fat, Some(BinaryArch::Riscv64))
                .unwrap_err()
                .code,
            "TargetArchMissingInFatBinary"
        );
    }

    #[test]
    fn v025_rust_v0_demangler_elf64_got_and_pe64_import_audit() {
        // 1. Real rustc RFC 2603 v0 mangled symbols + multi-segment matching
        assert_eq!(
            normalize_symbol_name(
                "_RNvMs2_NtCs4XDyy3ZgTvV_14cellproof_core6binaryNtB5_12TargetTriple11calling_abi"
            ),
            "cellproof_core::binary::TargetTriple::calling_abi"
        );
        assert_eq!(
            normalize_symbol_name(
                "_RNvXsh_NtCs4XDyy3ZgTvV_14cellproof_core6binaryNtB5_10BinaryArchNtNtCs94eATGASGt5_4core3cmp9PartialEq2eqCs52jFA52WnhY_9cellproof"
            ),
            "cellproof_core::binary::BinaryArch::eq"
        );
        assert_eq!(
            normalize_symbol_name("_RNvCs3G7pDRQHpOl_7___rustc12___rust_alloc"),
            "__rustc::__rust_alloc"
        );
        assert_eq!(
            normalize_symbol_name("__RNvNtCs52jFA52WnhY_9cellproof7cmd_lsp14percent_decode"),
            "cellproof::cmd_lsp::percent_decode"
        );
        assert_eq!(
            normalize_symbol_name("_RINvNtCs94eATGASGt5_4core3ptr9drop_glueyE"),
            "core::ptr::drop_glue"
        );
        // Malformed / cyclic back-reference inputs MUST fail closed without panicking
        assert_eq!(demangle_rust_v0("_RB_"), None);
        assert_eq!(demangle_rust_v0("_RNvB0_1a"), None);
        assert_eq!(demangle_rust_v0("_R"), None);

        let sym = BinarySymbol {
            raw_name: String::from(
                "_RNvMs2_NtCs4XDyy3ZgTvV_14cellproof_core6binaryNtB5_12TargetTriple11calling_abi",
            ),
            normalized_name: String::from("cellproof_core::binary::TargetTriple::calling_abi"),
            addr: 0x1000,
            file_offset: 0x100,
            size: 64,
            is_executable: true,
        };
        assert!(symbol_matches(&sym, "TargetTriple::calling_abi"));
        assert!(symbol_matches(&sym, "calling_abi"));
        assert!(!symbol_matches(&sym, "Other::calling_abi"));

        // 2. Panic / trap symbol classifier
        assert_eq!(
            classify_panic_or_trap_symbol(
                "_RNvNtNtCs94eATGASGt5_4core9panicking11panic_const24panic_const_sub_overflow"
            ),
            Some("ArithmeticOverflow")
        );
        assert_eq!(
            classify_panic_or_trap_symbol("core::panicking::panic_const::panic_const_div_by_zero"),
            Some("DivisionByZero")
        );
        assert_eq!(
            classify_panic_or_trap_symbol("core::panicking::panic_bounds_check"),
            Some("OutOfBoundsAccess")
        );
        assert_eq!(
            classify_panic_or_trap_symbol("core::option::unwrap_failed"),
            Some("UnwrapOnNoneOrErr")
        );
        assert_eq!(
            classify_panic_or_trap_symbol("__stack_chk_fail"),
            Some("StackCorruption")
        );
        assert_eq!(
            classify_panic_or_trap_symbol("abort"),
            Some("ExplicitPanicOrAssert")
        );
        assert_eq!(classify_panic_or_trap_symbol("add_u64"), None);

        // 3. ELF64 `.rela.dyn` GOT resolution (`R_X86_64_RELATIVE` + `R_X86_64_JUMP_SLOT`)
        let mut elf = vec![0u8; 64];
        elf[0..4].copy_from_slice(b"\x7fELF");
        elf[4] = 2;
        elf[5] = 1;
        elf[6] = 1;
        elf[16..18].copy_from_slice(&3u16.to_le_bytes());
        elf[18..20].copy_from_slice(&62u16.to_le_bytes());
        elf[20..24].copy_from_slice(&1u32.to_le_bytes());
        elf[52..54].copy_from_slice(&64u16.to_le_bytes());
        elf[58..60].copy_from_slice(&64u16.to_le_bytes());
        elf[60..62].copy_from_slice(&6u16.to_le_bytes());
        elf[62..64].copy_from_slice(&5u16.to_le_bytes());

        let text_off = elf.len();
        elf.extend_from_slice(&[0xc3u8; 8]);
        let mut dynstr = vec![0u8];
        let n_panic = dynstr.len() as u32;
        dynstr.extend_from_slice(
            b"_RNvNtNtCs94eATGASGt5_4core9panicking11panic_const24panic_const_add_overflow\0",
        );
        let n_abort = dynstr.len() as u32;
        dynstr.extend_from_slice(b"abort\0");
        let dynstr_off = elf.len();
        elf.extend_from_slice(&dynstr);

        let mut dynsym = vec![0u8; 24];
        let mut s_panic = [0u8; 24];
        s_panic[0..4].copy_from_slice(&n_panic.to_le_bytes());
        s_panic[4] = 0x12;
        s_panic[6..8].copy_from_slice(&1u16.to_le_bytes());
        s_panic[8..16].copy_from_slice(&0x2000u64.to_le_bytes());
        dynsym.extend_from_slice(&s_panic);
        let mut s_abort = [0u8; 24];
        s_abort[0..4].copy_from_slice(&n_abort.to_le_bytes());
        s_abort[4] = 0x12;
        dynsym.extend_from_slice(&s_abort);
        let dynsym_off = elf.len();
        elf.extend_from_slice(&dynsym);

        let mut rela = Vec::new();
        // Entry 0: R_X86_64_RELATIVE at GOT 0x4000 -> internal addr 0x2000
        rela.extend_from_slice(&0x4000u64.to_le_bytes());
        rela.extend_from_slice(&8u64.to_le_bytes());
        rela.extend_from_slice(&0x2000u64.to_le_bytes());
        // Entry 1: R_X86_64_JUMP_SLOT at GOT 0x4008 -> dynsym[2] (`abort`)
        rela.extend_from_slice(&0x4008u64.to_le_bytes());
        rela.extend_from_slice(&((2u64 << 32) | 7u64).to_le_bytes());
        rela.extend_from_slice(&0u64.to_le_bytes());
        let rela_off = elf.len();
        elf.extend_from_slice(&rela);

        let shstr = b"\0.text\0.dynsym\0.dynstr\0.rela.dyn\0.shstrtab\0";
        let shstr_off = elf.len();
        elf.extend_from_slice(shstr);
        let shoff = elf.len();
        elf[40..48].copy_from_slice(&(shoff as u64).to_le_bytes());
        let mk_sh = |name: u32,
                     ty: u32,
                     flags: u64,
                     addr: u64,
                     off: usize,
                     sz: usize,
                     link: u32,
                     entsz: u64| {
            let mut h = [0u8; 64];
            h[0..4].copy_from_slice(&name.to_le_bytes());
            h[4..8].copy_from_slice(&ty.to_le_bytes());
            h[8..16].copy_from_slice(&flags.to_le_bytes());
            h[16..24].copy_from_slice(&addr.to_le_bytes());
            h[24..32].copy_from_slice(&(off as u64).to_le_bytes());
            h[32..40].copy_from_slice(&(sz as u64).to_le_bytes());
            h[40..44].copy_from_slice(&link.to_le_bytes());
            h[56..64].copy_from_slice(&entsz.to_le_bytes());
            h
        };
        elf.extend_from_slice(&[0u8; 64]);
        elf.extend_from_slice(&mk_sh(1, 1, 0x6, 0x1000, text_off, 8, 0, 0));
        elf.extend_from_slice(&mk_sh(7, 11, 0x2, 0, dynsym_off, dynsym.len(), 3, 24));
        elf.extend_from_slice(&mk_sh(15, 3, 0x2, 0, dynstr_off, dynstr.len(), 0, 0));
        elf.extend_from_slice(&mk_sh(23, 4, 0x2, 0, rela_off, rela.len(), 2, 24));
        elf.extend_from_slice(&mk_sh(33, 3, 0, 0, shstr_off, shstr.len(), 0, 0));

        assert_eq!(
            resolve_binary_got_target(&elf, 0x4000, None),
            Some(ResolvedIndirectTarget::InternalAddr {
                addr: 0x2000,
                name: Some(String::from(
                    "core::panicking::panic_const::panic_const_add_overflow"
                )),
            })
        );
        assert_eq!(
            resolve_binary_got_target(&elf, 0x4008, None),
            Some(ResolvedIndirectTarget::ExternalSymbol {
                name: String::from("abort"),
            })
        );

        // 4. Stripped PE32+ (0 COFF symbols!) with DataDirectory[1] Import Table importing `gets` + `abort`
        let mut pe = vec![0u8; 0x400];
        pe[0..2].copy_from_slice(b"MZ");
        let pe_off = 0x80usize;
        pe[0x3c..0x40].copy_from_slice(&(pe_off as u32).to_le_bytes());
        pe[pe_off..pe_off + 4].copy_from_slice(b"PE\0\0");
        let coff = pe_off + 4;
        pe[coff..coff + 2].copy_from_slice(&0x8664u16.to_le_bytes());
        pe[coff + 2..coff + 4].copy_from_slice(&1u16.to_le_bytes());
        pe[coff + 16..coff + 18].copy_from_slice(&240u16.to_le_bytes());
        let opt = coff + 20;
        pe[opt..opt + 2].copy_from_slice(&0x020bu16.to_le_bytes());
        pe[opt + 24..opt + 32].copy_from_slice(&0x1_4000_0000u64.to_le_bytes());
        pe[opt + 70..opt + 72].copy_from_slice(&(0x0040u16 | 0x0100).to_le_bytes());
        pe[opt + 108..opt + 112].copy_from_slice(&16u32.to_le_bytes());
        // DataDirectory[1] = Import Directory at RVA 0x2000 (file off 0x200)
        pe[opt + 120..opt + 124].copy_from_slice(&0x2000u32.to_le_bytes());
        pe[opt + 124..opt + 128].copy_from_slice(&40u32.to_le_bytes());
        let sec = opt + 240;
        pe[sec..sec + 6].copy_from_slice(b".rdata");
        pe[sec + 8..sec + 12].copy_from_slice(&0x200u32.to_le_bytes());
        pe[sec + 12..sec + 16].copy_from_slice(&0x2000u32.to_le_bytes());
        pe[sec + 16..sec + 20].copy_from_slice(&0x200u32.to_le_bytes());
        pe[sec + 20..sec + 24].copy_from_slice(&0x200u32.to_le_bytes());
        pe[sec + 36..sec + 40].copy_from_slice(&0x4000_0040u32.to_le_bytes());
        // IMAGE_IMPORT_DESCRIPTOR at 0x200 (RVA 0x2000): OrigFirstThunk=0x2040, Name=0x2080, FirstThunk=0x2060
        pe[0x200..0x204].copy_from_slice(&0x2040u32.to_le_bytes());
        pe[0x20c..0x210].copy_from_slice(&0x2080u32.to_le_bytes());
        pe[0x210..0x214].copy_from_slice(&0x2060u32.to_le_bytes());
        // Thunks at 0x240 (RVA 0x2040): [0x2090 ("gets"), 0x20a0 ("abort"), 0]
        pe[0x240..0x248].copy_from_slice(&0x2090u64.to_le_bytes());
        pe[0x248..0x250].copy_from_slice(&0x20a0u64.to_le_bytes());
        pe[0x280..0x28c].copy_from_slice(b"ucrtbase.dll");
        pe[0x292..0x296].copy_from_slice(b"gets");
        pe[0x2a2..0x2a7].copy_from_slice(b"abort");

        let pe_info = inspect_binary(&pe).unwrap();
        assert_eq!(pe_info.hardening.banned_imports, vec![String::from("gets")]);
        assert_eq!(
            resolve_binary_got_target(&pe, 0x1_4000_2060, None),
            Some(ResolvedIndirectTarget::ExternalSymbol {
                name: String::from("gets"),
            })
        );
        assert_eq!(
            resolve_binary_got_target(&pe, 0x1_4000_2068, None),
            Some(ResolvedIndirectTarget::ExternalSymbol {
                name: String::from("abort"),
            })
        );
    }
}
