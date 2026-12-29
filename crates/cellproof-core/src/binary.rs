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
    Some(u16::from_le_bytes(buf.get(off..off + 2)?.try_into().ok()?))
}
fn read_u32_le(buf: &[u8], off: usize) -> Option<u32> {
    Some(u32::from_le_bytes(buf.get(off..off + 4)?.try_into().ok()?))
}
fn read_u64_le(buf: &[u8], off: usize) -> Option<u64> {
    Some(u64::from_le_bytes(buf.get(off..off + 8)?.try_into().ok()?))
}
fn read_u32_be(buf: &[u8], off: usize) -> Option<u32> {
    Some(u32::from_be_bytes(buf.get(off..off + 4)?.try_into().ok()?))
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

/// Normalize C, Rust (`_ZN...E`), C++ Itanium (`_Z...`), MSVC (`?foo@@...`), Mach-O (`_foo`),
/// and Zig symbol names into a clean human/queryable identifier in pure `no_std`.
pub fn normalize_symbol_name(raw: &str) -> String {
    let s = if raw.starts_with("__Z") || raw.starts_with("__R") {
        &raw[1..]
    } else {
        raw
    };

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
/// or via its leaf identifier after `::` or `.`.
pub fn symbol_matches(sym: &BinarySymbol, query: &str) -> bool {
    if sym.raw_name == query || sym.normalized_name == query {
        return true;
    }
    if sym.raw_name.strip_prefix('_') == Some(query) {
        return true;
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

fn try_embed_elf64_note_section(base: &[u8], note: &[u8; NOTE_SIZE]) -> Option<Vec<u8>> {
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

fn try_overwrite_pe64_cprf_section(base: &[u8], note: &[u8; NOTE_SIZE]) -> Option<Vec<u8>> {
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

fn try_overwrite_macho64_cprf_section(base: &[u8], note: &[u8; NOTE_SIZE]) -> Option<Vec<u8>> {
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

fn parse_elf64(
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

fn extract_pe64_cprf_section(data: &[u8]) -> Option<&[u8]> {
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

fn parse_pe64(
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

fn unwrap_macho_slice(data: &[u8]) -> Option<&[u8]> {
    if data.len() < 32 {
        return None;
    }
    if data[0..4] == [0xcf, 0xfa, 0xed, 0xfe] {
        return Some(data);
    }
    // Universal / Fat Mach-O (`0xCAFEBABE`, big-endian header)
    if data[0..4] == [0xca, 0xfe, 0xba, 0xbe] {
        let nfat = read_u32_be(data, 4)? as usize;
        for i in 0..nfat.min(16) {
            let entry = 8 + i * 20;
            if entry + 20 > data.len() {
                break;
            }
            let off = read_u32_be(data, entry + 8)? as usize;
            let sz = read_u32_be(data, entry + 12)? as usize;
            if let Some(slice) = data.get(off..off.checked_add(sz)?) {
                if slice.len() >= 32 && slice[0..4] == [0xcf, 0xfa, 0xed, 0xfe] {
                    return Some(slice);
                }
            }
        }
    }
    None
}

fn extract_macho64_cprf_section(data: &[u8]) -> Option<&[u8]> {
    let slice = unwrap_macho_slice(data)?;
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

fn parse_macho64(
    data: &[u8],
    trailer_note: Option<[u8; NOTE_SIZE]>,
) -> Result<BinaryInspection, BinaryError> {
    let slice = unwrap_macho_slice(data)
        .ok_or_else(|| BinaryError::new("MalformedMachO", "not a Mach-O 64 binary"))?;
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

/// Inspect any ELF64, PE32+ (Windows `.exe`/`.dll`), or Mach-O 64 (macOS / Universal) binary
/// in pure Safe Rust (`no_std`, 0 external deps).
pub fn inspect_binary(data: &[u8]) -> Result<BinaryInspection, BinaryError> {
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
        return parse_macho64(base, trailer_note);
    }
    Err(BinaryError::new(
        "UnsupportedBinaryFormat",
        "unrecognized binary header (expected ELF64, PE32+, or Mach-O 64)",
    ))
}

/// Extract the exact executable machine-code bytes of `symbol_query` from an ELF64, PE32+,
/// or Mach-O 64 binary. Fails closed if the symbol is missing, zero-sized, or ambiguous.
pub fn extract_binary_function<'a>(
    data: &'a [u8],
    symbol_query: &str,
) -> Result<ExtractedBinaryFunction<'a>, BinaryError> {
    let (base, _) = strip_proof_trailer(data);
    let slice = if base.len() >= 4 && base[0..4] == [0xca, 0xfe, 0xba, 0xbe] {
        unwrap_macho_slice(base)
            .ok_or_else(|| BinaryError::new("MalformedMachO", "no 64-bit slice in Fat Mach-O"))?
    } else {
        base
    };

    let inspection = inspect_binary(data)?;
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

/// Extract an executable function (or internal entry point) by its virtual address `target_addr`
/// for intra-binary `CALL`/`BL`/`JAL` inlining across ELF64, PE32+, and Mach-O 64.
pub fn extract_binary_function_by_addr<'a>(
    data: &'a [u8],
    target_addr: u64,
) -> Result<ExtractedBinaryFunction<'a>, BinaryError> {
    let (base, _) = strip_proof_trailer(data);
    let slice = if base.len() >= 4 && base[0..4] == [0xca, 0xfe, 0xba, 0xbe] {
        unwrap_macho_slice(base)
            .ok_or_else(|| BinaryError::new("MalformedMachO", "no 64-bit slice in Fat Mach-O"))?
    } else {
        base
    };

    let inspection = inspect_binary(data)?;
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

/// A read-only initialized section (`.rodata`, `.rdata`, `__TEXT,__const`, `.text`) mapped at
/// its virtual address for PC-relative lookup-table and constant-pool verification in Layer B2.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ReadOnlySection<'a> {
    pub name: String,
    pub vaddr: u64,
    pub bytes: &'a [u8],
}

/// Extract all read-only, allocated, initialized sections from an ELF64, PE32+, or Mach-O 64
/// (including Universal Fat) binary in pure `no_std`.
pub fn extract_readonly_sections<'a>(
    data: &'a [u8],
) -> Result<Vec<ReadOnlySection<'a>>, BinaryError> {
    let (base, _) = strip_proof_trailer(data);
    let slice = if base.len() >= 4 && base[0..4] == [0xca, 0xfe, 0xba, 0xbe] {
        unwrap_macho_slice(base)
            .ok_or_else(|| BinaryError::new("MalformedMachO", "no 64-bit slice in Fat Mach-O"))?
    } else {
        base
    };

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
        return Ok(out);
    }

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
        return Ok(out);
    }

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
        return Ok(out);
    }

    Err(BinaryError::new(
        "UnsupportedBinaryFormat",
        "unrecognized binary magic for extract_readonly_sections",
    ))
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
}
