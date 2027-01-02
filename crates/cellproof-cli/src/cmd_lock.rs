// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Passphrase-encrypted Ed25519 (Argon2id + AES-256-GCM + `zeroize`) and OpenSSH/FIDO2
//! (`ssh-keygen -Y sign`) `spec.lock` signing & fail-closed verification.
//!
//! Deliberately avoids auto-unlocked same-UID OS Keyrings and `/dev/tty` `y/n` prompts alone
//! (which a `bash`-capable AI agent on the same UID can bypass via `pty.fork()` or keyring reads).

use std::collections::BTreeMap;
use std::io::{self, BufRead, Write};
use std::path::{Path, PathBuf};
use std::process::{Command, ExitCode};

use aes_gcm::aead::{Aead, KeyInit};
use aes_gcm::{Aes256Gcm, Nonce};
use argon2::Argon2;
use cellproof_core::receipt::{hex_decode_exact, hex_encode, sha256_hex};
use cellproof_core::spec_guard::{
    format_lock_entries, parse_lock_entries, parse_pubkey_list, KeyPolicy, SignedSpecLock,
    SpecGateError,
};
use ed25519_dalek::SigningKey;
use serde::{Deserialize, Serialize};
use zeroize::Zeroize;

#[derive(Serialize, Deserialize)]
struct EncryptedKeyFile {
    version: u32,
    kdf: String,
    cipher: String,
    salt_hex: String,
    nonce_hex: String,
    ciphertext_hex: String,
    pubkey_hex: String,
}

fn default_key_path() -> PathBuf {
    let base = std::env::var_os("HOME")
        .or_else(|| std::env::var_os("USERPROFILE"))
        .map(PathBuf::from)
        .unwrap_or_else(|| PathBuf::from("."));
    base.join(".config")
        .join("cellproof")
        .join("signing.key.enc")
}

fn fill_random(buf: &mut [u8]) -> Result<(), String> {
    getrandom::fill(buf).map_err(|e| format!("CSPRNG error: {e}"))
}

fn derive_aes_key(passphrase: &str, salt: &[u8; 16]) -> Result<[u8; 32], String> {
    let mut key = [0u8; 32];
    Argon2::default()
        .hash_password_into(passphrase.as_bytes(), salt, &mut key)
        .map_err(|e| format!("Argon2id derivation failed: {e}"))?;
    Ok(key)
}

pub fn encrypt_signing_seed(
    seed: &[u8; 32],
    pubkey: &[u8; 32],
    passphrase: &str,
) -> Result<String, String> {
    if passphrase.len() < 8 {
        return Err(String::from("passphrase must be at least 8 characters"));
    }
    let mut salt = [0u8; 16];
    let mut nonce_bytes = [0u8; 12];
    fill_random(&mut salt)?;
    fill_random(&mut nonce_bytes)?;

    let mut aes_key = derive_aes_key(passphrase, &salt)?;
    let cipher = Aes256Gcm::new_from_slice(&aes_key).map_err(|e| format!("cipher init: {e}"))?;
    let nonce = Nonce::from(nonce_bytes);
    let ct = cipher
        .encrypt(&nonce, seed.as_ref())
        .map_err(|_| String::from("AES-256-GCM encryption failed"))?;
    aes_key.zeroize();

    let doc = EncryptedKeyFile {
        version: 1,
        kdf: String::from("argon2id"),
        cipher: String::from("aes-256-gcm"),
        salt_hex: hex_encode(&salt),
        nonce_hex: hex_encode(&nonce_bytes),
        ciphertext_hex: hex_encode(&ct),
        pubkey_hex: hex_encode(pubkey),
    };
    serde_json::to_string_pretty(&doc).map_err(|e| format!("JSON encode error: {e}"))
}

pub fn decrypt_signing_seed(key_json: &str, passphrase: &str) -> Result<[u8; 32], String> {
    let doc: EncryptedKeyFile =
        serde_json::from_str(key_json).map_err(|e| format!("malformed encrypted keyfile: {e}"))?;
    if doc.version != 1 {
        return Err(format!("unsupported encrypted key version {}", doc.version));
    }
    let salt = hex_decode_exact::<16>(&doc.salt_hex).map_err(|e| e.to_string())?;
    let nonce_bytes = hex_decode_exact::<12>(&doc.nonce_hex).map_err(|e| e.to_string())?;
    let ct = decode_hex_vec(&doc.ciphertext_hex)?;

    let mut aes_key = derive_aes_key(passphrase, &salt)?;
    let cipher = Aes256Gcm::new_from_slice(&aes_key).map_err(|e| format!("cipher init: {e}"))?;
    let nonce = Nonce::from(nonce_bytes);
    let pt = cipher
        .decrypt(&nonce, ct.as_ref())
        .map_err(|_| String::from("invalid passphrase or corrupted signing keyfile"))?;
    aes_key.zeroize();
    if pt.len() != 32 {
        return Err(String::from("decrypted signing seed length != 32"));
    }
    let mut seed = [0u8; 32];
    seed.copy_from_slice(&pt);
    Ok(seed)
}

fn decode_hex_vec(hex: &str) -> Result<Vec<u8>, String> {
    if !hex.len().is_multiple_of(2) {
        return Err(String::from("odd-length hex string"));
    }
    let mut out = Vec::with_capacity(hex.len() / 2);
    let b = hex.as_bytes();
    for i in (0..b.len()).step_by(2) {
        let hi = (b[i] as char)
            .to_digit(16)
            .ok_or_else(|| String::from("bad hex digit"))? as u8;
        let lo = (b[i + 1] as char)
            .to_digit(16)
            .ok_or_else(|| String::from("bad hex digit"))? as u8;
        out.push((hi << 4) | lo);
    }
    Ok(out)
}

fn read_passphrase(
    prompt: &str,
    passphrase_env: Option<&str>,
    passphrase_stdin: bool,
) -> Result<String, String> {
    if let Some(var) = passphrase_env {
        return std::env::var(var).map_err(|_| format!("passphrase env var '{var}' is not set"));
    }
    if passphrase_stdin {
        let mut line = String::new();
        io::stdin()
            .lock()
            .read_line(&mut line)
            .map_err(|e| format!("stdin read failed: {e}"))?;
        let trimmed = line.trim_end_matches(['\r', '\n']).to_string();
        if trimmed.is_empty() {
            return Err(String::from("empty passphrase on stdin"));
        }
        return Ok(trimmed);
    }
    // Interactive human terminal prompt (disabling echo safely via `stty` on Unix without unsafe/libc).
    eprint!("{prompt}");
    let _ = io::stderr().flush();
    #[cfg(unix)]
    let _stty_guard = SttyNoEcho::enter();
    let mut line = String::new();
    io::stdin()
        .lock()
        .read_line(&mut line)
        .map_err(|e| format!("terminal read failed: {e}"))?;
    eprintln!();
    let trimmed = line.trim_end_matches(['\r', '\n']).to_string();
    if trimmed.is_empty() {
        return Err(String::from("empty passphrase refused"));
    }
    Ok(trimmed)
}

#[cfg(unix)]
struct SttyNoEcho(bool);

#[cfg(unix)]
impl SttyNoEcho {
    fn enter() -> Self {
        let ok = Command::new("stty")
            .arg("-echo")
            .status()
            .map(|s| s.success())
            .unwrap_or(false);
        Self(ok)
    }
}

#[cfg(unix)]
impl Drop for SttyNoEcho {
    fn drop(&mut self) {
        if self.0 {
            let _ = Command::new("stty").arg("echo").status();
        }
    }
}

fn write_private_file(path: &Path, content: &str) -> Result<(), String> {
    if let Some(parent) = path.parent() {
        std::fs::create_dir_all(parent).map_err(|e| format!("mkdir {}: {e}", parent.display()))?;
    }
    std::fs::write(path, content).map_err(|e| format!("write {}: {e}", path.display()))?;
    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt;
        let _ = std::fs::set_permissions(path, std::fs::Permissions::from_mode(0o600));
    }
    Ok(())
}

pub fn run_keygen(
    out: Option<PathBuf>,
    pubkey_path: PathBuf,
    passphrase_env: Option<String>,
    passphrase_stdin: bool,
) -> ExitCode {
    let key_out = out.unwrap_or_else(default_key_path);
    let mut pass = match read_passphrase(
        "Enter new CellProof signing key passphrase (min 8 chars): ",
        passphrase_env.as_deref(),
        passphrase_stdin,
    ) {
        Ok(p) => p,
        Err(e) => {
            eprintln!("cellproof keygen: {e}");
            return ExitCode::from(1);
        }
    };
    let mut seed = [0u8; 32];
    if let Err(e) = fill_random(&mut seed) {
        pass.zeroize();
        eprintln!("cellproof keygen: {e}");
        return ExitCode::from(1);
    }
    let sk = SigningKey::from_bytes(&seed);
    let pk = sk.verifying_key().to_bytes();
    let enc = match encrypt_signing_seed(&seed, &pk, &pass) {
        Ok(s) => s,
        Err(e) => {
            seed.zeroize();
            pass.zeroize();
            eprintln!("cellproof keygen: {e}");
            return ExitCode::from(1);
        }
    };
    seed.zeroize();
    pass.zeroize();

    if let Err(e) = write_private_file(&key_out, &enc) {
        eprintln!("cellproof keygen: {e}");
        return ExitCode::from(1);
    }
    if let Some(parent) = pubkey_path.parent() {
        let _ = std::fs::create_dir_all(parent);
    }
    if let Err(e) = std::fs::write(&pubkey_path, format!("{}\n", hex_encode(&pk))) {
        eprintln!("cellproof keygen: write pubkey: {e}");
        return ExitCode::from(1);
    }
    println!(
        "Generated encrypted Ed25519 key: {}\nCommitted public key: {}",
        key_out.display(),
        pubkey_path.display()
    );
    ExitCode::SUCCESS
}

#[allow(clippy::too_many_arguments)]
pub fn run_lock_spec(
    specs: Vec<PathBuf>,
    out: PathBuf,
    root: Option<PathBuf>,
    sign: bool,
    cosign: bool,
    key_path: Option<PathBuf>,
    ssh_key: Option<PathBuf>,
    passphrase_env: Option<String>,
    passphrase_stdin: bool,
) -> ExitCode {
    if cosign {
        let existing_text = match std::fs::read_to_string(&out) {
            Ok(t) => t,
            Err(e) => {
                eprintln!(
                    "cellproof lock-spec --cosign: cannot read existing {}: {e}",
                    out.display()
                );
                return ExitCode::from(1);
            }
        };
        let mut parsed = match SignedSpecLock::parse(&existing_text) {
            Ok(p) => p,
            Err(e) => {
                eprintln!(
                    "cellproof lock-spec --cosign: malformed {}: {e:?}",
                    out.display()
                );
                return ExitCode::from(1);
            }
        };
        if !specs.is_empty() {
            let mut live_entries = BTreeMap::new();
            for sp in &specs {
                let bytes = match std::fs::read(sp) {
                    Ok(b) => b,
                    Err(e) => {
                        eprintln!("cellproof lock-spec: cannot read {}: {e}", sp.display());
                        return ExitCode::from(1);
                    }
                };
                let display_path = root
                    .as_deref()
                    .and_then(|r| sp.strip_prefix(r).ok())
                    .unwrap_or(sp.as_path());
                let norm = display_path.to_string_lossy().replace('\\', "/");
                live_entries.insert(norm, sha256_hex(&bytes));
            }
            if live_entries != parsed.entries {
                eprintln!(
                    "cellproof lock-spec --cosign: live spec digests do not match existing {} (re-sign with --sign instead)",
                    out.display()
                );
                return ExitCode::from(1);
            }
        }
        let sk = match unlock_signing_key(
            key_path.as_deref(),
            passphrase_env.as_deref(),
            passphrase_stdin,
        ) {
            Ok(sk) => sk,
            Err(e) => {
                eprintln!("cellproof lock-spec --cosign: {e}");
                return ExitCode::from(1);
            }
        };
        parsed.add_ed25519_cosig(&sk);
        if let Err(e) = std::fs::write(&out, parsed.format()) {
            eprintln!("cellproof lock-spec --cosign: write failed: {e}");
            return ExitCode::from(1);
        }
        let total_sigs = usize::from(parsed.sig_ed25519.is_some()) + parsed.cosigs_ed25519.len();
        println!(
            "Co-signed {} -> {} total Ed25519 signature(s)",
            out.display(),
            total_sigs
        );
        return ExitCode::SUCCESS;
    }

    let mut entries = BTreeMap::new();
    for sp in &specs {
        let bytes = match std::fs::read(sp) {
            Ok(b) => b,
            Err(e) => {
                eprintln!("cellproof lock-spec: cannot read {}: {e}", sp.display());
                return ExitCode::from(1);
            }
        };
        let display_path = root
            .as_deref()
            .and_then(|r| sp.strip_prefix(r).ok())
            .unwrap_or(sp.as_path());
        let norm = display_path.to_string_lossy().replace('\\', "/");
        entries.insert(norm, sha256_hex(&bytes));
    }

    if let Some(parent) = out.parent() {
        if !parent.as_os_str().is_empty() {
            let _ = std::fs::create_dir_all(parent);
        }
    }

    if let Some(ssh_k) = ssh_key {
        let body = format_lock_entries(&entries);
        if let Err(e) = std::fs::write(&out, &body) {
            eprintln!("cellproof lock-spec: {e}");
            return ExitCode::from(1);
        }
        let status = Command::new("ssh-keygen")
            .args([
                "-Y",
                "sign",
                "-f",
                &ssh_k.to_string_lossy(),
                "-n",
                "cellproof-spec-lock",
                &out.to_string_lossy(),
            ])
            .status();
        match status {
            Ok(st) if st.success() => {
                println!(
                    "Locked & SSH-signed {} spec(s) -> {} (+ {}.sig)",
                    entries.len(),
                    out.display(),
                    out.display()
                );
                return ExitCode::SUCCESS;
            }
            _ => {
                eprintln!("cellproof lock-spec: ssh-keygen -Y sign failed");
                return ExitCode::from(1);
            }
        }
    }

    if sign {
        let sk = match unlock_signing_key(
            key_path.as_deref(),
            passphrase_env.as_deref(),
            passphrase_stdin,
        ) {
            Ok(sk) => sk,
            Err(e) => {
                eprintln!("cellproof lock-spec: {e}");
                return ExitCode::from(1);
            }
        };
        let signed = SignedSpecLock::sign_ed25519(entries, &sk);
        if let Err(e) = std::fs::write(&out, signed.format()) {
            eprintln!("cellproof lock-spec: write failed: {e}");
            return ExitCode::from(1);
        }
        println!("Locked & Ed25519-signed -> {}", out.display());
        return ExitCode::SUCCESS;
    }

    let body = format_lock_entries(&entries);
    if let Err(e) = std::fs::write(&out, body) {
        eprintln!("cellproof lock-spec: {e}");
        return ExitCode::from(1);
    }
    println!(
        "Locked {} spec(s) (unsigned) -> {}",
        entries.len(),
        out.display()
    );
    ExitCode::SUCCESS
}

/// Unlock a passphrase-encrypted Ed25519 signing key (`Argon2id` + `AES-256-GCM`) and zeroize
/// sensitive key material immediately after constructing `SigningKey`.
pub fn unlock_signing_key(
    key_path: Option<&Path>,
    passphrase_env: Option<&str>,
    passphrase_stdin: bool,
) -> Result<SigningKey, String> {
    let kp = key_path
        .map(Path::to_path_buf)
        .unwrap_or_else(default_key_path);
    let key_json = std::fs::read_to_string(&kp).map_err(|e| {
        format!(
            "cannot read encrypted key {} (run `cellproof keygen` first): {e}",
            kp.display()
        )
    })?;
    let mut pass = read_passphrase(
        "Enter CellProof signing key passphrase: ",
        passphrase_env,
        passphrase_stdin,
    )?;
    let mut seed = match decrypt_signing_seed(&key_json, &pass) {
        Ok(s) => s,
        Err(e) => {
            pass.zeroize();
            return Err(e);
        }
    };
    pass.zeroize();
    let sk = SigningKey::from_bytes(&seed);
    seed.zeroize();
    Ok(sk)
}

/// Read one or more committed 32-byte hex-encoded Ed25519 public keys (`.cellproof/maintainer.pub`).
pub fn read_trusted_pubkeys(pubkey_path: &Path) -> Result<Vec<[u8; 32]>, String> {
    let raw = std::fs::read_to_string(pubkey_path)
        .map_err(|e| format!("MissingPubKey: cannot read {}: {e}", pubkey_path.display()))?;
    let keys = parse_pubkey_list(&raw)
        .map_err(|e| format!("InvalidPubKey ({}): {e:?}", pubkey_path.display()))?;
    if keys.is_empty() {
        return Err(format!(
            "InvalidPubKey: {} contains zero Ed25519 public keys",
            pubkey_path.display()
        ));
    }
    Ok(keys)
}

/// Read the primary committed 32-byte hex-encoded Ed25519 public key (`.cellproof/maintainer.pub`).
#[allow(dead_code)]
pub fn read_trusted_pubkey(pubkey_path: &Path) -> Result<[u8; 32], String> {
    let keys = read_trusted_pubkeys(pubkey_path)?;
    Ok(keys[0])
}

/// Read a Key Revocation List (`.cellproof/revoked.pub`) either from an explicit path
/// (fail-closed if missing) or auto-discovered beside `pubkey_path` / under `<root>/.cellproof/revoked.pub`.
pub fn read_revoked_pubkeys(
    explicit_revoked: Option<&Path>,
    pubkey_path: Option<&Path>,
    root: &Path,
) -> Result<Vec<[u8; 32]>, String> {
    if let Some(p) = explicit_revoked {
        let raw = std::fs::read_to_string(p)
            .map_err(|e| format!("MissingRevocationList: cannot read {}: {e}", p.display()))?;
        return parse_pubkey_list(&raw)
            .map_err(|e| format!("MalformedRevocationList ({}): {e:?}", p.display()));
    }
    let mut candidates = Vec::new();
    if let Some(pk_parent) = pubkey_path.and_then(Path::parent) {
        let sibling = pk_parent.join("revoked.pub");
        if sibling.is_file() {
            candidates.push(sibling);
        }
    }
    let default_path = root.join(".cellproof/revoked.pub");
    if default_path.is_file() && !candidates.contains(&default_path) {
        candidates.push(default_path);
    }
    let mut revoked = Vec::new();
    for path in candidates {
        let raw = std::fs::read_to_string(&path)
            .map_err(|e| format!("MissingRevocationList: cannot read {}: {e}", path.display()))?;
        let parsed = parse_pubkey_list(&raw)
            .map_err(|e| format!("MalformedRevocationList ({}): {e:?}", path.display()))?;
        for k in parsed {
            if !revoked.contains(&k) {
                revoked.push(k);
            }
        }
    }
    Ok(revoked)
}

/// Fail-closed verification of `spec.lock` signature(s) under an `M-of-N` quorum and revocation
/// policy, plus live disk SHA-256 verification of every pinned spec.
pub fn verify_lock_file_with_policy(
    lock_path: &Path,
    pubkey_path: Option<&Path>,
    ssh_allowed_signers: Option<&Path>,
    revoked_path: Option<&Path>,
    threshold: usize,
    root: &Path,
) -> Result<BTreeMap<String, String>, String> {
    let text = std::fs::read_to_string(lock_path)
        .map_err(|e| format!("MissingSpecLock: cannot read {}: {e}", lock_path.display()))?;

    if let Some(allowed) = ssh_allowed_signers {
        let sig_file = PathBuf::from(format!("{}.sig", lock_path.display()));
        if !sig_file.is_file() {
            return Err(format!(
                "InvalidSpecLockSignature: missing SSH signature {}",
                sig_file.display()
            ));
        }
        let st = Command::new("ssh-keygen")
            .args([
                "-Y",
                "verify",
                "-f",
                &allowed.to_string_lossy(),
                "-I",
                "cellproof-maintainer",
                "-n",
                "cellproof-spec-lock",
                "-s",
                &sig_file.to_string_lossy(),
            ])
            .stdin(std::fs::File::open(lock_path).map_err(|e| e.to_string())?)
            .status()
            .map_err(|e| format!("ssh-keygen verify spawn failed: {e}"))?;
        if !st.success() {
            return Err(String::from(
                "InvalidSpecLockSignature: OpenSSH signature rejected",
            ));
        }
    } else {
        let default_pk = root.join(".cellproof/maintainer.pub");
        let resolved_pk = match pubkey_path {
            Some(p) => p,
            None if default_pk.is_file() => default_pk.as_path(),
            None => {
                return Err(format!(
                    "MissingPubKey: cannot verify {} without --pubkey, --ssh-allowed-signers, or {}",
                    lock_path.display(),
                    default_pk.display()
                ));
            }
        };
        let trusted = read_trusted_pubkeys(resolved_pk)?;
        let revoked = read_revoked_pubkeys(revoked_path, Some(resolved_pk), root)?;
        let parsed =
            SignedSpecLock::parse(&text).map_err(|e| format!("MalformedSpecLock: {e:?}"))?;
        let policy = KeyPolicy {
            trusted_pubkeys: &trusted,
            revoked_pubkeys: &revoked,
            threshold: threshold.max(1),
        };
        parsed
            .verify_ed25519_policy(&policy)
            .map_err(|err| match err {
                SpecGateError::RevokedSigner => String::from(
                    "SecurityRefused: RevokedSigner (spec.lock signed by a revoked maintainer key)",
                ),
                SpecGateError::InsufficientSignatures => format!(
                "SecurityRefused: InsufficientSignatures (spec.lock did not meet {}-of-{} quorum)",
                policy.threshold,
                trusted.len()
            ),
                _ => String::from("SecurityRefused: InvalidSpecLockSignature"),
            })?;
    }

    let entries = parse_lock_entries(&text).map_err(|e| format!("MalformedSpecLock: {e:?}"))?;
    for (rel_path, expected_sha) in &entries {
        let candidate = Path::new(rel_path);
        let full = if candidate.is_absolute() {
            candidate.to_path_buf()
        } else {
            root.join(candidate)
        };
        let bytes = std::fs::read(&full)
            .map_err(|_| format!("MissingSpec: locked spec file missing: {rel_path}"))?;
        let live_sha = sha256_hex(&bytes);
        if &live_sha != expected_sha {
            return Err(format!(
                "StaleSpec: {rel_path} SHA-256 drifted (expected {expected_sha}, got {live_sha})"
            ));
        }
    }
    Ok(entries)
}

/// Verify that every spec in `required_specs` is pinned by path and live SHA-256 inside `entries`.
pub fn ensure_specs_pinned_in_lock(
    root: &Path,
    lock_path: &Path,
    entries: &BTreeMap<String, String>,
    required_specs: &[&Path],
) -> Result<(), String> {
    for &spec_p in required_specs {
        let live_sha = cellproof_engine::freshness::sha256_file(spec_p)
            .map_err(|e| format!("MissingSpec: cannot hash {}: {e}", spec_p.display()))?;
        let norm_spec = crate::cmd_gate::normalize_rel_to_root(&spec_p.to_string_lossy(), root);
        let pinned = entries.iter().any(|(locked_spec, locked_sha)| {
            locked_sha.eq_ignore_ascii_case(&live_sha)
                && crate::cmd_gate::spec_paths_match(
                    &norm_spec,
                    &crate::cmd_gate::normalize_rel_to_root(locked_spec, root),
                )
        });
        if !pinned {
            return Err(format!(
                "UnpinnedSpec: '{}' ({live_sha}) is not pinned in signed {}",
                spec_p.display(),
                lock_path.display()
            ));
        }
    }
    Ok(())
}

fn path_is_inside_root(path: &Path, root: &Path) -> bool {
    if let (Ok(cp), Ok(cr)) = (std::fs::canonicalize(path), std::fs::canonicalize(root)) {
        return cp.starts_with(&cr);
    }
    path.is_relative()
}

/// Unified workspace lock-policy enforcer:
/// - Reads optional `cellproof.toml` defaults (`lock`, `pubkey`, `revoked`, `threshold`) under `root`.
/// - Enforces signed `spec.lock` whenever `explicit_lock` is given OR a workspace `spec.lock` is
///   present and `required_specs` live inside `root`.
/// - Verifies every spec in `required_specs` is pinned in `spec.lock` (`UnpinnedSpec` on mismatch).
pub fn enforce_workspace_lock_policy(
    root: &Path,
    explicit_lock: Option<&Path>,
    explicit_pubkey: Option<&Path>,
    explicit_revoked: Option<&Path>,
    explicit_threshold: Option<usize>,
    required_specs: &[&Path],
) -> Result<Option<BTreeMap<String, String>>, String> {
    let manifest_val = std::fs::read_to_string(root.join("cellproof.toml"))
        .ok()
        .and_then(|s| toml::from_str::<toml::Value>(&s).ok());
    let ws = manifest_val.as_ref().and_then(|v| v.get("workspace"));
    let resolve_ws_path = |key: &str| -> Option<PathBuf> {
        let s = ws?.get(key)?.as_str()?;
        let p = Path::new(s);
        Some(if p.is_absolute() {
            p.to_path_buf()
        } else {
            root.join(p)
        })
    };
    let ws_threshold = ws
        .and_then(|w| w.get("threshold"))
        .and_then(toml::Value::as_integer)
        .and_then(|n| usize::try_from(n).ok());

    let specs_in_root =
        required_specs.is_empty() || required_specs.iter().any(|p| path_is_inside_root(p, root));

    let active_lock: Option<PathBuf> = if let Some(lp) = explicit_lock {
        Some(lp.to_path_buf())
    } else if specs_in_root {
        resolve_ws_path("lock").or_else(|| {
            let def = root.join(".agents/specs/spec.lock");
            def.is_file().then_some(def)
        })
    } else {
        None
    };

    let Some(lock_path) = active_lock else {
        return Ok(None);
    };

    let active_pubkey: Option<PathBuf> = explicit_pubkey
        .map(PathBuf::from)
        .or_else(|| resolve_ws_path("pubkey"))
        .or_else(|| {
            let def = root.join(".cellproof/maintainer.pub");
            def.is_file().then_some(def)
        });
    let active_revoked: Option<PathBuf> = explicit_revoked
        .map(PathBuf::from)
        .or_else(|| resolve_ws_path("revoked"));
    let active_threshold = explicit_threshold.or(ws_threshold).unwrap_or(1).max(1);

    let entries = verify_lock_file_with_policy(
        &lock_path,
        active_pubkey.as_deref(),
        None,
        active_revoked.as_deref(),
        active_threshold,
        root,
    )?;
    ensure_specs_pinned_in_lock(root, &lock_path, &entries, required_specs)?;
    Ok(Some(entries))
}

/// Fail-closed verification of `spec.lock` signature (Ed25519 or OpenSSH) and live disk digests,
/// auto-enforcing `.cellproof/revoked.pub` if present.
pub fn verify_lock_file(
    lock_path: &Path,
    pubkey_path: Option<&Path>,
    ssh_allowed_signers: Option<&Path>,
    root: &Path,
) -> Result<BTreeMap<String, String>, String> {
    verify_lock_file_with_policy(lock_path, pubkey_path, ssh_allowed_signers, None, 1, root)
}

pub fn run_verify_lock(
    lock_path: &Path,
    pubkey_path: Option<&Path>,
    ssh_allowed_signers: Option<&Path>,
    revoked_path: Option<&Path>,
    threshold: usize,
    root: &Path,
    as_json: bool,
) -> ExitCode {
    match verify_lock_file_with_policy(
        lock_path,
        pubkey_path,
        ssh_allowed_signers,
        revoked_path,
        threshold,
        root,
    ) {
        Ok(entries) => {
            if as_json {
                println!(
                    "{}",
                    serde_json::to_string_pretty(&serde_json::json!({
                        "ok": true,
                        "threshold": threshold.max(1),
                        "entries": entries,
                    }))
                    .unwrap()
                );
            } else {
                println!(
                    "cellproof verify-lock: OK ({} spec(s) verified, threshold={})",
                    entries.len(),
                    threshold.max(1)
                );
            }
            ExitCode::SUCCESS
        }
        Err(err) => {
            if as_json {
                println!(
                    "{}",
                    serde_json::to_string_pretty(&serde_json::json!({
                        "ok": false,
                        "error": err,
                    }))
                    .unwrap()
                );
            } else {
                eprintln!("cellproof verify-lock: {err}");
            }
            ExitCode::from(1)
        }
    }
}

/// Append one or more compromised Ed25519 public keys to `.cellproof/revoked.pub`.
pub fn run_revoke_key(
    pubkey_hex: Option<String>,
    pubkey_file: Option<PathBuf>,
    revoked_file: PathBuf,
    reason: Option<String>,
) -> ExitCode {
    let mut to_revoke: Vec<[u8; 32]> = Vec::new();
    if let Some(hex) = pubkey_hex {
        match hex_decode_exact::<32>(hex.trim()) {
            Ok(pk) => to_revoke.push(pk),
            Err(e) => {
                eprintln!("cellproof revoke-key: invalid --pubkey-hex: {e}");
                return ExitCode::from(1);
            }
        }
    }
    if let Some(file) = pubkey_file {
        match read_trusted_pubkeys(&file) {
            Ok(keys) => {
                for k in keys {
                    if !to_revoke.contains(&k) {
                        to_revoke.push(k);
                    }
                }
            }
            Err(e) => {
                eprintln!("cellproof revoke-key: {e}");
                return ExitCode::from(1);
            }
        }
    }
    if to_revoke.is_empty() {
        eprintln!("cellproof revoke-key: pass --pubkey-hex <64-hex> or --pubkey-file <path>");
        return ExitCode::from(2);
    }

    let existing_text = std::fs::read_to_string(&revoked_file).unwrap_or_default();
    let existing = match parse_pubkey_list(&existing_text) {
        Ok(k) => k,
        Err(e) => {
            eprintln!(
                "cellproof revoke-key: malformed existing {}: {e:?}",
                revoked_file.display()
            );
            return ExitCode::from(1);
        }
    };

    let mut out = existing_text;
    if !out.is_empty() && !out.ends_with('\n') {
        out.push('\n');
    }
    let mut added = 0usize;
    for pk in to_revoke {
        if existing.contains(&pk) {
            continue;
        }
        let hex = hex_encode(&pk);
        if let Some(ref r) = reason {
            out.push_str(&format!("{hex} # {r}\n"));
        } else {
            out.push_str(&format!("{hex}\n"));
        }
        added += 1;
    }

    if let Some(parent) = revoked_file.parent() {
        if !parent.as_os_str().is_empty() {
            let _ = std::fs::create_dir_all(parent);
        }
    }
    if let Err(e) = std::fs::write(&revoked_file, out) {
        eprintln!(
            "cellproof revoke-key: write {}: {e}",
            revoked_file.display()
        );
        return ExitCode::from(1);
    }
    println!(
        "Revoked {added} key(s) -> {} (total revoked: {})",
        revoked_file.display(),
        existing.len() + added
    );
    ExitCode::SUCCESS
}
