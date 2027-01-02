// SPDX-License-Identifier: Apache-2.0 OR MIT

use super::*;
use crate::runner::{MockRunner, RunOutcome};

fn make_test_elf64_multi(machine: u16, syms: &[(&str, u64, &[u8])]) -> Vec<u8> {
    let mut buf = vec![0u8; 64];
    buf[0..4].copy_from_slice(b"\x7fELF");
    buf[4] = 2;
    buf[5] = 1;
    buf[6] = 1;
    buf[16..18].copy_from_slice(&3u16.to_le_bytes()); // ET_DYN (PIE)
    buf[18..20].copy_from_slice(&machine.to_le_bytes());
    buf[20..24].copy_from_slice(&1u32.to_le_bytes());
    buf[52..54].copy_from_slice(&64u16.to_le_bytes());
    buf[58..60].copy_from_slice(&64u16.to_le_bytes());
    buf[60..62].copy_from_slice(&5u16.to_le_bytes());
    buf[62..64].copy_from_slice(&4u16.to_le_bytes());

    let base_addr = syms.first().map_or(0x1000, |s| s.1);
    let text_end = syms
        .iter()
        .map(|s| (s.1 - base_addr) as usize + s.2.len())
        .max()
        .unwrap_or(0);
    let mut text = vec![0u8; text_end];
    for &(_, addr, code) in syms {
        let off = (addr - base_addr) as usize;
        text[off..off + code.len()].copy_from_slice(code);
    }

    let text_off = buf.len();
    buf.extend_from_slice(&text);

    let mut strtab = vec![0u8];
    let mut name_indices = Vec::new();
    for &(name, _, _) in syms {
        name_indices.push(strtab.len() as u32);
        strtab.extend_from_slice(name.as_bytes());
        strtab.push(0);
    }
    let strtab_off = buf.len();
    buf.extend_from_slice(&strtab);

    let mut symtab = vec![0u8; 24];
    for (idx, &(_, addr, code)) in syms.iter().enumerate() {
        let mut s = [0u8; 24];
        s[0..4].copy_from_slice(&name_indices[idx].to_le_bytes());
        s[4] = 0x12; // STB_GLOBAL | STT_FUNC
        s[6..8].copy_from_slice(&1u16.to_le_bytes());
        s[8..16].copy_from_slice(&addr.to_le_bytes());
        s[16..24].copy_from_slice(&(code.len() as u64).to_le_bytes());
        symtab.extend_from_slice(&s);
    }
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
    buf.extend_from_slice(&mk_sh(
        n_text,
        1,
        0x6,
        base_addr,
        text_off,
        text.len(),
        0,
        0,
    ));
    buf.extend_from_slice(&mk_sh(n_sym, 2, 0, 0, symtab_off, symtab.len(), 3, 24));
    buf.extend_from_slice(&mk_sh(n_str, 3, 0, 0, strtab_off, strtab.len(), 0, 0));
    buf.extend_from_slice(&mk_sh(n_shstr, 3, 0, 0, shstr_off, shstrtab.len(), 0, 0));
    buf
}

fn make_test_pe64_x64(sym_name: &str, code: &[u8]) -> Vec<u8> {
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
    buf[opt + 108..opt + 112].copy_from_slice(&16u32.to_le_bytes());
    let sec = opt + 240;
    buf[sec..sec + 5].copy_from_slice(b".text");
    buf[sec + 8..sec + 12].copy_from_slice(&(code.len() as u32).to_le_bytes());
    buf[sec + 12..sec + 16].copy_from_slice(&0x1000u32.to_le_bytes());
    buf[sec + 16..sec + 20].copy_from_slice(&(code.len() as u32).to_le_bytes());
    buf[sec + 20..sec + 24].copy_from_slice(&0x200u32.to_le_bytes());
    buf[sec + 36..sec + 40].copy_from_slice(&0x6000_0020u32.to_le_bytes());
    buf.extend_from_slice(code);
    let symtab = buf.len();
    buf[coff + 8..coff + 12].copy_from_slice(&(symtab as u32).to_le_bytes());
    buf[coff + 12..coff + 16].copy_from_slice(&1u32.to_le_bytes());
    let mut sym = [0u8; 18];
    sym[..sym_name.len().min(8)].copy_from_slice(&sym_name.as_bytes()[..sym_name.len().min(8)]);
    sym[12..14].copy_from_slice(&1u16.to_le_bytes());
    buf.extend_from_slice(&sym);
    buf.extend_from_slice(&4u32.to_le_bytes());
    buf
}

fn make_test_macho64_arm64(sym_name: &str, code: &[u8]) -> Vec<u8> {
    let text_off = 208usize;
    let mut buf = vec![0u8; text_off];
    buf[0..4].copy_from_slice(&[0xcf, 0xfa, 0xed, 0xfe]);
    buf[4..8].copy_from_slice(&0x0100_000cu32.to_le_bytes());
    buf[12..16].copy_from_slice(&2u32.to_le_bytes());
    buf[16..20].copy_from_slice(&2u32.to_le_bytes());
    buf[20..24].copy_from_slice(&176u32.to_le_bytes());
    buf[24..28].copy_from_slice(&0x0020_0001u32.to_le_bytes());
    let seg = 32usize;
    buf[seg..seg + 4].copy_from_slice(&0x19u32.to_le_bytes());
    buf[seg + 4..seg + 8].copy_from_slice(&152u32.to_le_bytes());
    buf[seg + 64..seg + 68].copy_from_slice(&1u32.to_le_bytes());
    let sec = seg + 72;
    buf[sec..sec + 6].copy_from_slice(b"__text");
    buf[sec + 16..sec + 22].copy_from_slice(b"__TEXT");
    buf[sec + 32..sec + 40].copy_from_slice(&0x1000u64.to_le_bytes());
    buf[sec + 40..sec + 48].copy_from_slice(&(code.len() as u64).to_le_bytes());
    buf[sec + 48..sec + 52].copy_from_slice(&(text_off as u32).to_le_bytes());
    buf[sec + 64..sec + 68].copy_from_slice(&0x8000_0000u32.to_le_bytes());
    buf.extend_from_slice(code);
    let symoff = buf.len();
    let mut nl = [0u8; 16];
    nl[0..4].copy_from_slice(&1u32.to_le_bytes());
    nl[4] = 0x0f;
    nl[5] = 1;
    nl[8..16].copy_from_slice(&0x1000u64.to_le_bytes());
    buf.extend_from_slice(&nl);
    let stroff = buf.len();
    buf.push(0);
    buf.extend_from_slice(sym_name.as_bytes());
    buf.push(0);
    let lc = 184usize;
    buf[lc..lc + 4].copy_from_slice(&2u32.to_le_bytes());
    buf[lc + 4..lc + 8].copy_from_slice(&24u32.to_le_bytes());
    buf[lc + 8..lc + 12].copy_from_slice(&(symoff as u32).to_le_bytes());
    buf[lc + 12..lc + 16].copy_from_slice(&1u32.to_le_bytes());
    buf[lc + 16..lc + 20].copy_from_slice(&(stroff as u32).to_le_bytes());
    buf[lc + 20..lc + 24].copy_from_slice(&((2 + sym_name.len()) as u32).to_le_bytes());
    buf
}

#[test]
fn b2_verifies_win64_pe_and_arm64_macho_with_z3_and_catches_buggy_asm_offline() {
    let tmp = tempfile::tempdir().unwrap();

    // 1. Windows PE32+ x86-64 Win64 ABI: `mov rax, rcx; add rax, rdx; ret`
    let pe_path = tmp.path().join("add_win.exe");
    std::fs::write(
        &pe_path,
        make_test_pe64_x64("add_u64", &[0x48, 0x89, 0xc8, 0x48, 0x01, 0xd0, 0xc3]),
    )
    .unwrap();

    let contract = ContractSpec {
        function: String::from("add_u64"),
        params: BTreeMap::from([
            (String::from("a"), String::from("u64")),
            (String::from("b"), String::from("u64")),
        ]),
        requires_expr: String::from("a <= 100 && b <= 100"),
        ensures_expr: String::from("result == a + b"),
    };

    // Scripted Z3: 1st call vacuity (sat), 2nd call weak-spec check (sat = strong), 3rd call QF_BV (unsat = Proved!)
    let mock_z3 = MockRunner::new(
        ["z3"],
        vec![
            RunOutcome {
                status: RunStatus::Success,
                stdout: String::from(
                    "sat\n(model (define-fun a () Int 1) (define-fun b () Int 2))",
                ),
                stderr: String::new(),
                elapsed_ms: 2,
            },
            RunOutcome {
                status: RunStatus::Success,
                stdout: String::from("unsat\n"),
                stderr: String::new(),
                elapsed_ms: 2,
            },
            RunOutcome {
                status: RunStatus::Success,
                stdout: String::from("unsat\n"),
                stderr: String::new(),
                elapsed_ms: 5,
            },
        ],
    );
    let res = verify_binary_b2_smt(
        &mock_z3,
        &pe_path,
        &contract,
        &[String::from("a"), String::from("b")],
        "u64",
        false,
        Some(TargetTriple::parse("windows-x64").unwrap()),
        &RunnerLimits::default(),
    );
    assert_eq!(res.status, AdapterStatus::Proved, "raw={}", res.raw_output);
    assert_eq!(res.assurance_level, "V3");
    assert!(res.obligations.iter().any(|o| o.kind == "binary_equiv"));

    // 2. macOS Mach-O 64 ARM64 AAPCS64: `add x0, x0, x1; ret` — proved at V3 offline via built-in QF_BV CDCL!
    let mac_path = tmp.path().join("add_macos");
    std::fs::write(
        &mac_path,
        make_test_macho64_arm64(
            "_add_u64",
            &[0x00, 0x00, 0x01, 0x8b, 0xc0, 0x03, 0x5f, 0xd6],
        ),
    )
    .unwrap();
    let offline = MockRunner::new(Vec::<String>::new(), vec![]);
    let mac_res = verify_binary_b2_smt(
        &offline,
        &mac_path,
        &contract,
        &[String::from("a"), String::from("b")],
        "u64",
        false,
        Some(TargetTriple::parse("macos-arm64").unwrap()),
        &RunnerLimits::default(),
    );
    assert_eq!(
        mac_res.status,
        AdapterStatus::Proved,
        "raw={}",
        mac_res.raw_output
    );
    assert_eq!(mac_res.assurance_level, "V3");
    assert_eq!(mac_res.verifier_version, "cellproof-qfbv-cdcl");

    // 3. Buggy Win64 PE32+: `mov rax, rcx; sub rax, rdx; ret` MUST be caught offline!
    let bad_pe = tmp.path().join("buggy.exe");
    std::fs::write(
        &bad_pe,
        make_test_pe64_x64("add_u64", &[0x48, 0x89, 0xc8, 0x48, 0x29, 0xd0, 0xc3]),
    )
    .unwrap();
    let bad_res = verify_binary_b2_smt(
        &offline,
        &bad_pe,
        &contract,
        &[String::from("a"), String::from("b")],
        "u64",
        false,
        None,
        &RunnerLimits::default(),
    );
    assert_eq!(bad_res.status, AdapterStatus::Counterexample);
    assert!(!bad_res.counterexamples.is_empty());

    // 4. Python file MUST be refused for binary verification
    let py_path = tmp.path().join("script.py");
    std::fs::write(&py_path, "def add(a: int, b: int) -> int: return a + b\n").unwrap();
    let py_res = verify_binary_b2_smt(
        &offline,
        &py_path,
        &contract,
        &[],
        "u64",
        false,
        None,
        &RunnerLimits::default(),
    );
    assert_eq!(py_res.status, AdapterStatus::SubsetRefused);
    assert!(py_res.raw_output.contains("SourceOnlyLanguage"));
}

#[test]
fn b2_verifies_riscv64_rv64imac_offline_at_v3_and_catches_buggy_riscv64() {
    let tmp = tempfile::tempdir().unwrap();
    let offline = MockRunner::new(Vec::<String>::new(), vec![]);

    // RISC-V 64 RV64IMAC (32-bit `add a0, a0, a1` + 16-bit compressed `c.addi a0, 1` + `c.ret`):
    // add  x10, x10, x11 -> 0x00b50533
    // c.addi x10, 1      -> 0x0505
    // c.ret (c.jr ra)    -> 0x8082
    let mut good_rv = Vec::new();
    good_rv.extend_from_slice(&0x00b5_0533u32.to_le_bytes());
    good_rv.extend_from_slice(&0x0505u16.to_le_bytes());
    good_rv.extend_from_slice(&0x8082u16.to_le_bytes());

    let elf_ok = tmp.path().join("cellos_rv64.elf");
    std::fs::write(
        &elf_ok,
        make_test_elf64_multi(243, &[("add_plus_one", 0x1000, &good_rv)]),
    )
    .unwrap();

    let contract = ContractSpec {
        function: String::from("add_plus_one"),
        params: BTreeMap::from([
            (String::from("a"), String::from("u64")),
            (String::from("b"), String::from("u64")),
        ]),
        requires_expr: String::from("a <= 1000 && b <= 1000"),
        ensures_expr: String::from("result == a + b + 1"),
    };
    let res = verify_binary_b2_smt(
        &offline,
        &elf_ok,
        &contract,
        &[String::from("a"), String::from("b")],
        "u64",
        false,
        Some(TargetTriple::parse("cellos-riscv64").unwrap()),
        &RunnerLimits::default(),
    );
    assert_eq!(res.status, AdapterStatus::Proved, "raw={}", res.raw_output);
    assert_eq!(res.assurance_level, "V3");
    assert_eq!(res.verifier_version, "cellproof-qfbv-cdcl");

    // Buggy RISC-V 64: `sub a0, a0, a1` (0x40b50533) + `c.ret` -> Counterexample!
    let mut bad_rv = Vec::new();
    bad_rv.extend_from_slice(&0x40b5_0533u32.to_le_bytes());
    bad_rv.extend_from_slice(&0x8082u16.to_le_bytes());
    let elf_bad = tmp.path().join("cellos_rv64_bad.elf");
    std::fs::write(
        &elf_bad,
        make_test_elf64_multi(243, &[("add_plus_one", 0x1000, &bad_rv)]),
    )
    .unwrap();
    let bad = verify_binary_b2_smt(
        &offline,
        &elf_bad,
        &contract,
        &[String::from("a"), String::from("b")],
        "u64",
        false,
        Some(TargetTriple::parse("cellos-riscv64").unwrap()),
        &RunnerLimits::default(),
    );
    assert_eq!(bad.status, AdapterStatus::Counterexample);
}

#[test]
fn b2_proves_bounded_loop_unrolling_and_catches_unwinding_violation() {
    let tmp = tempfile::tempdir().unwrap();
    let offline = MockRunner::new(Vec::<String>::new(), vec![]);

    // x86-64 SysV ABI: `mul_loop(n: rdi, x: rsi) -> rax`:
    //   0: 31 c0          xor eax, eax        ; acc = 0
    //   2: 48 85 ff       test rdi, rdi       ; if n == 0
    //   5: 74 0a          je +10 (-> 17: ret)
    // loop (7):
    //   7: 48 01 f0       add rax, rsi        ; acc += x
    //  10: 48 83 ef 01    sub rdi, 1          ; n -= 1
    //  14: 75 f7          jne -9 (-> 7: loop)
    //  16: 90             nop
    //  17: c3             ret
    let loop_code: &[u8] = &[
        0x31, 0xc0, 0x48, 0x85, 0xff, 0x74, 0x0a, 0x48, 0x01, 0xf0, 0x48, 0x83, 0xef, 0x01, 0x75,
        0xf7, 0x90, 0xc3,
    ];
    let elf = tmp.path().join("loop.elf");
    std::fs::write(
        &elf,
        make_test_elf64_multi(62, &[("mul_loop", 0x1000, loop_code)]),
    )
    .unwrap();

    // Bounded within MAX_LOOP_UNROLL (n <= 8): 100% soundly proved at V3!
    let bounded = ContractSpec {
        function: String::from("mul_loop"),
        params: BTreeMap::from([
            (String::from("n"), String::from("u64")),
            (String::from("x"), String::from("u64")),
        ]),
        requires_expr: String::from("n <= 8 && x <= 1000"),
        ensures_expr: String::from("result == n * x"),
    };
    let res = verify_binary_b2_smt(
        &offline,
        &elf,
        &bounded,
        &[String::from("n"), String::from("x")],
        "u64",
        false,
        None,
        &RunnerLimits::default(),
    );
    assert_eq!(res.status, AdapterStatus::Proved, "raw={}", res.raw_output);
    assert_eq!(res.assurance_level, "V3");

    // Under-constrained bound (n <= 20 exceeds MAX_LOOP_UNROLL = 16): unwinding assertion MUST refute!
    let unbounded = ContractSpec {
        function: String::from("mul_loop"),
        params: BTreeMap::from([
            (String::from("n"), String::from("u64")),
            (String::from("x"), String::from("u64")),
        ]),
        requires_expr: String::from("n <= 20 && x <= 1000"),
        ensures_expr: String::from("result == n * x"),
    };
    let bad = verify_binary_b2_smt(
        &offline,
        &elf,
        &unbounded,
        &[String::from("n"), String::from("x")],
        "u64",
        false,
        None,
        &RunnerLimits::default(),
    );
    assert_eq!(
        bad.status,
        AdapterStatus::Counterexample,
        "expected unwinding assertion counterexample, got: {:?}",
        bad.status
    );
}

#[test]
fn b2_inlines_intra_binary_call_and_host_inline_never_rust_fn() {
    let tmp = tempfile::tempdir().unwrap();
    let offline = MockRunner::new(Vec::<String>::new(), vec![]);

    // Multi-symbol x86-64 ELF64:
    //   caller @ 0x1000: call +0x1b (target 0x1020); add rax, 5; ret
    //   helper @ 0x1020: mov rax, rdi; add rax, rax; ret  (returns 2 * x)
    //   Total: caller(x) == 2 * x + 5
    let caller_code: &[u8] = &[
        0xe8, 0x1b, 0x00, 0x00, 0x00, // call 0x1000 + 5 + 0x1b = 0x1020
        0x48, 0x83, 0xc0, 0x05, // add rax, 5
        0xc3, // ret
    ];
    let helper_code: &[u8] = &[
        0x48, 0x89, 0xf8, // mov rax, rdi
        0x48, 0x01, 0xc0, // add rax, rax
        0xc3, // ret
    ];
    let elf = tmp.path().join("call_inline.elf");
    std::fs::write(
        &elf,
        make_test_elf64_multi(
            62,
            &[
                ("caller", 0x1000, caller_code),
                ("helper", 0x1020, helper_code),
            ],
        ),
    )
    .unwrap();

    let contract = ContractSpec {
        function: String::from("caller"),
        params: BTreeMap::from([(String::from("x"), String::from("u64"))]),
        requires_expr: String::from("x <= 1000"),
        ensures_expr: String::from("result == x * 2 + 5"),
    };
    let res = verify_binary_b2_smt(
        &offline,
        &elf,
        &contract,
        &[String::from("x")],
        "u64",
        false,
        None,
        &RunnerLimits::default(),
    );
    assert_eq!(res.status, AdapterStatus::Proved, "raw={}", res.raw_output);
    assert_eq!(res.assurance_level, "V3");

    // Also test a real host-compiled Rust `#[inline(never)]` intra-binary CALL when rustc is available
    let host_runner = crate::runner::local::LocalSandboxedRunner::new();
    if host_runner.tool_available("rustc") && cfg!(target_os = "linux") {
        let rs_src = tmp.path().join("inline_never.rs");
        let so_out = tmp.path().join("libinline_never.so");
        std::fs::write(
            &rs_src,
            "#[inline(never)]\nfn helper_dbl(x: u64) -> u64 { x.wrapping_mul(2) }\n#[no_mangle]\npub extern \"C\" fn caller_fn(x: u64) -> u64 { helper_dbl(x).wrapping_add(5) }\n",
        )
        .unwrap();
        let compile = host_runner.run(
            &CommandSpec::new(
                "rustc",
                [
                    "--crate-type=cdylib",
                    "-C",
                    "opt-level=2",
                    &rs_src.to_string_lossy(),
                    "-o",
                    &so_out.to_string_lossy(),
                ],
            ),
            &RunnerLimits::default(),
        );
        if compile.status == RunStatus::Success && so_out.is_file() {
            let host_contract = ContractSpec {
                function: String::from("caller_fn"),
                params: BTreeMap::from([(String::from("x"), String::from("u64"))]),
                requires_expr: String::from("x <= 1000"),
                ensures_expr: String::from("result == x * 2 + 5"),
            };
            let host_res = verify_binary_b2_smt(
                &offline,
                &so_out,
                &host_contract,
                &[String::from("x")],
                "u64",
                false,
                None,
                &RunnerLimits::default(),
            );
            assert_eq!(
                host_res.status,
                AdapterStatus::Proved,
                "real rustc #[inline(never)] call failed: {}",
                host_res.raw_output
            );
            assert_eq!(host_res.assurance_level, "V3");
        }
    }
}

#[test]
fn b2_proves_symbolic_stack_array_qfabv_and_catches_hidden_magic_backdoor() {
    let tmp = tempfile::tempdir().unwrap();
    let offline = MockRunner::new(Vec::<String>::new(), vec![]);

    // 1. Symbolic stack array indexing (`QF_ABV` store-load forwarding):
    //   pick(idx: rdi, a: rsi, b: rdx) -> rax:
    //     sub rsp, 16                ; 48 83 ec 10
    //     mov [rsp], rsi             ; 48 89 34 24
    //     mov [rsp + 8], rdx         ; 48 89 54 24 08
    //     and rdi, 1                 ; 48 83 e7 01
    //     mov rax, [rsp + rdi*8]     ; 48 8b 04 fc
    //     add rsp, 16                ; 48 83 c4 10
    //     ret                        ; c3
    let arr_code: &[u8] = &[
        0x48, 0x83, 0xec, 0x10, 0x48, 0x89, 0x34, 0x24, 0x48, 0x89, 0x54, 0x24, 0x08, 0x48, 0x83,
        0xe7, 0x01, 0x48, 0x8b, 0x04, 0xfc, 0x48, 0x83, 0xc4, 0x10, 0xc3,
    ];
    let elf_arr = tmp.path().join("arr.elf");
    std::fs::write(
        &elf_arr,
        make_test_elf64_multi(62, &[("pick", 0x1000, arr_code)]),
    )
    .unwrap();
    let arr_contract = ContractSpec {
        function: String::from("pick"),
        params: BTreeMap::from([
            (String::from("idx"), String::from("u64")),
            (String::from("a"), String::from("u64")),
            (String::from("b"), String::from("u64")),
        ]),
        requires_expr: String::from("idx <= 100 && a <= 1000 && b <= 1000"),
        ensures_expr: String::from(
            "((idx & 1) == 0 ==> result == a) && ((idx & 1) == 1 ==> result == b)",
        ),
    };
    let arr_res = verify_binary_b2_smt(
        &offline,
        &elf_arr,
        &arr_contract,
        &[String::from("idx"), String::from("a"), String::from("b")],
        "u64",
        false,
        None,
        &RunnerLimits::default(),
    );
    assert_eq!(
        arr_res.status,
        AdapterStatus::Proved,
        "raw={}",
        arr_res.raw_output
    );
    assert_eq!(arr_res.assurance_level, "V3");

    // 2. Hidden magic-value backdoor: `if x == 0x1337_cafe { return 0; } else { return x + 1; }`
    //    Boundary simulators miss this, but `cellproof-qfbv-cdcl` finds exact x = 322423550!
    //    0: 48 8d 47 01             lea rax, [rdi + 1]
    //    4: 48 81 ff fe ca 37 13    cmp rdi, 0x1337cafe
    //   11: 75 02                   jne +2 (-> 15: ret)
    //   13: 31 c0                   xor eax, eax
    //   15: c3                      ret
    let backdoor_code: &[u8] = &[
        0x48, 0x8d, 0x47, 0x01, 0x48, 0x81, 0xff, 0xfe, 0xca, 0x37, 0x13, 0x75, 0x02, 0x31, 0xc0,
        0xc3,
    ];
    let elf_bd = tmp.path().join("backdoor.elf");
    std::fs::write(
        &elf_bd,
        make_test_elf64_multi(62, &[("inc_safe", 0x1000, backdoor_code)]),
    )
    .unwrap();
    let bd_contract = ContractSpec {
        function: String::from("inc_safe"),
        params: BTreeMap::from([(String::from("x"), String::from("u64"))]),
        requires_expr: String::from("x <= 1000000000"),
        ensures_expr: String::from("result == x + 1"),
    };
    let bd_res = verify_binary_b2_smt(
        &offline,
        &elf_bd,
        &bd_contract,
        &[String::from("x")],
        "u64",
        false,
        None,
        &RunnerLimits::default(),
    );
    assert_eq!(bd_res.status, AdapterStatus::Counterexample);
    assert_eq!(
        bd_res.counterexamples[0]
            .inputs
            .get("x")
            .map(String::as_str),
        Some("322423550")
    );
}

fn make_test_elf64_with_rodata(
    machine: u16,
    sym_name: &str,
    fn_vaddr: u64,
    code: &[u8],
    ro_vaddr: u64,
    rodata: &[u8],
) -> Vec<u8> {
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
    buf[60..62].copy_from_slice(&6u16.to_le_bytes()); // null, .text, .rodata, .symtab, .strtab, .shstrtab
    buf[62..64].copy_from_slice(&5u16.to_le_bytes());

    let text_off = buf.len();
    buf.extend_from_slice(code);
    let ro_off = buf.len();
    buf.extend_from_slice(rodata);

    let mut strtab = vec![0u8];
    let name_idx = strtab.len() as u32;
    strtab.extend_from_slice(sym_name.as_bytes());
    strtab.push(0);
    let strtab_off = buf.len();
    buf.extend_from_slice(&strtab);

    let mut symtab = vec![0u8; 24];
    let mut sym = [0u8; 24];
    sym[0..4].copy_from_slice(&name_idx.to_le_bytes());
    sym[4] = 0x12;
    sym[6..8].copy_from_slice(&1u16.to_le_bytes());
    sym[8..16].copy_from_slice(&fn_vaddr.to_le_bytes());
    sym[16..24].copy_from_slice(&(code.len() as u64).to_le_bytes());
    symtab.extend_from_slice(&sym);
    let symtab_off = buf.len();
    buf.extend_from_slice(&symtab);

    let mut shstrtab = vec![0u8];
    let n_text = shstrtab.len() as u32;
    shstrtab.extend_from_slice(b".text\0");
    let n_ro = shstrtab.len() as u32;
    shstrtab.extend_from_slice(b".rodata\0");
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
    buf.extend_from_slice(&mk_sh(n_text, 1, 0x6, fn_vaddr, text_off, code.len(), 0, 0));
    buf.extend_from_slice(&mk_sh(n_ro, 1, 0x2, ro_vaddr, ro_off, rodata.len(), 0, 0));
    buf.extend_from_slice(&mk_sh(n_sym, 2, 0, 0, symtab_off, symtab.len(), 4, 24));
    buf.extend_from_slice(&mk_sh(n_str, 3, 0, 0, strtab_off, strtab.len(), 0, 0));
    buf.extend_from_slice(&mk_sh(n_shstr, 3, 0, 0, shstr_off, shstrtab.len(), 0, 0));
    buf
}

#[test]
fn b2_proves_rodata_pc_relative_and_spec_v2_mut_ptr_and_struct_return_offline() {
    let tmp = tempfile::tempdir().unwrap();
    let offline = MockRunner::new(Vec::<String>::new(), vec![]);

    // 1. x86_64 RIP-relative `.rodata` lookup table `[10, 20, 30, 40]` at 0x2000:
    //    fn at 0x1000:
    //      0: 48 8d 05 f9 0f 00 00    lea rax, [rip + 0xff9]  -> 0x1007 + 0xff9 = 0x2000
    //      7: 0f b6 04 38             movzx eax, byte ptr [rax + rdi]
    //     11: c3                      ret
    let ro_code: &[u8] = &[
        0x48, 0x8d, 0x05, 0xf9, 0x0f, 0x00, 0x00, 0x0f, 0xb6, 0x04, 0x38, 0xc3,
    ];
    let elf_ro = tmp.path().join("rodata_lut.elf");
    std::fs::write(
        &elf_ro,
        make_test_elf64_with_rodata(62, "fee_lut", 0x1000, ro_code, 0x2000, &[10, 20, 30, 40]),
    )
    .unwrap();
    let ro_contract = ContractSpec {
        function: String::from("fee_lut"),
        params: BTreeMap::from([(String::from("tier"), String::from("u64"))]),
        requires_expr: String::from("tier <= 3"),
        ensures_expr: String::from("result == (tier + 1) * 10"),
    };
    let ro_res = verify_binary_b2_smt(
        &offline,
        &elf_ro,
        &ro_contract,
        &[String::from("tier")],
        "u64",
        true,
        None,
        &RunnerLimits::default(),
    );
    assert_eq!(
        ro_res.status,
        AdapterStatus::Proved,
        "x86_64 RIP-relative .rodata failed: {}",
        ro_res.raw_output
    );
    assert_eq!(ro_res.assurance_level, "V3");

    // 2. Spec Language v2 `*mut u64` pointer mutation + `old(balance)` on x86_64 SysV:
    //    uint64_t debit(uint64_t *balance /* rdi */, uint64_t amount /* rsi */):
    //      0: 48 8b 07        mov rax, [rdi]
    //      3: 48 29 f0        sub rax, rsi
    //      6: 48 89 07        mov [rdi], rax
    //      9: c3              ret
    let mut_code: &[u8] = &[0x48, 0x8b, 0x07, 0x48, 0x29, 0xf0, 0x48, 0x89, 0x07, 0xc3];
    let elf_mut = tmp.path().join("debit_mut.elf");
    std::fs::write(
        &elf_mut,
        make_test_elf64_multi(62, &[("debit", 0x1000, mut_code)]),
    )
    .unwrap();
    let mut_contract = ContractSpec {
        function: String::from("debit"),
        params: BTreeMap::from([
            (String::from("balance"), String::from("*mut u64")),
            (String::from("amount"), String::from("u64")),
        ]),
        requires_expr: String::from("balance <= 1000 && amount <= balance"),
        ensures_expr: String::from("balance == old(balance) - amount && result == balance"),
    };
    let mut_res = verify_binary_b2_smt(
        &offline,
        &elf_mut,
        &mut_contract,
        &[String::from("balance"), String::from("amount")],
        "u64",
        true,
        None,
        &RunnerLimits::default(),
    );
    assert_eq!(
        mut_res.status,
        AdapterStatus::Proved,
        "B2 *mut u64 old() failed: {}",
        mut_res.raw_output
    );
    assert_eq!(mut_res.assurance_level, "V3");

    // 3. Spec Language v2 2-register C-repr struct return `{ rights: u64, badge: u64 }` in rax:rdx:
    //    Cap attenuate(Cap c /* rdi=rights, rsi=badge */, u64 mask /* rdx */):
    //      0: 48 89 f8        mov rax, rdi      (rax = rights)
    //      3: 48 21 d0        and rax, rdx      (rax = rights & mask)
    //      6: 48 89 f2        mov rdx, rsi      (rdx = badge)
    //      9: c3              ret
    let cap_code: &[u8] = &[0x48, 0x89, 0xf8, 0x48, 0x21, 0xd0, 0x48, 0x89, 0xf2, 0xc3];
    let elf_cap = tmp.path().join("cap_struct.elf");
    std::fs::write(
        &elf_cap,
        make_test_elf64_multi(62, &[("attenuate", 0x1000, cap_code)]),
    )
    .unwrap();
    let cap_contract = ContractSpec {
        function: String::from("attenuate"),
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
    let cap_res = verify_binary_b2_smt(
        &offline,
        &elf_cap,
        &cap_contract,
        &[String::from("cap"), String::from("mask")],
        "{ rights: u64, badge: u64 }",
        true,
        None,
        &RunnerLimits::default(),
    );
    assert_eq!(
        cap_res.status,
        AdapterStatus::Proved,
        "B2 2-reg struct return failed: {}",
        cap_res.raw_output
    );
    assert_eq!(cap_res.assurance_level, "V3");
}

#[test]
fn b2_unified_68bit_contract_refutes_unguarded_u64_overflow_and_proves_wrap64() {
    let tmp = tempfile::tempdir().unwrap();
    let offline = MockRunner::new(Vec::<String>::new(), vec![]);

    // x86_64 SysV ABI: `mov rax, rdi; add rax, rsi; ret` (modular 64-bit wraparound addition)
    let add_code: &[u8] = &[0x48, 0x89, 0xf8, 0x48, 0x01, 0xf0, 0xc3];
    let elf = tmp.path().join("wrap_add.elf");
    std::fs::write(
        &elf,
        make_test_elf64_multi(62, &[("add_u64", 0x1000, add_code)]),
    )
    .unwrap();

    // 1. Mathematical contract `result == a + b` WITHOUT overflow precondition MUST BE REFUTED
    //    because 64-bit hardware `add` wraps modulo 2^64 while contracts evaluate in 68-bit math!
    let math_contract = ContractSpec {
        function: String::from("add_u64"),
        params: BTreeMap::from([
            (String::from("a"), String::from("u64")),
            (String::from("b"), String::from("u64")),
        ]),
        requires_expr: String::from("true"),
        ensures_expr: String::from("result == a + b"),
    };
    let refuted = verify_binary_b2_smt(
        &offline,
        &elf,
        &math_contract,
        &[String::from("a"), String::from("b")],
        "u64",
        false,
        None,
        &RunnerLimits::default(),
    );
    assert_eq!(
        refuted.status,
        AdapterStatus::Counterexample,
        "expected unguarded u64 overflow counterexample, got: {}",
        refuted.raw_output
    );
    let a_val: u128 = refuted.counterexamples[0].inputs["a"].parse().unwrap();
    let b_val: u128 = refuted.counterexamples[0].inputs["b"].parse().unwrap();
    assert!(
        a_val + b_val > u128::from(u64::MAX),
        "counterexample must witness true 64-bit overflow: a={a_val}, b={b_val}"
    );

    // 2. Explicit modular contract `result == wrap64(a + b)` MUST BE PROVED at V3!
    let wrap_contract = ContractSpec {
        function: String::from("add_u64"),
        params: BTreeMap::from([
            (String::from("a"), String::from("u64")),
            (String::from("b"), String::from("u64")),
        ]),
        requires_expr: String::from("true"),
        ensures_expr: String::from("result == wrap64(a + b)"),
    };
    let proved_wrap = verify_binary_b2_smt(
        &offline,
        &elf,
        &wrap_contract,
        &[String::from("a"), String::from("b")],
        "u64",
        false,
        None,
        &RunnerLimits::default(),
    );
    assert_eq!(
        proved_wrap.status,
        AdapterStatus::Proved,
        "wrap64(a + b) failed: {}",
        proved_wrap.raw_output
    );
    assert_eq!(proved_wrap.assurance_level, "V3");

    // 3. `wrapping_add(a, b)` builtin MUST ALSO BE PROVED at V3!
    let wadd_contract = ContractSpec {
        function: String::from("add_u64"),
        params: BTreeMap::from([
            (String::from("a"), String::from("u64")),
            (String::from("b"), String::from("u64")),
        ]),
        requires_expr: String::from("true"),
        ensures_expr: String::from("result == wrapping_add(a, b)"),
    };
    let proved_wadd = verify_binary_b2_smt(
        &offline,
        &elf,
        &wadd_contract,
        &[String::from("a"), String::from("b")],
        "u64",
        false,
        None,
        &RunnerLimits::default(),
    );
    assert_eq!(
        proved_wadd.status,
        AdapterStatus::Proved,
        "wrapping_add(a, b) failed: {}",
        proved_wadd.raw_output
    );
    assert_eq!(proved_wadd.assurance_level, "V3");
}

#[test]
fn b2_v015_v016_x86_flags_div_trap_dwarf_and_modular_call_summary() {
    let tmp = tempfile::tempdir().unwrap();
    let offline = MockRunner::new(Vec::<String>::new(), vec![]);

    // 1. x86_64 `add rax, rsi; setb al; movzx eax, al; ret` carry-flag test (exact FlagOp::AddX86):
    let carry_code: &[u8] = &[
        0x48, 0x89, 0xf8, 0x48, 0x01, 0xf0, 0x0f, 0x92, 0xc0, 0x0f, 0xb6, 0xc0, 0xc3,
    ];
    let elf_carry = tmp.path().join("carry.elf");
    std::fs::write(
        &elf_carry,
        make_test_elf64_multi(62, &[("add_ovf", 0x1000, carry_code)]),
    )
    .unwrap();
    let carry_contract = ContractSpec {
        function: String::from("add_ovf"),
        params: BTreeMap::from([
            (String::from("a"), String::from("u64")),
            (String::from("b"), String::from("u64")),
        ]),
        requires_expr: String::from("true"),
        ensures_expr: String::from(
            "((a + b > 18446744073709551615) ==> (result == 1)) && ((a + b <= 18446744073709551615) ==> (result == 0))",
        ),
    };
    let carry_res = verify_binary_b2_smt(
        &offline,
        &elf_carry,
        &carry_contract,
        &[String::from("a"), String::from("b")],
        "u64",
        true,
        None,
        &RunnerLimits::default(),
    );
    assert_eq!(
        carry_res.status,
        AdapterStatus::Proved,
        "x86 add carry flag failed: {}",
        carry_res.raw_output
    );

    // 2. x86_64 `#DE` divide-by-zero trap detection (`xor edx, edx; mov rax, rdi; div rsi; ret`)
    let div_code: &[u8] = &[0x31, 0xd2, 0x48, 0x89, 0xf8, 0x48, 0xf7, 0xf6, 0xc3];
    let elf_div = tmp.path().join("div_trap.elf");
    std::fs::write(
        &elf_div,
        make_test_elf64_multi(62, &[("raw_div", 0x1000, div_code)]),
    )
    .unwrap();
    let div_unsafe = ContractSpec {
        function: String::from("raw_div"),
        params: BTreeMap::from([
            (String::from("a"), String::from("u64")),
            (String::from("b"), String::from("u64")),
        ]),
        requires_expr: String::from("a <= 100 && b <= 10"),
        ensures_expr: String::from("result <= 100"),
    };
    let div_trap_res = verify_binary_b2_smt(
        &offline,
        &elf_div,
        &div_unsafe,
        &[String::from("a"), String::from("b")],
        "u64",
        false,
        None,
        &RunnerLimits::default(),
    );
    assert_eq!(
        div_trap_res.status,
        AdapterStatus::Counterexample,
        "expected #DE trap counterexample at b=0, got: {}",
        div_trap_res.raw_output
    );

    // 3. Modular call summary in B2 (`caller` calls `callee` via `e8 rel32`; `callee` body is
    //    intentionally unsupported `0f 0b` ud2 so ONLY modular summary can prove it!)
    //    caller @ 0x1000: call 0x1010 (rel32 = 0x1010 - 0x1005 = 0x0b); add rax, 1; ret
    let caller_code: &[u8] = &[
        0xe8, 0x0b, 0x00, 0x00, 0x00, // call 0x1010
        0x48, 0x83, 0xc0, 0x01, // add rax, 1
        0xc3, // ret
    ];
    let callee_stub: &[u8] = &[0x0f, 0x0b]; // ud2 (cannot be inlined!)
    let elf_mod = tmp.path().join("mod_call.elf");
    std::fs::write(
        &elf_mod,
        make_test_elf64_multi(
            62,
            &[
                ("caller", 0x1000, caller_code),
                ("callee", 0x1010, callee_stub),
            ],
        ),
    )
    .unwrap();
    let mut callees = BTreeMap::new();
    callees.insert(
        String::from("callee"),
        crate::adapters::CalleeContractSummary {
            contract: ContractSpec {
                function: String::from("callee"),
                params: BTreeMap::from([(String::from("x"), String::from("u64"))]),
                requires_expr: String::from("x <= 50"),
                ensures_expr: String::from("result == x + 10"),
            },
            param_order: vec![String::from("x")],
            return_type: String::from("u64"),
        },
    );
    let caller_ok_contract = ContractSpec {
        function: String::from("caller"),
        params: BTreeMap::from([(String::from("x"), String::from("u64"))]),
        requires_expr: String::from("x <= 50"),
        ensures_expr: String::from("result == x + 11"),
    };
    let mod_ok = verify_binary_b2_smt_with_callees(
        &offline,
        &elf_mod,
        &caller_ok_contract,
        &[String::from("x")],
        "u64",
        true,
        None,
        &RunnerLimits::default(),
        &callees,
    );
    assert_eq!(
        mod_ok.status,
        AdapterStatus::Proved,
        "B2 modular call summary failed: {}",
        mod_ok.raw_output
    );

    // Violating callee precondition (`x <= 100` vs callee `x <= 50`) MUST produce Counterexample!
    let mut caller_bad_contract = caller_ok_contract;
    caller_bad_contract.requires_expr = String::from("x <= 100");
    let mod_bad = verify_binary_b2_smt_with_callees(
        &offline,
        &elf_mod,
        &caller_bad_contract,
        &[String::from("x")],
        "u64",
        true,
        None,
        &RunnerLimits::default(),
        &callees,
    );
    assert_eq!(
        mod_bad.status,
        AdapterStatus::Counterexample,
        "expected B2 modular callee precondition violation, got: {}",
        mod_bad.raw_output
    );

    // 4. Real `gcc -g` DWARF `.debug_line` counterexample line resolution
    let local = crate::runner::local::LocalSandboxedRunner::new();
    if local.tool_available("gcc") {
        let c_src = tmp.path().join("bug_line.c");
        let bin_g = tmp.path().join("libbug.so");
        std::fs::write(
            &c_src,
            "#include <stdint.h>\n\n\nuint64_t bad_inc(uint64_t x) {\n    return x + 2;\n}\n",
        )
        .unwrap();
        let cc = local.run(
            &CommandSpec::new(
                "gcc",
                [
                    "-g",
                    "-shared",
                    "-fPIC",
                    "-O0",
                    c_src.to_str().unwrap(),
                    "-o",
                    bin_g.to_str().unwrap(),
                ],
            ),
            &RunnerLimits::default(),
        );
        if cc.status == RunStatus::Success {
            let bad_c = ContractSpec {
                function: String::from("bad_inc"),
                params: BTreeMap::from([(String::from("x"), String::from("u64"))]),
                requires_expr: String::from("x <= 100"),
                ensures_expr: String::from("result == x + 1"),
            };
            let res = verify_binary_b2_smt(
                &offline,
                &bin_g,
                &bad_c,
                &[String::from("x")],
                "u64",
                false,
                None,
                &RunnerLimits::default(),
            );
            assert_eq!(res.status, AdapterStatus::Counterexample);
            assert!(
                res.counterexamples[0].file.ends_with("bug_line.c"),
                "expected DWARF file bug_line.c, got: {:?}",
                res.counterexamples[0]
            );
            assert!(
                res.counterexamples[0].line >= 4,
                "expected DWARF line >= 4, got: {}",
                res.counterexamples[0].line
            );
        }
    }
}

#[test]
fn v025_pic_jump_table_win64_shadow_arm64_msub_and_real_binary_hunt() {
    use crate::bug_hunt::FunctionHuntVerdict;

    let tmp = tempfile::tempdir().unwrap();
    let offline = MockRunner::new(Vec::<String>::new(), vec![]);

    // 1. x86_64 PIC `.rodata` relative switch jump table inside a > 1 KiB `.rodata` section
    //    (with embedded `ud2` guard after `jmp *%rax` — matching real rustc/LLVM codegen!):
    //      0x00: cmp rdi, 2        (48 83 ff 02)
    //      0x04: ja  +0x20 -> 0x26 (77 20)
    //      0x06: lea 0x10f3(%rip), rax -> table at 0x2100 (48 8d 05 f3 10 00 00)
    //      0x0d: movslq (%rax,%rdi,4), rcx (48 63 0c b8)
    //      0x11: add rcx, rax      (48 01 c8)
    //      0x14: jmp *%rax         (ff e0)
    //      0x16: ud2               (0f 0b)
    //      0x18: mov eax, 10; ret  (b8 0a 00 00 00 c3)
    //      0x1e: mov eax, 20; ret  (b8 14 00 00 00 c3)
    //      0x24: mov eax, 30; ret  (b8 1e 00 00 00 c3)
    //      0x2a: mov eax, 99; ret  (b8 63 00 00 00 c3)  <-- wait: ja target = 0x06 + 0x24 = 0x2a!
    let sw_code: Vec<u8> = vec![
        0x48, 0x83, 0xff, 0x02, // 0x00: cmp rdi, 2
        0x77, 0x24, // 0x04: ja 0x2a
        0x48, 0x8d, 0x05, 0xf3, 0x10, 0x00,
        0x00, // 0x06: lea 0x10f3(%rip), rax (0x100d+0x10f3=0x2100)
        0x48, 0x63, 0x0c, 0xb8, // 0x0d: movslq (%rax,%rdi,4), rcx
        0x48, 0x01, 0xc8, // 0x11: add rcx, rax
        0xff, 0xe0, // 0x14: jmp *%rax
        0x0f, 0x0b, // 0x16: ud2
        0xb8, 0x0a, 0x00, 0x00, 0x00, 0xc3, // 0x18: mov eax, 10; ret
        0xb8, 0x14, 0x00, 0x00, 0x00, 0xc3, // 0x1e: mov eax, 20; ret
        0xb8, 0x1e, 0x00, 0x00, 0x00, 0xc3, // 0x24: mov eax, 30; ret
        0xb8, 0x63, 0x00, 0x00, 0x00, 0xc3, // 0x2a: mov eax, 99; ret
    ];
    // `.rodata` at vaddr 0x2000, size 0x600 (> 1 KiB!): table at 0x2100 (off 0x100)
    // Entries are `target_vaddr - table_vaddr` (`0x1018 - 0x2100`, `0x101e - 0x2100`, `0x1024 - 0x2100`)
    let mut rodata = vec![0u8; 0x600];
    let e0 = (0x1018i64 - 0x2100i64) as i32;
    let e1 = (0x101ei64 - 0x2100i64) as i32;
    let e2 = (0x1024i64 - 0x2100i64) as i32;
    rodata[0x100..0x104].copy_from_slice(&e0.to_le_bytes());
    rodata[0x104..0x108].copy_from_slice(&e1.to_le_bytes());
    rodata[0x108..0x10c].copy_from_slice(&e2.to_le_bytes());

    let build_elf_with_ro = |code: &[u8], ro: &[u8]| -> Vec<u8> {
        let mut buf = vec![0u8; 64];
        buf[0..4].copy_from_slice(b"\x7fELF");
        buf[4] = 2;
        buf[5] = 1;
        buf[6] = 1;
        buf[16..18].copy_from_slice(&3u16.to_le_bytes());
        buf[18..20].copy_from_slice(&62u16.to_le_bytes());
        buf[20..24].copy_from_slice(&1u32.to_le_bytes());
        buf[52..54].copy_from_slice(&64u16.to_le_bytes());
        buf[58..60].copy_from_slice(&64u16.to_le_bytes());
        buf[60..62].copy_from_slice(&6u16.to_le_bytes());
        buf[62..64].copy_from_slice(&5u16.to_le_bytes());
        let text_off = buf.len();
        buf.extend_from_slice(code);
        let ro_off = buf.len();
        buf.extend_from_slice(ro);
        let strtab = b"\0switch_fn\0";
        let str_off = buf.len();
        buf.extend_from_slice(strtab);
        let mut symtab = vec![0u8; 24];
        let mut s = [0u8; 24];
        s[0..4].copy_from_slice(&1u32.to_le_bytes());
        s[4] = 0x12;
        s[6..8].copy_from_slice(&1u16.to_le_bytes());
        s[8..16].copy_from_slice(&0x1000u64.to_le_bytes());
        s[16..24].copy_from_slice(&(code.len() as u64).to_le_bytes());
        symtab.extend_from_slice(&s);
        let sym_off = buf.len();
        buf.extend_from_slice(&symtab);
        let shstr = b"\0.text\0.rodata\0.symtab\0.strtab\0.shstrtab\0";
        let shstr_off = buf.len();
        buf.extend_from_slice(shstr);
        let shoff = buf.len();
        buf[40..48].copy_from_slice(&(shoff as u64).to_le_bytes());
        let mk_sh =
            |nm: u32, ty: u32, fl: u64, va: u64, off: usize, sz: usize, lnk: u32, esz: u64| {
                let mut h = [0u8; 64];
                h[0..4].copy_from_slice(&nm.to_le_bytes());
                h[4..8].copy_from_slice(&ty.to_le_bytes());
                h[8..16].copy_from_slice(&fl.to_le_bytes());
                h[16..24].copy_from_slice(&va.to_le_bytes());
                h[24..32].copy_from_slice(&(off as u64).to_le_bytes());
                h[32..40].copy_from_slice(&(sz as u64).to_le_bytes());
                h[40..44].copy_from_slice(&lnk.to_le_bytes());
                h[56..64].copy_from_slice(&esz.to_le_bytes());
                h
            };
        buf.extend_from_slice(&[0u8; 64]);
        buf.extend_from_slice(&mk_sh(1, 1, 0x6, 0x1000, text_off, code.len(), 0, 0));
        buf.extend_from_slice(&mk_sh(7, 1, 0x2, 0x2000, ro_off, ro.len(), 0, 0));
        buf.extend_from_slice(&mk_sh(15, 2, 0, 0, sym_off, symtab.len(), 4, 24));
        buf.extend_from_slice(&mk_sh(23, 3, 0, 0, str_off, strtab.len(), 0, 0));
        buf.extend_from_slice(&mk_sh(31, 3, 0, 0, shstr_off, shstr.len(), 0, 0));
        buf
    };

    let sw_elf_path = tmp.path().join("switch_ok.elf");
    std::fs::write(&sw_elf_path, build_elf_with_ro(&sw_code, &rodata)).unwrap();
    let sw_contract = ContractSpec {
        function: String::from("switch_fn"),
        params: BTreeMap::from([(String::from("k"), String::from("u64"))]),
        requires_expr: String::from("k <= 10"),
        ensures_expr: String::from(
            "(k == 0 ==> result == 10) && (k == 1 ==> result == 20) && (k == 2 ==> result == 30) && (k > 2 ==> result == 99)",
        ),
    };
    let sw_res = verify_binary_b2_smt(
        &offline,
        &sw_elf_path,
        &sw_contract,
        &[String::from("k")],
        "u64",
        true,
        None,
        &RunnerLimits::default(),
    );
    assert_eq!(
        sw_res.status,
        AdapterStatus::Proved,
        "PIC switch table failed: {}",
        sw_res.raw_output
    );
    assert_eq!(sw_res.assurance_level, "V3");

    // Remove the bounds check (`cmp rdi, 3` instead of `2`): `k == 3` reads entry 3 (`0` -> 0x2100 in .rodata!) -> MUST be caught!
    let mut bad_sw_code = sw_code.clone();
    bad_sw_code[3] = 0x03;
    let bad_sw_path = tmp.path().join("switch_oob.elf");
    std::fs::write(&bad_sw_path, build_elf_with_ro(&bad_sw_code, &rodata)).unwrap();
    let bad_hunt = hunt_binary_file(&bad_sw_path, &BinaryHuntOptions::default()).unwrap();
    assert_eq!(
        bad_hunt.bugs_found, 1,
        "expected OOB jump table bug: {bad_hunt:?}"
    );
    assert_eq!(bad_hunt.findings[0].bug_class, "InvalidIndirectBranch");

    // 2. Win64 PE32+: 32-byte shadow-space spill (`mov [rsp+8], rcx`) + 6-param stack args (`[rsp+40]`, `[rsp+48]`)
    //    sum6(a, b, c, d, e, f) = a + b + c + d + e + f
    let win6_code: Vec<u8> = vec![
        0x48, 0x89, 0x4c, 0x24, 0x08, // mov [rsp+8], rcx  (Win64 shadow space!)
        0x48, 0x8b, 0x44, 0x24, 0x08, // mov rax, [rsp+8]
        0x48, 0x01, 0xd0, // add rax, rdx
        0x4c, 0x01, 0xc0, // add rax, r8
        0x4c, 0x01, 0xc8, // add rax, r9
        0x48, 0x03, 0x44, 0x24, 0x28, // add rax, [rsp+0x28] (5th arg)
        0x48, 0x03, 0x44, 0x24, 0x30, // add rax, [rsp+0x30] (6th arg)
        0xc3, // ret
    ];
    let win6_path = tmp.path().join("win6.exe");
    std::fs::write(&win6_path, make_test_pe64_x64("sum6", &win6_code)).unwrap();
    let win6_contract = ContractSpec {
        function: String::from("sum6"),
        params: BTreeMap::from([
            (String::from("a"), String::from("u64")),
            (String::from("b"), String::from("u64")),
            (String::from("c"), String::from("u64")),
            (String::from("d"), String::from("u64")),
            (String::from("e"), String::from("u64")),
            (String::from("f"), String::from("u64")),
        ]),
        requires_expr: String::from(
            "a <= 100 && b <= 100 && c <= 100 && d <= 100 && e <= 100 && f <= 100",
        ),
        ensures_expr: String::from("result == a + b + c + d + e + f"),
    };
    let win6_res = verify_binary_b2_smt(
        &offline,
        &win6_path,
        &win6_contract,
        &[
            String::from("a"),
            String::from("b"),
            String::from("c"),
            String::from("d"),
            String::from("e"),
            String::from("f"),
        ],
        "u64",
        true,
        Some(TargetTriple::parse("windows-x64").unwrap()),
        &RunnerLimits::default(),
    );
    assert_eq!(
        win6_res.status,
        AdapterStatus::Proved,
        "Win64 shadow+stack args failed: {}",
        win6_res.raw_output
    );

    // 3. ARM64 Mach-O: `UDIV + MSUB` remainder (`a % b`) + `UXTB` + `TBZ`
    //    `uxtb w0, w0` (0x5300_1c00), `udiv x2, x0, x1` (0x9ac1_0802),
    //    `msub x0, x2, x1, x0` (0x9b01_8040), `ret` (0xd65f_03c0)
    let arm_rem_insns: [u32; 4] = [0x5300_1c00, 0x9ac1_0802, 0x9b01_8040, 0xd65f_03c0];
    let mut arm_rem_bytes = Vec::new();
    for insn in arm_rem_insns {
        arm_rem_bytes.extend_from_slice(&insn.to_le_bytes());
    }
    let arm_rem_path = tmp.path().join("arm_rem_macho");
    std::fs::write(
        &arm_rem_path,
        make_test_macho64_arm64("_rem_u8", &arm_rem_bytes),
    )
    .unwrap();
    let arm_rem_contract = ContractSpec {
        function: String::from("rem_u8"),
        params: BTreeMap::from([
            (String::from("a"), String::from("u8")),
            (String::from("b"), String::from("u8")),
        ]),
        requires_expr: String::from("b >= 1 && b <= 15"),
        ensures_expr: String::from("result == a % b && result < b"),
    };
    let arm_rem_res = verify_binary_b2_smt(
        &offline,
        &arm_rem_path,
        &arm_rem_contract,
        &[String::from("a"), String::from("b")],
        "u64",
        true,
        Some(TargetTriple::parse("macos-arm64").unwrap()),
        &RunnerLimits::default(),
    );
    assert_eq!(
        arm_rem_res.status,
        AdapterStatus::Proved,
        "ARM64 UDIV+MSUB+UXTB failed: {}",
        arm_rem_res.raw_output
    );

    // 4. Real `rustc -g` compiled ELF64 Zero-Spec Binary Bug Hunt:
    //    proves safe functions VerifiedSafe (RUP-checked), catches real overflow & div-by-zero
    //    via GOT `core::panicking::*` + DWARF line resolution, and skips slice-ref functions with 0 FPs!
    let local = crate::runner::local::LocalSandboxedRunner::new();
    if cfg!(target_os = "linux") && local.tool_available("rustc") {
        let rs_src = tmp.path().join("bin_hunt_target.rs");
        let bin_out = tmp.path().join("bin_hunt_target");
        std::fs::write(
            &rs_src,
            r#"#[inline(never)]
pub fn safe_clamp_u32(x: u32) -> u32 {
    if x > 1000 { 1000 } else { x }
}

#[inline(never)]
pub fn buggy_overflow_u32(x: u32) -> u32 {
    x + 1
}

#[inline(never)]
pub fn buggy_div_zero(a: u64, b: u64) -> u64 {
    a / b
}

#[inline(never)]
pub fn read_slice_first(s: &[u8]) -> u8 {
    if s.is_empty() { 0 } else { s[0] }
}

fn main() {
    let v = std::hint::black_box(10u32);
    std::hint::black_box(safe_clamp_u32(v));
    std::hint::black_box(buggy_overflow_u32(v));
    std::hint::black_box(buggy_div_zero(10, 2));
    std::hint::black_box(read_slice_first(&[1, 2]));
}
"#,
        )
        .unwrap();
        let rc = local.run(
            &CommandSpec::new(
                "rustc",
                [
                    "--edition=2021",
                    "-g",
                    "-C",
                    "overflow-checks=on",
                    rs_src.to_str().unwrap(),
                    "-o",
                    bin_out.to_str().unwrap(),
                ],
            ),
            &RunnerLimits::default(),
        );
        if rc.status == RunStatus::Success {
            let safe_rep = hunt_binary_file(
                &bin_out,
                &BinaryHuntOptions {
                    function_filter: Some(String::from("safe_clamp_u32")),
                    ..Default::default()
                },
            )
            .unwrap();
            assert_eq!(
                safe_rep.verified_safe, 1,
                "expected safe_clamp_u32 VerifiedSafe: {safe_rep:?}"
            );
            assert_eq!(safe_rep.bugs_found, 0);

            let ovf_rep = hunt_binary_file(
                &bin_out,
                &BinaryHuntOptions {
                    function_filter: Some(String::from("buggy_overflow_u32")),
                    ..Default::default()
                },
            )
            .unwrap();
            assert_eq!(
                ovf_rep.bugs_found, 1,
                "expected buggy_overflow_u32 BugFound: {ovf_rep:?}"
            );
            assert_eq!(ovf_rep.findings[0].bug_class, "ArithmeticOverflow");
            assert!(
                ovf_rep.findings[0].file.ends_with("bin_hunt_target.rs"),
                "expected DWARF file bin_hunt_target.rs, got {:?}",
                ovf_rep.findings[0]
            );
            assert!(
                (7..=9).contains(&ovf_rep.findings[0].line),
                "expected DWARF line 7..=9, got {:?}",
                ovf_rep.findings[0]
            );

            let div_rep = hunt_binary_file(
                &bin_out,
                &BinaryHuntOptions {
                    function_filter: Some(String::from("buggy_div_zero")),
                    ..Default::default()
                },
            )
            .unwrap();
            assert_eq!(
                div_rep.bugs_found, 1,
                "expected buggy_div_zero BugFound: {div_rep:?}"
            );
            assert_eq!(div_rep.findings[0].bug_class, "DivisionByZero");
            assert!(
                (12..=14).contains(&div_rep.findings[0].line),
                "expected DWARF line 12..=14, got {:?}",
                div_rep.findings[0]
            );

            let ptr_rep = hunt_binary_file(
                &bin_out,
                &BinaryHuntOptions {
                    function_filter: Some(String::from("read_slice_first")),
                    ..Default::default()
                },
            )
            .unwrap();
            assert_eq!(
                ptr_rep.bugs_found, 0,
                "must NOT false-positive on slice param: {ptr_rep:?}"
            );
            assert_eq!(
                ptr_rep.functions[0].verdict,
                FunctionHuntVerdict::SkippedUnsupported
            );
        }
    }
}
