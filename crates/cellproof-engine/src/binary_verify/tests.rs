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
