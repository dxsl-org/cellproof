/-
  CellProofArm64.IsaSubset — Bit-precise AArch64 (ARM64) user-mode instruction semantics in Lean 4
  for macOS Mach-O ARM64, Linux ELF64 AArch64, Windows PE32+ ARM64, and CellOS ARM64 binaries.
  Fails closed to `(false, 0#64)` on any unmodeled instruction or fuel exhaustion.
-/

namespace CellProofArm64

inductive Reg where
  | x0 | x1 | x2 | x3 | x4 | x5 | x6 | x7
  | x8 | x9 | x10 | x11 | x12 | x13 | x14 | x15
  | x16 | x17 | x18 | x19 | x20 | x21 | x22 | x23
  | x24 | x25 | x26 | x27 | x28 | x29 | x30 | xzr
  deriving DecidableEq, Repr

inductive Width where
  | w32
  | w64
  deriving DecidableEq, Repr

inductive Cond where
  | eq | ne | cs | cc | hi | ls | ge | lt | gt | le
  deriving DecidableEq, Repr

structure Nzcv where
  n : Bool := false
  z : Bool := false
  c : Bool := false
  v : Bool := false
  deriving DecidableEq, Repr

structure ArmState where
  regs : Reg → BitVec 64 := fun _ => 0#64
  flags : Nzcv := {}
  stack : List (BitVec 64) := []
  memBase : BitVec 64 := 0#64
  memSlice : List (BitVec 8) := []

@[simp] def maskW : Width → BitVec 64 → BitVec 64
  | .w64, v => v
  | .w32, v => (v.truncate 32).zeroExtend 64

@[simp] def ArmState.get (s : ArmState) : Reg → BitVec 64
  | .xzr => 0#64
  | r => s.regs r

@[simp] def ArmState.set (s : ArmState) (w : Width) (r : Reg) (v : BitVec 64) : ArmState :=
  match r with
  | .xzr => s
  | _ => { s with regs := fun q => if q == r then maskW w v else s.regs q }

@[simp] def evalCond (f : Nzcv) : Cond → Bool
  | .eq => f.z
  | .ne => !f.z
  | .cs => f.c
  | .cc => !f.c
  | .hi => f.c && !f.z
  | .ls => !f.c || f.z
  | .ge => f.n == f.v
  | .lt => f.n != f.v
  | .gt => !f.z && (f.n == f.v)
  | .le => f.z || (f.n != f.v)

@[simp] def subFlags : Width → BitVec 64 → BitVec 64 → BitVec 64 × Nzcv
  | .w64, a, b =>
    let res := a - b
    (res, { n := res.msb, z := (res == 0#64), c := !BitVec.ult a b, v := (a.msb != b.msb) && (res.msb != a.msb) })
  | .w32, a, b =>
    let a32 := a.truncate 32
    let b32 := b.truncate 32
    let res32 := a32 - b32
    (res32.zeroExtend 64, { n := res32.msb, z := (res32 == 0#32), c := !BitVec.ult a32 b32, v := (a32.msb != b32.msb) && (res32.msb != a32.msb) })

@[simp] def subFlags64 (a b : BitVec 64) : BitVec 64 × Nzcv :=
  subFlags .w64 a b

@[simp] def addFlags : Width → BitVec 64 → BitVec 64 → BitVec 64 × Nzcv
  | .w64, a, b =>
    let res := a + b
    (res, { n := res.msb, z := (res == 0#64), c := BitVec.ult res a, v := (a.msb == b.msb) && (res.msb != a.msb) })
  | .w32, a, b =>
    let a32 := a.truncate 32
    let b32 := b.truncate 32
    let res32 := a32 + b32
    (res32.zeroExtend 64, { n := res32.msb, z := (res32 == 0#32), c := BitVec.ult res32 a32, v := (a32.msb == b32.msb) && (res32.msb != a32.msb) })

@[simp] def fetchByte : List (BitVec 8) → Nat → Option (BitVec 8)
  | [], _ => none
  | b :: _, 0 => some b
  | _ :: bs, n + 1 => fetchByte bs n

@[simp] def logicFlags : Width → BitVec 64 → Nzcv
  | .w64, v => { n := v.msb, z := (v == 0#64), c := false, v := false }
  | .w32, v =>
    let v32 := v.truncate 32
    { n := v32.msb, z := (v32 == 0#32), c := false, v := false }

@[simp] def shiftAmt (w : Width) (v : BitVec 64) : Nat :=
  match w with
  | .w64 => (v &&& 63#64).toNat
  | .w32 => (v &&& 31#64).toNat

/-- ARMv8-A `UDIV` yields `0` on division by zero. -/
@[simp] def armDivU (w : Width) (a b : BitVec 64) : BitVec 64 :=
  let a' := maskW w a
  let b' := maskW w b
  if b' == 0#64 then 0#64 else a' / b'

/-- ARMv8-A `SDIV` yields `0` on division by zero and `INT_MIN` on `INT_MIN / -1`. -/
@[simp] def armDivS : Width → BitVec 64 → BitVec 64 → BitVec 64
  | .w64, a, b =>
    if b == 0#64 then 0#64
    else if a == (1#64 <<< 63) && b == BitVec.allOnes 64 then a
    else BitVec.sdiv a b
  | .w32, a, b =>
    let a32 := a.truncate 32
    let b32 := b.truncate 32
    if b32 == 0#32 then 0#64
    else if a32 == (1#32 <<< 31) && b32 == BitVec.allOnes 32 then a32.zeroExtend 64
    else (BitVec.sdiv a32 b32).zeroExtend 64

@[simp] def armAsr (w : Width) (v : BitVec 64) (sh : Nat) : BitVec 64 :=
  match w with
  | .w64 => BitVec.sshiftRight v sh
  | .w32 => (BitVec.sshiftRight (v.truncate 32) sh).zeroExtend 64

inductive Instr where
  | nop
  | mov (w : Width) (dst : Reg) (src : Reg)
  | movz (w : Width) (dst : Reg) (imm : BitVec 64)
  | movn (w : Width) (dst : Reg) (imm : BitVec 64)
  | movk (w : Width) (dst : Reg) (imm16 : BitVec 64) (shift : Nat)
  | mvn (w : Width) (dst : Reg) (rm : Reg)
  | addReg (w : Width) (dst : Reg) (rn : Reg) (rm : Reg)
  | addImm (w : Width) (dst : Reg) (rn : Reg) (imm : BitVec 64)
  | addsReg (w : Width) (dst : Reg) (rn : Reg) (rm : Reg)
  | addsImm (w : Width) (dst : Reg) (rn : Reg) (imm : BitVec 64)
  | subReg (w : Width) (dst : Reg) (rn : Reg) (rm : Reg)
  | subImm (w : Width) (dst : Reg) (rn : Reg) (imm : BitVec 64)
  | subsReg (w : Width) (dst : Reg) (rn : Reg) (rm : Reg)
  | subsImm (w : Width) (dst : Reg) (rn : Reg) (imm : BitVec 64)
  | cmnReg (w : Width) (rn : Reg) (rm : Reg)
  | cmnImm (w : Width) (rn : Reg) (imm : BitVec 64)
  | pushReg (src : Reg)
  | popReg (dst : Reg)
  | loadByteChecked (dst : Reg) (idx : Nat)
  | andReg (w : Width) (dst : Reg) (rn : Reg) (rm : Reg)
  | bicReg (w : Width) (dst : Reg) (rn : Reg) (rm : Reg)
  | orrReg (w : Width) (dst : Reg) (rn : Reg) (rm : Reg)
  | ornReg (w : Width) (dst : Reg) (rn : Reg) (rm : Reg)
  | eorReg (w : Width) (dst : Reg) (rn : Reg) (rm : Reg)
  | eonReg (w : Width) (dst : Reg) (rn : Reg) (rm : Reg)
  | andsReg (w : Width) (dst : Reg) (rn : Reg) (rm : Reg)
  | tstReg (w : Width) (rn : Reg) (rm : Reg)
  | lslReg (w : Width) (dst : Reg) (rn : Reg) (rm : Reg)
  | lslImm (w : Width) (dst : Reg) (rn : Reg) (shamt : BitVec 64)
  | lsrReg (w : Width) (dst : Reg) (rn : Reg) (rm : Reg)
  | lsrImm (w : Width) (dst : Reg) (rn : Reg) (shamt : BitVec 64)
  | asrReg (w : Width) (dst : Reg) (rn : Reg) (rm : Reg)
  | asrImm (w : Width) (dst : Reg) (rn : Reg) (shamt : BitVec 64)
  | mulReg (w : Width) (dst : Reg) (rn : Reg) (rm : Reg)
  | udivReg (w : Width) (dst : Reg) (rn : Reg) (rm : Reg)
  | sdivReg (w : Width) (dst : Reg) (rn : Reg) (rm : Reg)
  | cmpReg (w : Width) (rn : Reg) (rm : Reg)
  | cmpImm (w : Width) (rn : Reg) (imm : BitVec 64)
  | csel (cnd : Cond) (w : Width) (dst : Reg) (rn : Reg) (rm : Reg)
  | csinc (cnd : Cond) (w : Width) (dst : Reg) (rn : Reg) (rm : Reg)
  | csinv (cnd : Cond) (w : Width) (dst : Reg) (rn : Reg) (rm : Reg)
  | csneg (cnd : Cond) (w : Width) (dst : Reg) (rn : Reg) (rm : Reg)
  | b (targetPc : Nat)
  | bcond (cnd : Cond) (targetPc : Nat)
  | cbz (w : Width) (rt : Reg) (targetPc : Nat)
  | cbnz (w : Width) (rt : Reg) (targetPc : Nat)
  | ret
  | unsupported (offset : Nat)
  deriving DecidableEq, Repr

@[simp] def fetchInstr : List Instr → Nat → Option Instr
  | [], _ => none
  | x :: _, 0 => some x
  | _ :: xs, n + 1 => fetchInstr xs n

@[simp] def calleeSavedPreserved (entry s : ArmState) : Bool :=
  s.get .x19 == entry.get .x19 && s.get .x20 == entry.get .x20 &&
  s.get .x21 == entry.get .x21 && s.get .x22 == entry.get .x22 &&
  s.get .x23 == entry.get .x23 && s.get .x24 == entry.get .x24 &&
  s.get .x25 == entry.get .x25 && s.get .x26 == entry.get .x26 &&
  s.get .x27 == entry.get .x27 && s.get .x28 == entry.get .x28 &&
  s.get .x29 == entry.get .x29

@[simp] def stepProg (prog : List Instr) (entry : ArmState) :
    Nat → Nat → ArmState → Bool × BitVec 64
  | 0, _, _ => (false, 0#64)
  | fuel + 1, pc, s =>
    match fetchInstr prog pc with
    | none => (false, 0#64)
    | some ins =>
      match ins with
      | .nop => stepProg prog entry fuel (pc + 1) s
      | .mov w dst src => stepProg prog entry fuel (pc + 1) (s.set w dst (s.get src))
      | .movz w dst imm => stepProg prog entry fuel (pc + 1) (s.set w dst imm)
      | .movn w dst imm => stepProg prog entry fuel (pc + 1) (s.set w dst (~~~imm))
      | .movk w dst imm16 shift =>
        let clearMask := ~~~((0xffff#64) <<< shift)
        let cur := maskW w (s.get dst)
        let next := (cur &&& clearMask) ||| ((imm16 &&& 0xffff#64) <<< shift)
        stepProg prog entry fuel (pc + 1) (s.set w dst next)
      | .mvn w dst rm => stepProg prog entry fuel (pc + 1) (s.set w dst (~~~(maskW w (s.get rm))))
      | .addReg w dst rn rm =>
        stepProg prog entry fuel (pc + 1) (s.set w dst (maskW w (s.get rn) + maskW w (s.get rm)))
      | .addImm w dst rn imm =>
        stepProg prog entry fuel (pc + 1) (s.set w dst (maskW w (s.get rn) + maskW w imm))
      | .addsReg w dst rn rm =>
        let p := addFlags w (s.get rn) (s.get rm)
        let s1 := s.set w dst p.1
        stepProg prog entry fuel (pc + 1) { s1 with flags := p.2 }
      | .addsImm w dst rn imm =>
        let p := addFlags w (s.get rn) imm
        let s1 := s.set w dst p.1
        stepProg prog entry fuel (pc + 1) { s1 with flags := p.2 }
      | .subReg w dst rn rm =>
        stepProg prog entry fuel (pc + 1) (s.set w dst (maskW w (s.get rn) - maskW w (s.get rm)))
      | .subImm w dst rn imm =>
        stepProg prog entry fuel (pc + 1) (s.set w dst (maskW w (s.get rn) - maskW w imm))
      | .subsReg w dst rn rm =>
        let p := subFlags w (s.get rn) (s.get rm)
        let s1 := s.set w dst p.1
        stepProg prog entry fuel (pc + 1) { s1 with flags := p.2 }
      | .subsImm w dst rn imm =>
        let p := subFlags w (s.get rn) imm
        let s1 := s.set w dst p.1
        stepProg prog entry fuel (pc + 1) { s1 with flags := p.2 }
      | .cmnReg w rn rm =>
        let p := addFlags w (s.get rn) (s.get rm)
        stepProg prog entry fuel (pc + 1) { s with flags := p.2 }
      | .cmnImm w rn imm =>
        let p := addFlags w (s.get rn) imm
        stepProg prog entry fuel (pc + 1) { s with flags := p.2 }
      | .pushReg src =>
        if s.stack.length < 16 then
          stepProg prog entry fuel (pc + 1) { s with stack := (s.get src) :: s.stack }
        else
          (false, 0#64)
      | .popReg dst =>
        match s.stack with
        | [] => (false, 0#64)
        | top :: rest =>
          let s1 := { s with stack := rest }
          stepProg prog entry fuel (pc + 1) (s1.set .w64 dst top)
      | .loadByteChecked dst idx =>
        match fetchByte s.memSlice idx with
        | none => (false, 0#64)
        | some b => stepProg prog entry fuel (pc + 1) (s.set .w64 dst (b.zeroExtend 64))
      | .andReg w dst rn rm =>
        stepProg prog entry fuel (pc + 1) (s.set w dst (maskW w (s.get rn) &&& maskW w (s.get rm)))
      | .bicReg w dst rn rm =>
        stepProg prog entry fuel (pc + 1) (s.set w dst (maskW w (s.get rn) &&& (~~~(maskW w (s.get rm)))))
      | .orrReg w dst rn rm =>
        stepProg prog entry fuel (pc + 1) (s.set w dst (maskW w (s.get rn) ||| maskW w (s.get rm)))
      | .ornReg w dst rn rm =>
        stepProg prog entry fuel (pc + 1) (s.set w dst (maskW w (s.get rn) ||| (~~~(maskW w (s.get rm)))))
      | .eorReg w dst rn rm =>
        stepProg prog entry fuel (pc + 1) (s.set w dst (maskW w (s.get rn) ^^^ maskW w (s.get rm)))
      | .eonReg w dst rn rm =>
        stepProg prog entry fuel (pc + 1) (s.set w dst (maskW w (s.get rn) ^^^ (~~~(maskW w (s.get rm)))))
      | .andsReg w dst rn rm =>
        let res := maskW w (s.get rn) &&& maskW w (s.get rm)
        let s1 := s.set w dst res
        stepProg prog entry fuel (pc + 1) { s1 with flags := logicFlags w res }
      | .tstReg w rn rm =>
        let res := maskW w (s.get rn) &&& maskW w (s.get rm)
        stepProg prog entry fuel (pc + 1) { s with flags := logicFlags w res }
      | .lslReg w dst rn rm =>
        let sh := shiftAmt w (s.get rm)
        stepProg prog entry fuel (pc + 1) (s.set w dst (maskW w (s.get rn) <<< sh))
      | .lslImm w dst rn shamt =>
        let sh := shiftAmt w shamt
        stepProg prog entry fuel (pc + 1) (s.set w dst (maskW w (s.get rn) <<< sh))
      | .lsrReg w dst rn rm =>
        let sh := shiftAmt w (s.get rm)
        stepProg prog entry fuel (pc + 1) (s.set w dst (maskW w (s.get rn) >>> sh))
      | .lsrImm w dst rn shamt =>
        let sh := shiftAmt w shamt
        stepProg prog entry fuel (pc + 1) (s.set w dst (maskW w (s.get rn) >>> sh))
      | .asrReg w dst rn rm =>
        let sh := shiftAmt w (s.get rm)
        stepProg prog entry fuel (pc + 1) (s.set w dst (armAsr w (s.get rn) sh))
      | .asrImm w dst rn shamt =>
        let sh := shiftAmt w shamt
        stepProg prog entry fuel (pc + 1) (s.set w dst (armAsr w (s.get rn) sh))
      | .mulReg w dst rn rm =>
        stepProg prog entry fuel (pc + 1) (s.set w dst (maskW w (s.get rn) * maskW w (s.get rm)))
      | .udivReg w dst rn rm =>
        stepProg prog entry fuel (pc + 1) (s.set w dst (armDivU w (s.get rn) (s.get rm)))
      | .sdivReg w dst rn rm =>
        stepProg prog entry fuel (pc + 1) (s.set w dst (armDivS w (s.get rn) (s.get rm)))
      | .cmpReg w rn rm =>
        let p := subFlags w (s.get rn) (s.get rm)
        stepProg prog entry fuel (pc + 1) { s with flags := p.2 }
      | .cmpImm w rn imm =>
        let p := subFlags w (s.get rn) imm
        stepProg prog entry fuel (pc + 1) { s with flags := p.2 }
      | .csel cnd w dst rn rm =>
        let v := if evalCond s.flags cnd then s.get rn else s.get rm
        stepProg prog entry fuel (pc + 1) (s.set w dst v)
      | .csinc cnd w dst rn rm =>
        let v := if evalCond s.flags cnd then s.get rn else s.get rm + 1#64
        stepProg prog entry fuel (pc + 1) (s.set w dst v)
      | .csinv cnd w dst rn rm =>
        let v := if evalCond s.flags cnd then s.get rn else ~~~(s.get rm)
        stepProg prog entry fuel (pc + 1) (s.set w dst v)
      | .csneg cnd w dst rn rm =>
        let v := if evalCond s.flags cnd then s.get rn else -(s.get rm)
        stepProg prog entry fuel (pc + 1) (s.set w dst v)
      | .b tgt => stepProg prog entry fuel tgt s
      | .bcond cnd tgt =>
        if evalCond s.flags cnd then stepProg prog entry fuel tgt s
        else stepProg prog entry fuel (pc + 1) s
      | .cbz w rt tgt =>
        if maskW w (s.get rt) == 0#64 then stepProg prog entry fuel tgt s
        else stepProg prog entry fuel (pc + 1) s
      | .cbnz w rt tgt =>
        if maskW w (s.get rt) != 0#64 then stepProg prog entry fuel tgt s
        else stepProg prog entry fuel (pc + 1) s
      | .ret =>
        if s.stack.isEmpty && calleeSavedPreserved entry s then (true, s.get .x0) else (false, 0#64)
      | .unsupported _ => (false, 0#64)

/-- Execute up to `fuel` steps starting at `pc`, returning `(ok, x0, x1)` for 2-register
    AAPCS64 aggregate (`<= 16` byte struct / tuple) returns. Fails closed on trap/unsupported. -/
@[simp] def stepProgPair (prog : List Instr) (entry : ArmState) :
    Nat → Nat → ArmState → Bool × BitVec 64 × BitVec 64
  | 0, _, _ => (false, 0#64, 0#64)
  | fuel + 1, pc, s =>
    match fetchInstr prog pc with
    | none => (false, 0#64, 0#64)
    | some ins =>
      match ins with
      | .nop => stepProgPair prog entry fuel (pc + 1) s
      | .mov w dst src => stepProgPair prog entry fuel (pc + 1) (s.set w dst (s.get src))
      | .movz w dst imm => stepProgPair prog entry fuel (pc + 1) (s.set w dst imm)
      | .movn w dst imm => stepProgPair prog entry fuel (pc + 1) (s.set w dst (~~~imm))
      | .movk w dst imm16 shift =>
        let clearMask := ~~~((0xffff#64) <<< shift)
        let cur := maskW w (s.get dst)
        let next := (cur &&& clearMask) ||| ((imm16 &&& 0xffff#64) <<< shift)
        stepProgPair prog entry fuel (pc + 1) (s.set w dst next)
      | .mvn w dst rm => stepProgPair prog entry fuel (pc + 1) (s.set w dst (~~~(maskW w (s.get rm))))
      | .addReg w dst rn rm =>
        stepProgPair prog entry fuel (pc + 1) (s.set w dst (maskW w (s.get rn) + maskW w (s.get rm)))
      | .addImm w dst rn imm =>
        stepProgPair prog entry fuel (pc + 1) (s.set w dst (maskW w (s.get rn) + maskW w imm))
      | .addsReg w dst rn rm =>
        let p := addFlags w (s.get rn) (s.get rm)
        let s1 := s.set w dst p.1
        stepProgPair prog entry fuel (pc + 1) { s1 with flags := p.2 }
      | .addsImm w dst rn imm =>
        let p := addFlags w (s.get rn) imm
        let s1 := s.set w dst p.1
        stepProgPair prog entry fuel (pc + 1) { s1 with flags := p.2 }
      | .subReg w dst rn rm =>
        stepProgPair prog entry fuel (pc + 1) (s.set w dst (maskW w (s.get rn) - maskW w (s.get rm)))
      | .subImm w dst rn imm =>
        stepProgPair prog entry fuel (pc + 1) (s.set w dst (maskW w (s.get rn) - maskW w imm))
      | .subsReg w dst rn rm =>
        let p := subFlags w (s.get rn) (s.get rm)
        let s1 := s.set w dst p.1
        stepProgPair prog entry fuel (pc + 1) { s1 with flags := p.2 }
      | .subsImm w dst rn imm =>
        let p := subFlags w (s.get rn) imm
        let s1 := s.set w dst p.1
        stepProgPair prog entry fuel (pc + 1) { s1 with flags := p.2 }
      | .cmnReg w rn rm =>
        let p := addFlags w (s.get rn) (s.get rm)
        stepProgPair prog entry fuel (pc + 1) { s with flags := p.2 }
      | .cmnImm w rn imm =>
        let p := addFlags w (s.get rn) imm
        stepProgPair prog entry fuel (pc + 1) { s with flags := p.2 }
      | .pushReg src =>
        if s.stack.length < 16 then
          stepProgPair prog entry fuel (pc + 1) { s with stack := (s.get src) :: s.stack }
        else
          (false, 0#64, 0#64)
      | .popReg dst =>
        match s.stack with
        | [] => (false, 0#64, 0#64)
        | top :: rest =>
          let s1 := { s with stack := rest }
          stepProgPair prog entry fuel (pc + 1) (s1.set .w64 dst top)
      | .loadByteChecked dst idx =>
        match fetchByte s.memSlice idx with
        | none => (false, 0#64, 0#64)
        | some b => stepProgPair prog entry fuel (pc + 1) (s.set .w64 dst (b.zeroExtend 64))
      | .andReg w dst rn rm =>
        stepProgPair prog entry fuel (pc + 1) (s.set w dst (maskW w (s.get rn) &&& maskW w (s.get rm)))
      | .bicReg w dst rn rm =>
        stepProgPair prog entry fuel (pc + 1) (s.set w dst (maskW w (s.get rn) &&& (~~~(maskW w (s.get rm)))))
      | .orrReg w dst rn rm =>
        stepProgPair prog entry fuel (pc + 1) (s.set w dst (maskW w (s.get rn) ||| maskW w (s.get rm)))
      | .ornReg w dst rn rm =>
        stepProgPair prog entry fuel (pc + 1) (s.set w dst (maskW w (s.get rn) ||| (~~~(maskW w (s.get rm)))))
      | .eorReg w dst rn rm =>
        stepProgPair prog entry fuel (pc + 1) (s.set w dst (maskW w (s.get rn) ^^^ maskW w (s.get rm)))
      | .eonReg w dst rn rm =>
        stepProgPair prog entry fuel (pc + 1) (s.set w dst (maskW w (s.get rn) ^^^ (~~~(maskW w (s.get rm)))))
      | .andsReg w dst rn rm =>
        let res := maskW w (s.get rn) &&& maskW w (s.get rm)
        let s1 := s.set w dst res
        stepProgPair prog entry fuel (pc + 1) { s1 with flags := logicFlags w res }
      | .tstReg w rn rm =>
        let res := maskW w (s.get rn) &&& maskW w (s.get rm)
        stepProgPair prog entry fuel (pc + 1) { s with flags := logicFlags w res }
      | .lslReg w dst rn rm =>
        let sh := shiftAmt w (s.get rm)
        stepProgPair prog entry fuel (pc + 1) (s.set w dst (maskW w (s.get rn) <<< sh))
      | .lslImm w dst rn shamt =>
        let sh := shiftAmt w shamt
        stepProgPair prog entry fuel (pc + 1) (s.set w dst (maskW w (s.get rn) <<< sh))
      | .lsrReg w dst rn rm =>
        let sh := shiftAmt w (s.get rm)
        stepProgPair prog entry fuel (pc + 1) (s.set w dst (maskW w (s.get rn) >>> sh))
      | .lsrImm w dst rn shamt =>
        let sh := shiftAmt w shamt
        stepProgPair prog entry fuel (pc + 1) (s.set w dst (maskW w (s.get rn) >>> sh))
      | .asrReg w dst rn rm =>
        let sh := shiftAmt w (s.get rm)
        stepProgPair prog entry fuel (pc + 1) (s.set w dst (armAsr w (s.get rn) sh))
      | .asrImm w dst rn shamt =>
        let sh := shiftAmt w shamt
        stepProgPair prog entry fuel (pc + 1) (s.set w dst (armAsr w (s.get rn) sh))
      | .mulReg w dst rn rm =>
        stepProgPair prog entry fuel (pc + 1) (s.set w dst (maskW w (s.get rn) * maskW w (s.get rm)))
      | .udivReg w dst rn rm =>
        stepProgPair prog entry fuel (pc + 1) (s.set w dst (armDivU w (s.get rn) (s.get rm)))
      | .sdivReg w dst rn rm =>
        stepProgPair prog entry fuel (pc + 1) (s.set w dst (armDivS w (s.get rn) (s.get rm)))
      | .cmpReg w rn rm =>
        let p := subFlags w (s.get rn) (s.get rm)
        stepProgPair prog entry fuel (pc + 1) { s with flags := p.2 }
      | .cmpImm w rn imm =>
        let p := subFlags w (s.get rn) imm
        stepProgPair prog entry fuel (pc + 1) { s with flags := p.2 }
      | .csel cnd w dst rn rm =>
        let v := if evalCond s.flags cnd then s.get rn else s.get rm
        stepProgPair prog entry fuel (pc + 1) (s.set w dst v)
      | .csinc cnd w dst rn rm =>
        let v := if evalCond s.flags cnd then s.get rn else s.get rm + 1#64
        stepProgPair prog entry fuel (pc + 1) (s.set w dst v)
      | .csinv cnd w dst rn rm =>
        let v := if evalCond s.flags cnd then s.get rn else ~~~(s.get rm)
        stepProgPair prog entry fuel (pc + 1) (s.set w dst v)
      | .csneg cnd w dst rn rm =>
        let v := if evalCond s.flags cnd then s.get rn else -(s.get rm)
        stepProgPair prog entry fuel (pc + 1) (s.set w dst v)
      | .b tgt => stepProgPair prog entry fuel tgt s
      | .bcond cnd tgt =>
        if evalCond s.flags cnd then stepProgPair prog entry fuel tgt s
        else stepProgPair prog entry fuel (pc + 1) s
      | .cbz w rt tgt =>
        if maskW w (s.get rt) == 0#64 then stepProgPair prog entry fuel tgt s
        else stepProgPair prog entry fuel (pc + 1) s
      | .cbnz w rt tgt =>
        if maskW w (s.get rt) != 0#64 then stepProgPair prog entry fuel tgt s
        else stepProgPair prog entry fuel (pc + 1) s
      | .ret =>
        if s.stack.isEmpty && calleeSavedPreserved entry s then (true, s.get .x0, s.get .x1) else (false, 0#64, 0#64)
      | .unsupported _ => (false, 0#64, 0#64)

end CellProofArm64
