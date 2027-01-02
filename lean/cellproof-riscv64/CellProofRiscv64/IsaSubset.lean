/-
  CellProofRiscv64.IsaSubset — Bit-precise RV64IMAC (RISC-V 64) user-mode instruction semantics
  in Lean 4 for native CellOS `riscv64gc` and Linux ELF64 RISC-V 64 binaries.
  Fails closed to `(false, 0#64)` on any unmodeled instruction or fuel exhaustion.
-/

namespace CellProofRiscv64

inductive Reg where
  | x0  | x1  | x2  | x3  | x4  | x5  | x6  | x7
  | x8  | x9  | x10 | x11 | x12 | x13 | x14 | x15
  | x16 | x17 | x18 | x19 | x20 | x21 | x22 | x23
  | x24 | x25 | x26 | x27 | x28 | x29 | x30 | x31
  deriving DecidableEq, Repr

inductive Width where
  | w32
  | w64
  deriving DecidableEq, Repr

inductive BCond where
  | eq | ne | lt | ge | ltu | geu
  deriving DecidableEq, Repr

structure RvState where
  regs : Reg → BitVec 64 := fun _ => 0#64
  stack : List (BitVec 64) := []
  memBase : BitVec 64 := 0#64
  memSlice : List (BitVec 8) := []

/-- Per RV64I specification, `*W` 32-bit operations sign-extend bit 31 to 64 bits. -/
@[simp] def maskW : Width → BitVec 64 → BitVec 64
  | .w64, v => v
  | .w32, v => (v.truncate 32).signExtend 64

/-- Zero-extend 32-bit operand for unsigned 32-bit `SRLW` / `DIVUW` / `REMUW` operations. -/
@[simp] def zextW : Width → BitVec 64 → BitVec 64
  | .w64, v => v
  | .w32, v => (v.truncate 32).zeroExtend 64

@[simp] def RvState.get (s : RvState) : Reg → BitVec 64
  | .x0 => 0#64
  | r => s.regs r

@[simp] def RvState.set (s : RvState) (w : Width) (r : Reg) (v : BitVec 64) : RvState :=
  match r with
  | .x0 => s
  | _ => { s with regs := fun q => if q == r then maskW w v else s.regs q }

@[simp] def evalBCond (cc : BCond) (a b : BitVec 64) : Bool :=
  match cc with
  | .eq  => a == b
  | .ne  => a != b
  | .lt  => BitVec.slt a b
  | .ge  => !BitVec.slt a b
  | .ltu => BitVec.ult a b
  | .geu => !BitVec.ult a b

@[simp] def fetchByte : List (BitVec 8) → Nat → Option (BitVec 8)
  | [], _ => none
  | b :: _, 0 => some b
  | _ :: bs, n + 1 => fetchByte bs n

inductive Instr where
  | nop
  | pushReg (src : Reg)
  | popReg (dst : Reg)
  | loadByteChecked (dst : Reg) (idx : Nat)
  | li (rd : Reg) (imm : BitVec 64)
  | auipc (rd : Reg) (val : BitVec 64)
  | mv (rd : Reg) (rs : Reg)
  | addReg (w : Width) (rd rs1 rs2 : Reg)
  | addImm (w : Width) (rd rs1 : Reg) (imm : BitVec 64)
  | subReg (w : Width) (rd rs1 rs2 : Reg)
  | andReg (rd rs1 rs2 : Reg)
  | andImm (rd rs1 : Reg) (imm : BitVec 64)
  | orReg (rd rs1 rs2 : Reg)
  | orImm (rd rs1 : Reg) (imm : BitVec 64)
  | xorReg (rd rs1 rs2 : Reg)
  | xorImm (rd rs1 : Reg) (imm : BitVec 64)
  | sllReg (w : Width) (rd rs1 rs2 : Reg)
  | sllImm (w : Width) (rd rs1 : Reg) (shamt : BitVec 64)
  | srlReg (w : Width) (rd rs1 rs2 : Reg)
  | srlImm (w : Width) (rd rs1 : Reg) (shamt : BitVec 64)
  | sraReg (w : Width) (rd rs1 rs2 : Reg)
  | sraImm (w : Width) (rd rs1 : Reg) (shamt : BitVec 64)
  | sltReg (rd rs1 rs2 : Reg)
  | sltuReg (rd rs1 rs2 : Reg)
  | sltImm (rd rs1 : Reg) (imm : BitVec 64)
  | sltuImm (rd rs1 : Reg) (imm : BitVec 64)
  | mulReg (w : Width) (rd rs1 rs2 : Reg)
  | divReg (w : Width) (rd rs1 rs2 : Reg)
  | divuReg (w : Width) (rd rs1 rs2 : Reg)
  | remReg (w : Width) (rd rs1 rs2 : Reg)
  | remuReg (w : Width) (rd rs1 rs2 : Reg)
  | j (targetPc : Nat)
  | branch (cc : BCond) (rs1 rs2 : Reg) (targetPc : Nat)
  | ret
  | unsupported (offset : Nat)
  deriving DecidableEq, Repr

@[simp] def fetchInstr : List Instr → Nat → Option Instr
  | [], _ => none
  | x :: _, 0 => some x
  | _ :: xs, n + 1 => fetchInstr xs n

/-- LP64 ABI callee-saved registers: `sp` (`x2`), `s0..s1` (`x8..x9`), `s2..s11` (`x18..x27`). -/
@[simp] def calleeSavedPreserved (entry s : RvState) : Bool :=
  s.get .x2 == entry.get .x2 &&
  s.get .x8 == entry.get .x8 && s.get .x9 == entry.get .x9 &&
  s.get .x18 == entry.get .x18 && s.get .x19 == entry.get .x19 &&
  s.get .x20 == entry.get .x20 && s.get .x21 == entry.get .x21 &&
  s.get .x22 == entry.get .x22 && s.get .x23 == entry.get .x23 &&
  s.get .x24 == entry.get .x24 && s.get .x25 == entry.get .x25 &&
  s.get .x26 == entry.get .x26 && s.get .x27 == entry.get .x27

@[simp] def shiftAmt (w : Width) (v : BitVec 64) : Nat :=
  match w with
  | .w64 => (v &&& 63#64).toNat
  | .w32 => (v &&& 31#64).toNat

@[simp] def rvDivU64 (a b : BitVec 64) : BitVec 64 :=
  if b == 0#64 then BitVec.allOnes 64 else a / b

@[simp] def rvRemU64 (a b : BitVec 64) : BitVec 64 :=
  if b == 0#64 then a else a % b

@[simp] def rvDivS64 (a b : BitVec 64) : BitVec 64 :=
  if b == 0#64 then BitVec.allOnes 64
  else if a == (1#64 <<< 63) && b == BitVec.allOnes 64 then a
  else BitVec.sdiv a b

@[simp] def rvRemS64 (a b : BitVec 64) : BitVec 64 :=
  if b == 0#64 then a
  else if a == (1#64 <<< 63) && b == BitVec.allOnes 64 then 0#64
  else BitVec.srem a b

@[simp] def stepProg (prog : List Instr) (entry : RvState) :
    Nat → Nat → RvState → Bool × BitVec 64
  | 0, _, _ => (false, 0#64)
  | fuel + 1, pc, s =>
    match fetchInstr prog pc with
    | none => (false, 0#64)
    | some ins =>
      match ins with
      | .nop => stepProg prog entry fuel (pc + 1) s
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
      | .li rd imm => stepProg prog entry fuel (pc + 1) (s.set .w64 rd imm)
      | .auipc rd val => stepProg prog entry fuel (pc + 1) (s.set .w64 rd val)
      | .mv rd rs => stepProg prog entry fuel (pc + 1) (s.set .w64 rd (s.get rs))
      | .addReg w rd rs1 rs2 =>
        stepProg prog entry fuel (pc + 1) (s.set w rd (s.get rs1 + s.get rs2))
      | .addImm w rd rs1 imm =>
        stepProg prog entry fuel (pc + 1) (s.set w rd (s.get rs1 + imm))
      | .subReg w rd rs1 rs2 =>
        stepProg prog entry fuel (pc + 1) (s.set w rd (s.get rs1 - s.get rs2))
      | .andReg rd rs1 rs2 =>
        stepProg prog entry fuel (pc + 1) (s.set .w64 rd (s.get rs1 &&& s.get rs2))
      | .andImm rd rs1 imm =>
        stepProg prog entry fuel (pc + 1) (s.set .w64 rd (s.get rs1 &&& imm))
      | .orReg rd rs1 rs2 =>
        stepProg prog entry fuel (pc + 1) (s.set .w64 rd (s.get rs1 ||| s.get rs2))
      | .orImm rd rs1 imm =>
        stepProg prog entry fuel (pc + 1) (s.set .w64 rd (s.get rs1 ||| imm))
      | .xorReg rd rs1 rs2 =>
        stepProg prog entry fuel (pc + 1) (s.set .w64 rd (s.get rs1 ^^^ s.get rs2))
      | .xorImm rd rs1 imm =>
        stepProg prog entry fuel (pc + 1) (s.set .w64 rd (s.get rs1 ^^^ imm))
      | .sllReg w rd rs1 rs2 =>
        let sh := shiftAmt w (s.get rs2)
        stepProg prog entry fuel (pc + 1) (s.set w rd (s.get rs1 <<< sh))
      | .sllImm w rd rs1 shamt =>
        let sh := shiftAmt w shamt
        stepProg prog entry fuel (pc + 1) (s.set w rd (s.get rs1 <<< sh))
      | .srlReg w rd rs1 rs2 =>
        let sh := shiftAmt w (s.get rs2)
        let base : BitVec 64 := zextW w (s.get rs1)
        stepProg prog entry fuel (pc + 1) (s.set w rd (base >>> sh))
      | .srlImm w rd rs1 shamt =>
        let sh := shiftAmt w shamt
        let base : BitVec 64 := zextW w (s.get rs1)
        stepProg prog entry fuel (pc + 1) (s.set w rd (base >>> sh))
      | .sraReg w rd rs1 rs2 =>
        let sh := shiftAmt w (s.get rs2)
        stepProg prog entry fuel (pc + 1) (s.set w rd (BitVec.sshiftRight (maskW w (s.get rs1)) sh))
      | .sraImm w rd rs1 shamt =>
        let sh := shiftAmt w shamt
        stepProg prog entry fuel (pc + 1) (s.set w rd (BitVec.sshiftRight (maskW w (s.get rs1)) sh))
      | .sltReg rd rs1 rs2 =>
        let v := if BitVec.slt (s.get rs1) (s.get rs2) then 1#64 else 0#64
        stepProg prog entry fuel (pc + 1) (s.set .w64 rd v)
      | .sltuReg rd rs1 rs2 =>
        let v := if BitVec.ult (s.get rs1) (s.get rs2) then 1#64 else 0#64
        stepProg prog entry fuel (pc + 1) (s.set .w64 rd v)
      | .sltImm rd rs1 imm =>
        let v := if BitVec.slt (s.get rs1) imm then 1#64 else 0#64
        stepProg prog entry fuel (pc + 1) (s.set .w64 rd v)
      | .sltuImm rd rs1 imm =>
        let v := if BitVec.ult (s.get rs1) imm then 1#64 else 0#64
        stepProg prog entry fuel (pc + 1) (s.set .w64 rd v)
      | .mulReg w rd rs1 rs2 =>
        stepProg prog entry fuel (pc + 1) (s.set w rd (s.get rs1 * s.get rs2))
      | .divReg w rd rs1 rs2 =>
        stepProg prog entry fuel (pc + 1) (s.set w rd (rvDivS64 (maskW w (s.get rs1)) (maskW w (s.get rs2))))
      | .divuReg w rd rs1 rs2 =>
        let a : BitVec 64 := zextW w (s.get rs1)
        let b : BitVec 64 := zextW w (s.get rs2)
        stepProg prog entry fuel (pc + 1) (s.set w rd (rvDivU64 a b))
      | .remReg w rd rs1 rs2 =>
        stepProg prog entry fuel (pc + 1) (s.set w rd (rvRemS64 (maskW w (s.get rs1)) (maskW w (s.get rs2))))
      | .remuReg w rd rs1 rs2 =>
        let a : BitVec 64 := zextW w (s.get rs1)
        let b : BitVec 64 := zextW w (s.get rs2)
        stepProg prog entry fuel (pc + 1) (s.set w rd (rvRemU64 a b))
      | .j tgt => stepProg prog entry fuel tgt s
      | .branch cc rs1 rs2 tgt =>
        if evalBCond cc (s.get rs1) (s.get rs2) then stepProg prog entry fuel tgt s
        else stepProg prog entry fuel (pc + 1) s
      | .ret =>
        if s.stack.isEmpty && calleeSavedPreserved entry s then (true, s.get .x10) else (false, 0#64)
      | .unsupported _ => (false, 0#64)

/-- Execute up to `fuel` steps starting at `pc`, returning `(ok, x10, x11)` (`a0, a1`) for
    2-register LP64 aggregate (`<= 16` byte struct / tuple) returns. Fails closed on trap/unsupported. -/
@[simp] def stepProgPair (prog : List Instr) (entry : RvState) :
    Nat → Nat → RvState → Bool × BitVec 64 × BitVec 64
  | 0, _, _ => (false, 0#64, 0#64)
  | fuel + 1, pc, s =>
    match fetchInstr prog pc with
    | none => (false, 0#64, 0#64)
    | some ins =>
      match ins with
      | .nop => stepProgPair prog entry fuel (pc + 1) s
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
      | .li rd imm => stepProgPair prog entry fuel (pc + 1) (s.set .w64 rd imm)
      | .auipc rd val => stepProgPair prog entry fuel (pc + 1) (s.set .w64 rd val)
      | .mv rd rs => stepProgPair prog entry fuel (pc + 1) (s.set .w64 rd (s.get rs))
      | .addReg w rd rs1 rs2 =>
        stepProgPair prog entry fuel (pc + 1) (s.set w rd (s.get rs1 + s.get rs2))
      | .addImm w rd rs1 imm =>
        stepProgPair prog entry fuel (pc + 1) (s.set w rd (s.get rs1 + imm))
      | .subReg w rd rs1 rs2 =>
        stepProgPair prog entry fuel (pc + 1) (s.set w rd (s.get rs1 - s.get rs2))
      | .andReg rd rs1 rs2 =>
        stepProgPair prog entry fuel (pc + 1) (s.set .w64 rd (s.get rs1 &&& s.get rs2))
      | .andImm rd rs1 imm =>
        stepProgPair prog entry fuel (pc + 1) (s.set .w64 rd (s.get rs1 &&& imm))
      | .orReg rd rs1 rs2 =>
        stepProgPair prog entry fuel (pc + 1) (s.set .w64 rd (s.get rs1 ||| s.get rs2))
      | .orImm rd rs1 imm =>
        stepProgPair prog entry fuel (pc + 1) (s.set .w64 rd (s.get rs1 ||| imm))
      | .xorReg rd rs1 rs2 =>
        stepProgPair prog entry fuel (pc + 1) (s.set .w64 rd (s.get rs1 ^^^ s.get rs2))
      | .xorImm rd rs1 imm =>
        stepProgPair prog entry fuel (pc + 1) (s.set .w64 rd (s.get rs1 ^^^ imm))
      | .sllReg w rd rs1 rs2 =>
        let sh := shiftAmt w (s.get rs2)
        stepProgPair prog entry fuel (pc + 1) (s.set w rd (s.get rs1 <<< sh))
      | .sllImm w rd rs1 shamt =>
        let sh := shiftAmt w shamt
        stepProgPair prog entry fuel (pc + 1) (s.set w rd (s.get rs1 <<< sh))
      | .srlReg w rd rs1 rs2 =>
        let sh := shiftAmt w (s.get rs2)
        let base : BitVec 64 := zextW w (s.get rs1)
        stepProgPair prog entry fuel (pc + 1) (s.set w rd (base >>> sh))
      | .srlImm w rd rs1 shamt =>
        let sh := shiftAmt w shamt
        let base : BitVec 64 := zextW w (s.get rs1)
        stepProgPair prog entry fuel (pc + 1) (s.set w rd (base >>> sh))
      | .sraReg w rd rs1 rs2 =>
        let sh := shiftAmt w (s.get rs2)
        stepProgPair prog entry fuel (pc + 1) (s.set w rd (BitVec.sshiftRight (maskW w (s.get rs1)) sh))
      | .sraImm w rd rs1 shamt =>
        let sh := shiftAmt w shamt
        stepProgPair prog entry fuel (pc + 1) (s.set w rd (BitVec.sshiftRight (maskW w (s.get rs1)) sh))
      | .sltReg rd rs1 rs2 =>
        let v := if BitVec.slt (s.get rs1) (s.get rs2) then 1#64 else 0#64
        stepProgPair prog entry fuel (pc + 1) (s.set .w64 rd v)
      | .sltuReg rd rs1 rs2 =>
        let v := if BitVec.ult (s.get rs1) (s.get rs2) then 1#64 else 0#64
        stepProgPair prog entry fuel (pc + 1) (s.set .w64 rd v)
      | .sltImm rd rs1 imm =>
        let v := if BitVec.slt (s.get rs1) imm then 1#64 else 0#64
        stepProgPair prog entry fuel (pc + 1) (s.set .w64 rd v)
      | .sltuImm rd rs1 imm =>
        let v := if BitVec.ult (s.get rs1) imm then 1#64 else 0#64
        stepProgPair prog entry fuel (pc + 1) (s.set .w64 rd v)
      | .mulReg w rd rs1 rs2 =>
        stepProgPair prog entry fuel (pc + 1) (s.set w rd (s.get rs1 * s.get rs2))
      | .divReg w rd rs1 rs2 =>
        stepProgPair prog entry fuel (pc + 1) (s.set w rd (rvDivS64 (maskW w (s.get rs1)) (maskW w (s.get rs2))))
      | .divuReg w rd rs1 rs2 =>
        let a : BitVec 64 := zextW w (s.get rs1)
        let b : BitVec 64 := zextW w (s.get rs2)
        stepProgPair prog entry fuel (pc + 1) (s.set w rd (rvDivU64 a b))
      | .remReg w rd rs1 rs2 =>
        stepProgPair prog entry fuel (pc + 1) (s.set w rd (rvRemS64 (maskW w (s.get rs1)) (maskW w (s.get rs2))))
      | .remuReg w rd rs1 rs2 =>
        let a : BitVec 64 := zextW w (s.get rs1)
        let b : BitVec 64 := zextW w (s.get rs2)
        stepProgPair prog entry fuel (pc + 1) (s.set w rd (rvRemU64 a b))
      | .j tgt => stepProgPair prog entry fuel tgt s
      | .branch cc rs1 rs2 tgt =>
        if evalBCond cc (s.get rs1) (s.get rs2) then stepProgPair prog entry fuel tgt s
        else stepProgPair prog entry fuel (pc + 1) s
      | .ret =>
        if s.stack.isEmpty && calleeSavedPreserved entry s then (true, s.get .x10, s.get .x11) else (false, 0#64, 0#64)
      | .unsupported _ => (false, 0#64, 0#64)

end CellProofRiscv64
