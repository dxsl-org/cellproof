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

@[simp] def subFlags64 (a b : BitVec 64) : BitVec 64 × Nzcv :=
  let res := a - b
  (res, { n := res.msb, z := (res == 0#64), c := !BitVec.ult a b, v := (a.msb != b.msb) && (res.msb != a.msb) })

inductive Instr where
  | nop
  | mov (w : Width) (dst : Reg) (src : Reg)
  | movz (w : Width) (dst : Reg) (imm : BitVec 64)
  | addReg (w : Width) (dst : Reg) (rn : Reg) (rm : Reg)
  | addImm (w : Width) (dst : Reg) (rn : Reg) (imm : BitVec 64)
  | subReg (w : Width) (dst : Reg) (rn : Reg) (rm : Reg)
  | subImm (w : Width) (dst : Reg) (rn : Reg) (imm : BitVec 64)
  | andReg (w : Width) (dst : Reg) (rn : Reg) (rm : Reg)
  | orrReg (w : Width) (dst : Reg) (rn : Reg) (rm : Reg)
  | eorReg (w : Width) (dst : Reg) (rn : Reg) (rm : Reg)
  | cmpReg (w : Width) (rn : Reg) (rm : Reg)
  | cmpImm (w : Width) (rn : Reg) (imm : BitVec 64)
  | csel (cc : Cond) (w : Width) (dst : Reg) (rn : Reg) (rm : Reg)
  | b (targetPc : Nat)
  | bcond (cc : Cond) (targetPc : Nat)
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
      | .addReg w dst rn rm =>
        stepProg prog entry fuel (pc + 1) (s.set w dst (maskW w (s.get rn) + maskW w (s.get rm)))
      | .addImm w dst rn imm =>
        stepProg prog entry fuel (pc + 1) (s.set w dst (maskW w (s.get rn) + maskW w imm))
      | .subReg w dst rn rm =>
        stepProg prog entry fuel (pc + 1) (s.set w dst (maskW w (s.get rn) - maskW w (s.get rm)))
      | .subImm w dst rn imm =>
        stepProg prog entry fuel (pc + 1) (s.set w dst (maskW w (s.get rn) - maskW w imm))
      | .andReg w dst rn rm =>
        stepProg prog entry fuel (pc + 1) (s.set w dst (maskW w (s.get rn) &&& maskW w (s.get rm)))
      | .orrReg w dst rn rm =>
        stepProg prog entry fuel (pc + 1) (s.set w dst (maskW w (s.get rn) ||| maskW w (s.get rm)))
      | .eorReg w dst rn rm =>
        stepProg prog entry fuel (pc + 1) (s.set w dst (maskW w (s.get rn) ^^^ maskW w (s.get rm)))
      | .cmpReg w rn rm =>
        let p := subFlags64 (maskW w (s.get rn)) (maskW w (s.get rm))
        stepProg prog entry fuel (pc + 1) { s with flags := p.2 }
      | .cmpImm w rn imm =>
        let p := subFlags64 (maskW w (s.get rn)) (maskW w imm)
        stepProg prog entry fuel (pc + 1) { s with flags := p.2 }
      | .csel cc w dst rn rm =>
        let v := if evalCond s.flags cc then s.get rn else s.get rm
        stepProg prog entry fuel (pc + 1) (s.set w dst v)
      | .b tgt => stepProg prog entry fuel tgt s
      | .bcond cc tgt =>
        if evalCond s.flags cc then stepProg prog entry fuel tgt s
        else stepProg prog entry fuel (pc + 1) s
      | .ret =>
        if calleeSavedPreserved entry s then (true, s.get .x0) else (false, 0#64)
      | .unsupported _ => (false, 0#64)

end CellProofArm64
