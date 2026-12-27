import CellProofArm64.IsaSubset

namespace CellProofArm64

/-!
AAPCS64 / Apple Darwin ARM64 calling convention (`x0..x7` → `x0`).
-/

@[simp] def initAapcs1 (s0 : ArmState) (a0 : BitVec 64) : ArmState :=
  s0.set .w64 .x0 a0

@[simp] def initAapcs2 (s0 : ArmState) (a0 a1 : BitVec 64) : ArmState :=
  (s0.set .w64 .x0 a0).set .w64 .x1 a1

@[simp] def initAapcs3 (s0 : ArmState) (a0 a1 a2 : BitVec 64) : ArmState :=
  ((s0.set .w64 .x0 a0).set .w64 .x1 a1).set .w64 .x2 a2

@[simp] def initAapcs4 (s0 : ArmState) (a0 a1 a2 a3 : BitVec 64) : ArmState :=
  (((s0.set .w64 .x0 a0).set .w64 .x1 a1).set .w64 .x2 a2).set .w64 .x3 a3

@[simp] def runAapcs1 (prog : List Instr) (fuel : Nat) (s0 : ArmState) (a0 : BitVec 64) :
    Bool × BitVec 64 :=
  let st := initAapcs1 s0 a0
  stepProg prog st fuel 0 st

@[simp] def runAapcs2 (prog : List Instr) (fuel : Nat) (s0 : ArmState) (a0 a1 : BitVec 64) :
    Bool × BitVec 64 :=
  let st := initAapcs2 s0 a0 a1
  stepProg prog st fuel 0 st

@[simp] def runAapcs3 (prog : List Instr) (fuel : Nat) (s0 : ArmState)
    (a0 a1 a2 : BitVec 64) : Bool × BitVec 64 :=
  let st := initAapcs3 s0 a0 a1 a2
  stepProg prog st fuel 0 st

@[simp] def runAapcs4 (prog : List Instr) (fuel : Nat) (s0 : ArmState)
    (a0 a1 a2 a3 : BitVec 64) : Bool × BitVec 64 :=
  let st := initAapcs4 s0 a0 a1 a2 a3
  stepProg prog st fuel 0 st

end CellProofArm64
