import CellProofRiscv64.IsaSubset

namespace CellProofRiscv64

/-!
RISC-V 64 LP64 / CellOS bare-metal calling convention (`a0..a7` = `x10..x17` → `a0` = `x10`).
-/

@[simp] def initLp64_1 (s0 : RvState) (a0 : BitVec 64) : RvState :=
  s0.set .w64 .x10 a0

@[simp] def initLp64_2 (s0 : RvState) (a0 a1 : BitVec 64) : RvState :=
  (s0.set .w64 .x10 a0).set .w64 .x11 a1

@[simp] def initLp64_3 (s0 : RvState) (a0 a1 a2 : BitVec 64) : RvState :=
  ((s0.set .w64 .x10 a0).set .w64 .x11 a1).set .w64 .x12 a2

@[simp] def initLp64_4 (s0 : RvState) (a0 a1 a2 a3 : BitVec 64) : RvState :=
  (((s0.set .w64 .x10 a0).set .w64 .x11 a1).set .w64 .x12 a2).set .w64 .x13 a3

@[simp] def runLp64_1 (prog : List Instr) (fuel : Nat) (s0 : RvState) (a0 : BitVec 64) :
    Bool × BitVec 64 :=
  let st := initLp64_1 s0 a0
  stepProg prog st fuel 0 st

@[simp] def runLp64_2 (prog : List Instr) (fuel : Nat) (s0 : RvState) (a0 a1 : BitVec 64) :
    Bool × BitVec 64 :=
  let st := initLp64_2 s0 a0 a1
  stepProg prog st fuel 0 st

@[simp] def runLp64_3 (prog : List Instr) (fuel : Nat) (s0 : RvState)
    (a0 a1 a2 : BitVec 64) : Bool × BitVec 64 :=
  let st := initLp64_3 s0 a0 a1 a2
  stepProg prog st fuel 0 st

@[simp] def runLp64_4 (prog : List Instr) (fuel : Nat) (s0 : RvState)
    (a0 a1 a2 a3 : BitVec 64) : Bool × BitVec 64 :=
  let st := initLp64_4 s0 a0 a1 a2 a3
  stepProg prog st fuel 0 st

end CellProofRiscv64
