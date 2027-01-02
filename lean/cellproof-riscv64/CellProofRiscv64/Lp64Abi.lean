import CellProofRiscv64.IsaSubset

namespace CellProofRiscv64

/-!
RISC-V 64 LP64 / CellOS bare-metal calling convention (`a0..a7` = `x10..x17` → `a0` = `x10`).
-/

@[simp] def entryState (s0 : RvState) : RvState :=
  { s0 with stack := [], memBase := 0#64, memSlice := [] }

@[simp] def initLp64_1 (s0 : RvState) (a0 : BitVec 64) : RvState :=
  (entryState s0).set .w64 .x10 a0

@[simp] def initLp64_2 (s0 : RvState) (a0 a1 : BitVec 64) : RvState :=
  ((entryState s0).set .w64 .x10 a0).set .w64 .x11 a1

@[simp] def initLp64_3 (s0 : RvState) (a0 a1 a2 : BitVec 64) : RvState :=
  (((entryState s0).set .w64 .x10 a0).set .w64 .x11 a1).set .w64 .x12 a2

@[simp] def initLp64_4 (s0 : RvState) (a0 a1 a2 a3 : BitVec 64) : RvState :=
  ((((entryState s0).set .w64 .x10 a0).set .w64 .x11 a1).set .w64 .x12 a2).set .w64 .x13 a3

@[simp] def initLp64_5 (s0 : RvState) (a0 a1 a2 a3 a4 : BitVec 64) : RvState :=
  (initLp64_4 s0 a0 a1 a2 a3).set .w64 .x14 a4

@[simp] def initLp64_6 (s0 : RvState) (a0 a1 a2 a3 a4 a5 : BitVec 64) : RvState :=
  (initLp64_5 s0 a0 a1 a2 a3 a4).set .w64 .x15 a5

@[simp] def initLp64_7 (s0 : RvState) (a0 a1 a2 a3 a4 a5 a6 : BitVec 64) : RvState :=
  (initLp64_6 s0 a0 a1 a2 a3 a4 a5).set .w64 .x16 a6

@[simp] def initLp64_8 (s0 : RvState) (a0 a1 a2 a3 a4 a5 a6 a7 : BitVec 64) : RvState :=
  (initLp64_7 s0 a0 a1 a2 a3 a4 a5 a6).set .w64 .x17 a7

@[simp] def runLp64_0 (prog : List Instr) (fuel : Nat) (s0 : RvState) :
    Bool × BitVec 64 :=
  let st := entryState s0
  stepProg prog st fuel 0 st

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

@[simp] def runLp64_5 (prog : List Instr) (fuel : Nat) (s0 : RvState)
    (a0 a1 a2 a3 a4 : BitVec 64) : Bool × BitVec 64 :=
  let st := initLp64_5 s0 a0 a1 a2 a3 a4
  stepProg prog st fuel 0 st

@[simp] def runLp64_6 (prog : List Instr) (fuel : Nat) (s0 : RvState)
    (a0 a1 a2 a3 a4 a5 : BitVec 64) : Bool × BitVec 64 :=
  let st := initLp64_6 s0 a0 a1 a2 a3 a4 a5
  stepProg prog st fuel 0 st

@[simp] def runLp64_7 (prog : List Instr) (fuel : Nat) (s0 : RvState)
    (a0 a1 a2 a3 a4 a5 a6 : BitVec 64) : Bool × BitVec 64 :=
  let st := initLp64_7 s0 a0 a1 a2 a3 a4 a5 a6
  stepProg prog st fuel 0 st

@[simp] def runLp64_8 (prog : List Instr) (fuel : Nat) (s0 : RvState)
    (a0 a1 a2 a3 a4 a5 a6 a7 : BitVec 64) : Bool × BitVec 64 :=
  let st := initLp64_8 s0 a0 a1 a2 a3 a4 a5 a6 a7
  stepProg prog st fuel 0 st

@[simp] def runLp64Pair0 (prog : List Instr) (fuel : Nat) (s0 : RvState) :
    Bool × BitVec 64 × BitVec 64 :=
  let st := entryState s0
  stepProgPair prog st fuel 0 st

@[simp] def runLp64Pair1 (prog : List Instr) (fuel : Nat) (s0 : RvState)
    (a0 : BitVec 64) : Bool × BitVec 64 × BitVec 64 :=
  let st := initLp64_1 s0 a0
  stepProgPair prog st fuel 0 st

@[simp] def runLp64Pair2 (prog : List Instr) (fuel : Nat) (s0 : RvState)
    (a0 a1 : BitVec 64) : Bool × BitVec 64 × BitVec 64 :=
  let st := initLp64_2 s0 a0 a1
  stepProgPair prog st fuel 0 st

@[simp] def runLp64Pair3 (prog : List Instr) (fuel : Nat) (s0 : RvState)
    (a0 a1 a2 : BitVec 64) : Bool × BitVec 64 × BitVec 64 :=
  let st := initLp64_3 s0 a0 a1 a2
  stepProgPair prog st fuel 0 st

@[simp] def runLp64Pair4 (prog : List Instr) (fuel : Nat) (s0 : RvState)
    (a0 a1 a2 a3 : BitVec 64) : Bool × BitVec 64 × BitVec 64 :=
  let st := initLp64_4 s0 a0 a1 a2 a3
  stepProgPair prog st fuel 0 st

@[simp] def runLp64Pair5 (prog : List Instr) (fuel : Nat) (s0 : RvState)
    (a0 a1 a2 a3 a4 : BitVec 64) : Bool × BitVec 64 × BitVec 64 :=
  let st := initLp64_5 s0 a0 a1 a2 a3 a4
  stepProgPair prog st fuel 0 st

@[simp] def runLp64Pair6 (prog : List Instr) (fuel : Nat) (s0 : RvState)
    (a0 a1 a2 a3 a4 a5 : BitVec 64) : Bool × BitVec 64 × BitVec 64 :=
  let st := initLp64_6 s0 a0 a1 a2 a3 a4 a5
  stepProgPair prog st fuel 0 st

@[simp] def runLp64Pair7 (prog : List Instr) (fuel : Nat) (s0 : RvState)
    (a0 a1 a2 a3 a4 a5 a6 : BitVec 64) : Bool × BitVec 64 × BitVec 64 :=
  let st := initLp64_7 s0 a0 a1 a2 a3 a4 a5 a6
  stepProgPair prog st fuel 0 st

@[simp] def runLp64Pair8 (prog : List Instr) (fuel : Nat) (s0 : RvState)
    (a0 a1 a2 a3 a4 a5 a6 a7 : BitVec 64) : Bool × BitVec 64 × BitVec 64 :=
  let st := initLp64_8 s0 a0 a1 a2 a3 a4 a5 a6 a7
  stepProgPair prog st fuel 0 st

end CellProofRiscv64
