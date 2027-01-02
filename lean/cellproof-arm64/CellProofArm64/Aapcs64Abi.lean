import CellProofArm64.IsaSubset

namespace CellProofArm64

/-!
AAPCS64 / Apple Darwin ARM64 calling convention (`x0..x7` → `x0`).
-/

@[simp] def entryState (s0 : ArmState) : ArmState :=
  { s0 with stack := [], memBase := 0#64, memSlice := [] }

@[simp] def initAapcs1 (s0 : ArmState) (a0 : BitVec 64) : ArmState :=
  (entryState s0).set .w64 .x0 a0

@[simp] def initAapcs2 (s0 : ArmState) (a0 a1 : BitVec 64) : ArmState :=
  ((entryState s0).set .w64 .x0 a0).set .w64 .x1 a1

@[simp] def initAapcs3 (s0 : ArmState) (a0 a1 a2 : BitVec 64) : ArmState :=
  (((entryState s0).set .w64 .x0 a0).set .w64 .x1 a1).set .w64 .x2 a2

@[simp] def initAapcs4 (s0 : ArmState) (a0 a1 a2 a3 : BitVec 64) : ArmState :=
  ((((entryState s0).set .w64 .x0 a0).set .w64 .x1 a1).set .w64 .x2 a2).set .w64 .x3 a3

@[simp] def initAapcs5 (s0 : ArmState) (a0 a1 a2 a3 a4 : BitVec 64) : ArmState :=
  (initAapcs4 s0 a0 a1 a2 a3).set .w64 .x4 a4

@[simp] def initAapcs6 (s0 : ArmState) (a0 a1 a2 a3 a4 a5 : BitVec 64) : ArmState :=
  (initAapcs5 s0 a0 a1 a2 a3 a4).set .w64 .x5 a5

@[simp] def initAapcs7 (s0 : ArmState) (a0 a1 a2 a3 a4 a5 a6 : BitVec 64) : ArmState :=
  (initAapcs6 s0 a0 a1 a2 a3 a4 a5).set .w64 .x6 a6

@[simp] def initAapcs8 (s0 : ArmState) (a0 a1 a2 a3 a4 a5 a6 a7 : BitVec 64) : ArmState :=
  (initAapcs7 s0 a0 a1 a2 a3 a4 a5 a6).set .w64 .x7 a7

@[simp] def runAapcs0 (prog : List Instr) (fuel : Nat) (s0 : ArmState) :
    Bool × BitVec 64 :=
  let st := entryState s0
  stepProg prog st fuel 0 st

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

@[simp] def runAapcs5 (prog : List Instr) (fuel : Nat) (s0 : ArmState)
    (a0 a1 a2 a3 a4 : BitVec 64) : Bool × BitVec 64 :=
  let st := initAapcs5 s0 a0 a1 a2 a3 a4
  stepProg prog st fuel 0 st

@[simp] def runAapcs6 (prog : List Instr) (fuel : Nat) (s0 : ArmState)
    (a0 a1 a2 a3 a4 a5 : BitVec 64) : Bool × BitVec 64 :=
  let st := initAapcs6 s0 a0 a1 a2 a3 a4 a5
  stepProg prog st fuel 0 st

@[simp] def runAapcs7 (prog : List Instr) (fuel : Nat) (s0 : ArmState)
    (a0 a1 a2 a3 a4 a5 a6 : BitVec 64) : Bool × BitVec 64 :=
  let st := initAapcs7 s0 a0 a1 a2 a3 a4 a5 a6
  stepProg prog st fuel 0 st

@[simp] def runAapcs8 (prog : List Instr) (fuel : Nat) (s0 : ArmState)
    (a0 a1 a2 a3 a4 a5 a6 a7 : BitVec 64) : Bool × BitVec 64 :=
  let st := initAapcs8 s0 a0 a1 a2 a3 a4 a5 a6 a7
  stepProg prog st fuel 0 st

@[simp] def runAapcsPair0 (prog : List Instr) (fuel : Nat) (s0 : ArmState) :
    Bool × BitVec 64 × BitVec 64 :=
  let st := entryState s0
  stepProgPair prog st fuel 0 st

@[simp] def runAapcsPair1 (prog : List Instr) (fuel : Nat) (s0 : ArmState)
    (a0 : BitVec 64) : Bool × BitVec 64 × BitVec 64 :=
  let st := initAapcs1 s0 a0
  stepProgPair prog st fuel 0 st

@[simp] def runAapcsPair2 (prog : List Instr) (fuel : Nat) (s0 : ArmState)
    (a0 a1 : BitVec 64) : Bool × BitVec 64 × BitVec 64 :=
  let st := initAapcs2 s0 a0 a1
  stepProgPair prog st fuel 0 st

@[simp] def runAapcsPair3 (prog : List Instr) (fuel : Nat) (s0 : ArmState)
    (a0 a1 a2 : BitVec 64) : Bool × BitVec 64 × BitVec 64 :=
  let st := initAapcs3 s0 a0 a1 a2
  stepProgPair prog st fuel 0 st

@[simp] def runAapcsPair4 (prog : List Instr) (fuel : Nat) (s0 : ArmState)
    (a0 a1 a2 a3 : BitVec 64) : Bool × BitVec 64 × BitVec 64 :=
  let st := initAapcs4 s0 a0 a1 a2 a3
  stepProgPair prog st fuel 0 st

@[simp] def runAapcsPair5 (prog : List Instr) (fuel : Nat) (s0 : ArmState)
    (a0 a1 a2 a3 a4 : BitVec 64) : Bool × BitVec 64 × BitVec 64 :=
  let st := initAapcs5 s0 a0 a1 a2 a3 a4
  stepProgPair prog st fuel 0 st

@[simp] def runAapcsPair6 (prog : List Instr) (fuel : Nat) (s0 : ArmState)
    (a0 a1 a2 a3 a4 a5 : BitVec 64) : Bool × BitVec 64 × BitVec 64 :=
  let st := initAapcs6 s0 a0 a1 a2 a3 a4 a5
  stepProgPair prog st fuel 0 st

@[simp] def runAapcsPair7 (prog : List Instr) (fuel : Nat) (s0 : ArmState)
    (a0 a1 a2 a3 a4 a5 a6 : BitVec 64) : Bool × BitVec 64 × BitVec 64 :=
  let st := initAapcs7 s0 a0 a1 a2 a3 a4 a5 a6
  stepProgPair prog st fuel 0 st

@[simp] def runAapcsPair8 (prog : List Instr) (fuel : Nat) (s0 : ArmState)
    (a0 a1 a2 a3 a4 a5 a6 a7 : BitVec 64) : Bool × BitVec 64 × BitVec 64 :=
  let st := initAapcs8 s0 a0 a1 a2 a3 a4 a5 a6 a7
  stepProgPair prog st fuel 0 st

end CellProofArm64
