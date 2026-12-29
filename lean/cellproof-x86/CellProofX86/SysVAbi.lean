import CellProofX86.IsaSubset

namespace CellProofX86

/-!
System V AMD64 calling convention (`rdi, rsi, rdx, rcx, r8, r9` → `rax`).

Every `runSysV*` takes an arbitrary entry state `s0`: only the argument registers are fixed, so
a theorem `∀ s0 …, runSysV* prog fuel s0 … = …` holds whatever the caller left in the other
registers and flags. The abstract stack and memory slice start empty.
-/

@[simp] def entryState (s0 : MachineState) : MachineState :=
  { s0 with stack := [], memBase := 0#64, memSlice := [] }

@[simp] def initSysV1 (s0 : MachineState) (a0 : BitVec 64) : MachineState :=
  { entryState s0 with rdi := a0 }

@[simp] def initSysV2 (s0 : MachineState) (a0 a1 : BitVec 64) : MachineState :=
  { entryState s0 with rdi := a0, rsi := a1 }

@[simp] def initSysV3 (s0 : MachineState) (a0 a1 a2 : BitVec 64) : MachineState :=
  { entryState s0 with rdi := a0, rsi := a1, rdx := a2 }

@[simp] def initSysV4 (s0 : MachineState) (a0 a1 a2 a3 : BitVec 64) : MachineState :=
  { entryState s0 with rdi := a0, rsi := a1, rdx := a2, rcx := a3 }

@[simp] def initSysV5 (s0 : MachineState) (a0 a1 a2 a3 a4 : BitVec 64) : MachineState :=
  { entryState s0 with rdi := a0, rsi := a1, rdx := a2, rcx := a3, r8 := a4 }

@[simp] def initSysV6 (s0 : MachineState) (a0 a1 a2 a3 a4 a5 : BitVec 64) : MachineState :=
  { entryState s0 with rdi := a0, rsi := a1, rdx := a2, rcx := a3, r8 := a4, r9 := a5 }

@[simp] def runFrom (prog : List Instr) (fuel : Nat) (st : MachineState) : Bool × BitVec 64 :=
  stepProg prog st fuel 0 st

@[simp] def runFromPair (prog : List Instr) (fuel : Nat) (st : MachineState) :
    Bool × BitVec 64 × BitVec 64 :=
  stepProgPair prog st fuel 0 st

@[simp] def runSysV0 (prog : List Instr) (fuel : Nat) (s0 : MachineState) :
    Bool × BitVec 64 :=
  runFrom prog fuel (entryState s0)

@[simp] def runSysV1 (prog : List Instr) (fuel : Nat) (s0 : MachineState) (a0 : BitVec 64) :
    Bool × BitVec 64 :=
  runFrom prog fuel (initSysV1 s0 a0)

@[simp] def runSysV2 (prog : List Instr) (fuel : Nat) (s0 : MachineState) (a0 a1 : BitVec 64) :
    Bool × BitVec 64 :=
  runFrom prog fuel (initSysV2 s0 a0 a1)

@[simp] def runSysV3 (prog : List Instr) (fuel : Nat) (s0 : MachineState)
    (a0 a1 a2 : BitVec 64) : Bool × BitVec 64 :=
  runFrom prog fuel (initSysV3 s0 a0 a1 a2)

@[simp] def runSysV4 (prog : List Instr) (fuel : Nat) (s0 : MachineState)
    (a0 a1 a2 a3 : BitVec 64) : Bool × BitVec 64 :=
  runFrom prog fuel (initSysV4 s0 a0 a1 a2 a3)

@[simp] def runSysV5 (prog : List Instr) (fuel : Nat) (s0 : MachineState)
    (a0 a1 a2 a3 a4 : BitVec 64) : Bool × BitVec 64 :=
  runFrom prog fuel (initSysV5 s0 a0 a1 a2 a3 a4)

@[simp] def runSysV6 (prog : List Instr) (fuel : Nat) (s0 : MachineState)
    (a0 a1 a2 a3 a4 a5 : BitVec 64) : Bool × BitVec 64 :=
  runFrom prog fuel (initSysV6 s0 a0 a1 a2 a3 a4 a5)

@[simp] def runSysVPair0 (prog : List Instr) (fuel : Nat) (s0 : MachineState) :
    Bool × BitVec 64 × BitVec 64 :=
  runFromPair prog fuel (entryState s0)

@[simp] def runSysVPair1 (prog : List Instr) (fuel : Nat) (s0 : MachineState)
    (a0 : BitVec 64) : Bool × BitVec 64 × BitVec 64 :=
  runFromPair prog fuel (initSysV1 s0 a0)

@[simp] def runSysVPair2 (prog : List Instr) (fuel : Nat) (s0 : MachineState)
    (a0 a1 : BitVec 64) : Bool × BitVec 64 × BitVec 64 :=
  runFromPair prog fuel (initSysV2 s0 a0 a1)

@[simp] def runSysVPair3 (prog : List Instr) (fuel : Nat) (s0 : MachineState)
    (a0 a1 a2 : BitVec 64) : Bool × BitVec 64 × BitVec 64 :=
  runFromPair prog fuel (initSysV3 s0 a0 a1 a2)

@[simp] def runSysVPair4 (prog : List Instr) (fuel : Nat) (s0 : MachineState)
    (a0 a1 a2 a3 : BitVec 64) : Bool × BitVec 64 × BitVec 64 :=
  runFromPair prog fuel (initSysV4 s0 a0 a1 a2 a3)

@[simp] def runSysVPair5 (prog : List Instr) (fuel : Nat) (s0 : MachineState)
    (a0 a1 a2 a3 a4 : BitVec 64) : Bool × BitVec 64 × BitVec 64 :=
  runFromPair prog fuel (initSysV5 s0 a0 a1 a2 a3 a4)

@[simp] def runSysVPair6 (prog : List Instr) (fuel : Nat) (s0 : MachineState)
    (a0 a1 a2 a3 a4 a5 : BitVec 64) : Bool × BitVec 64 × BitVec 64 :=
  runFromPair prog fuel (initSysV6 s0 a0 a1 a2 a3 a4 a5)

end CellProofX86
