import CellProofX86.IsaSubset
import CellProofX86.SysVAbi

namespace CellProofX86

/-!
Microsoft x64 (Win64) calling convention for PE32+ binaries (`rcx, rdx, r8, r9` → `rax`).

Unlike System V AMD64, Win64 additionally treats `rdi` and `rsi` as callee-saved registers
(`rbx, rbp, rdi, rsi, r12–r15`).
-/

@[simp] def calleeSavedPreservedWin64 (entry s : MachineState) : Bool :=
  calleeSavedPreserved entry s && s.rdi == entry.rdi && s.rsi == entry.rsi

@[simp] def initWin64_1 (s0 : MachineState) (a0 : BitVec 64) : MachineState :=
  { entryState s0 with rcx := a0 }

@[simp] def initWin64_2 (s0 : MachineState) (a0 a1 : BitVec 64) : MachineState :=
  { entryState s0 with rcx := a0, rdx := a1 }

@[simp] def initWin64_3 (s0 : MachineState) (a0 a1 a2 : BitVec 64) : MachineState :=
  { entryState s0 with rcx := a0, rdx := a1, r8 := a2 }

@[simp] def initWin64_4 (s0 : MachineState) (a0 a1 a2 a3 : BitVec 64) : MachineState :=
  { entryState s0 with rcx := a0, rdx := a1, r8 := a2, r9 := a3 }

@[simp] def runWin64_0 (prog : List Instr) (fuel : Nat) (s0 : MachineState) :
    Bool × BitVec 64 :=
  runFrom prog fuel (entryState s0)

@[simp] def runWin64_1 (prog : List Instr) (fuel : Nat) (s0 : MachineState) (a0 : BitVec 64) :
    Bool × BitVec 64 :=
  runFrom prog fuel (initWin64_1 s0 a0)

@[simp] def runWin64_2 (prog : List Instr) (fuel : Nat) (s0 : MachineState)
    (a0 a1 : BitVec 64) : Bool × BitVec 64 :=
  runFrom prog fuel (initWin64_2 s0 a0 a1)

@[simp] def runWin64_3 (prog : List Instr) (fuel : Nat) (s0 : MachineState)
    (a0 a1 a2 : BitVec 64) : Bool × BitVec 64 :=
  runFrom prog fuel (initWin64_3 s0 a0 a1 a2)

@[simp] def runWin64_4 (prog : List Instr) (fuel : Nat) (s0 : MachineState)
    (a0 a1 a2 a3 : BitVec 64) : Bool × BitVec 64 :=
  runFrom prog fuel (initWin64_4 s0 a0 a1 a2 a3)

@[simp] def runWin64Pair0 (prog : List Instr) (fuel : Nat) (s0 : MachineState) :
    Bool × BitVec 64 × BitVec 64 :=
  runFromPair prog fuel (entryState s0)

@[simp] def runWin64Pair1 (prog : List Instr) (fuel : Nat) (s0 : MachineState)
    (a0 : BitVec 64) : Bool × BitVec 64 × BitVec 64 :=
  runFromPair prog fuel (initWin64_1 s0 a0)

@[simp] def runWin64Pair2 (prog : List Instr) (fuel : Nat) (s0 : MachineState)
    (a0 a1 : BitVec 64) : Bool × BitVec 64 × BitVec 64 :=
  runFromPair prog fuel (initWin64_2 s0 a0 a1)

@[simp] def runWin64Pair3 (prog : List Instr) (fuel : Nat) (s0 : MachineState)
    (a0 a1 a2 : BitVec 64) : Bool × BitVec 64 × BitVec 64 :=
  runFromPair prog fuel (initWin64_3 s0 a0 a1 a2)

@[simp] def runWin64Pair4 (prog : List Instr) (fuel : Nat) (s0 : MachineState)
    (a0 a1 a2 a3 : BitVec 64) : Bool × BitVec 64 × BitVec 64 :=
  runFromPair prog fuel (initWin64_4 s0 a0 a1 a2 a3)

end CellProofX86
