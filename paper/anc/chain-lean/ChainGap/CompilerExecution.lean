import ChainGap.CheckedCompilerImage

/-! Run the compiler's unpacked instructions, repacking its own output
for opcode 9. The checked pages identify both fetch and self-input with
the installed ROM. No particular execution trace is used in the proof. -/
namespace ChainGap.WordVM

open CompilerIR

attribute [local irreducible] ROM.image CompilerIR.image

@[irreducible] def compilerInstructions : Array Instruction :=
  (image.flatten.map decodeIR).toArray

@[irreducible] def compilerWords : Array Nat :=
  (image.flatten.map (packInstruction ∘ decodeIR)).toArray

def compilerFetch (address : Nat) : Instruction :=
  compilerInstructions[address % 65536]?.getD (decodeIR 0)

def compilerLookup (address : Nat) : Nat :=
  compilerWords[address % 65536]?.getD 0

private theorem decode_getD (xs : List Nat) (i : Nat) :
    (xs.map decode).toArray[i]?.getD (decodeIR 0) = decode (xs.toArray[i]?.getD 0) := by
  simp only [List.getElem?_toArray, List.getElem?_map]
  cases xs[i]? <;> rfl

theorem compilerFetch_agrees (address : Nat) :
    compilerFetch address = decode (rom address) := by
  let a := address % 65536
  have h := (checkedPages_decodes pages_agree).1.symm
  calc
    compilerFetch address = (ROM.image.flatten.map decode).toArray[a]?.getD (decodeIR 0) := by
      unfold compilerFetch compilerInstructions
      exact congrArg (fun xs : List Instruction => xs.toArray[a]?.getD (decodeIR 0)) h
    _ = decode (rom address) := by
      unfold rom words
      exact decode_getD ROM.image.flatten a

theorem compilerLookup_agrees (address : Nat) :
    compilerLookup address = rom address := by
  unfold compilerLookup compilerWords rom words
  exact congrArg (fun xs : List Nat => xs.toArray[address % 65536]?.getD 0)
    (checkedPages_decodes pages_agree).2.symm

def compilerStep (W : Nat) (s : State) : Option State :=
  let op := compilerFetch s.pc
  let a := s.reg op.left
  let b := s.reg op.right
  let next := (s.pc + 1) % 65536
  if op.opcode = 0 then none
  else if op.opcode = 10 then some ⟨if a = 0 then op.literal % 65536 else next, s.reg⟩
  else if op.opcode = 11 then some ⟨a % 65536, s.reg⟩
  else
    let v := if op.opcode = 9 then compilerLookup a else wordResult W a b op
    some ⟨next, Function.update s.reg op.dest v⟩

theorem compilerStep_agrees (W : Nat) (s : State) :
    compilerStep W s = step W s := by
  simp only [compilerStep, compilerFetch_agrees, step, compilerLookup_agrees]
  generalize decode (rom s.pc) = op
  by_cases h : op.opcode = 9
  · have hv : wordResult W (s.reg op.left) (s.reg op.right) op = rom (s.reg op.left) := by
      simp [wordResult, h]
    rw [ite_eq_left h, hv]
  · rw [ite_eq_right h]

def compilerRun (W : Nat) : Nat → State → State
  | 0, s => s
  | fuel + 1, s =>
    match compilerStep W s with
    | none => s
    | some next => compilerRun W fuel next

theorem compilerRun_agrees (W fuel : Nat) (s : State) :
    compilerRun W fuel s = run W fuel s := by
  induction fuel generalizing s with
  | zero => rfl
  | succ fuel ih =>
    rw [compilerRun, compilerStep_agrees, run]
    cases step W s with
    | none => rfl
    | some next => exact ih next

private theorem compilerRun_eq : compilerRun = run := by
  funext W fuel s
  exact compilerRun_agrees W fuel s

def compilerQuery : Nat → Nat → Nat → Nat → Nat := queryWith compilerRun

/-- This covers every column with no restrictions on the input label. The
compiler evaluator starts from the lowerer's rows before they are serialized. -/
theorem compilerQuery_agrees (level name param label : Nat) :
    compilerQuery level name param label = query level name param label := by
  unfold compilerQuery query
  rw [compilerRun_eq]

end ChainGap.WordVM
