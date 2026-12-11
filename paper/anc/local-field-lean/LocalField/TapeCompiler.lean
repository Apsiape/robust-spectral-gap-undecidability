import LocalField.StationMachine

namespace LocalField

open RobustGap

def tape (instructions : List ℕ) : ℕ := instructions.foldr tapeCons 0

theorem instructionAt_tape (instructions : List ℕ) (pc : ℕ) :
    instructionAt (tape instructions) pc = instructions[pc]?.getD 0 := by
  induction instructions generalizing pc with
  | nil =>
    induction pc with
    | zero => simp [instructionAt, tape, tapeHead]
    | succ pc ih => simpa [instructionAt, tape, tapeTail, tapeHead] using ih
  | cons a l ih =>
    cases pc with
    | zero => simp [tape, instructionAt, tapeHead_cons]
    | succ pc => simpa [tape, instructionAt_cons_succ] using ih pc

def encodeInstruction (pc : ℕ) : CMInstr ℕ → ℕ
  | .accept => 0
  | .incA q => 4*q+1
  | .incB q => 4*q+2
  | .decA q qz => 4*(tapeCons qz q - 1)+3
  | .decB q qz => 4*(tapeCons qz q - 1)+4
  | .reject => 4*pc+1

def encodedInstruction (pc : ℕ) (i : CMInstr ℕ) : CMInstr ℕ :=
  match i with
  | .reject => .incA pc
  | i => i

theorem encode_instruction_roundtrip (pc : ℕ) (i : CMInstr ℕ) (tail : ℕ) :
    twoCounterInstruction (tapeCons (encodeInstruction pc i) tail) 0 = encodedInstruction pc i := by
  have hread : ∀ a, instructionAt (tapeCons a tail) 0 = a := fun _ => tapeHead_cons _ _
  unfold twoCounterInstruction
  rw [hread]
  cases i with
  | accept => rfl
  | reject =>
    have hm : (4*pc)%4 = 0 := by omega
    have hd : (4*pc)/4 = pc := by omega
    simp [encodeInstruction, encodedInstruction, hm, hd]
  | incA q =>
    have hm : (4*q)%4 = 0 := by omega
    have hd : (4*q)/4 = q := by omega
    simp [encodeInstruction, encodedInstruction, hm, hd]
  | incB q =>
    have hm : (4*q+1)%4 = 1 := by omega
    have hd : (4*q+1)/4 = q := by omega
    simp [encodeInstruction, encodedInstruction, hm, hd, show 4*q+2 = (4*q+1)+1 by omega]
  | decA q qz =>
    have hm : (4*(tapeCons qz q - 1)+2)%4 = 2 := by omega
    have hd : (4*(tapeCons qz q - 1)+2)/4+1 = tapeCons qz q := by
      have hp : 0 < tapeCons qz q := by unfold tapeCons; positivity
      omega
    rw [show encodeInstruction pc (.decA q qz) = (4*(tapeCons qz q - 1)+2)+1 by
      simp [encodeInstruction]]
    simp [encodedInstruction, hm, hd, tapeTail_cons, tapeHead_cons]
  | decB q qz =>
    have hm : (4*(tapeCons qz q - 1)+3)%4 = 3 := by omega
    have hd : (4*(tapeCons qz q - 1)+3)/4+1 = tapeCons qz q := by
      have hp : 0 < tapeCons qz q := by unfold tapeCons; positivity
      omega
    rw [show encodeInstruction pc (.decB q qz) = (4*(tapeCons qz q - 1)+3)+1 by
      simp [encodeInstruction]]
    simp [encodedInstruction, hm, hd, tapeTail_cons, tapeHead_cons]

end LocalField

