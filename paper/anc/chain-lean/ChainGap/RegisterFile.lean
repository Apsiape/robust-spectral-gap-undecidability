import ChainGap.WordVM

namespace ChainGap.WordVM

/-- The register-file view uses register zero for the program counter, as in §12.4.4. -/
def asRegisterFile (s : State) : ℕ → ℕ :=
  Function.update s.reg 0 s.pc

def fileStep (W : ℕ) (file : ℕ → ℕ) : Option (ℕ → ℕ) :=
  let pc := file 0
  let op := decode (rom pc)
  let a := file op.left
  let b := file op.right
  let next := (pc + 1) % 65536
  if op.opcode = 0 then none
  else if op.opcode = 10 then some (Function.update file 0 (if a = 0 then op.literal % 65536 else next))
  else if op.opcode = 11 then some (Function.update file 0 (a % 65536))
  else some (Function.update (Function.update file op.dest (wordResult W a b op)) 0 next)

private theorem fileWordResult (s : State) (W : ℕ) (op : Instruction)
    (hle : op.opcode ≤ 11)
    (hal : 2 ≤ op.opcode → 0 < op.left)
    (har : 2 ≤ op.opcode ∧ op.opcode ≤ 5 → 0 < op.right) :
    wordResult W (asRegisterFile s op.left) (asRegisterFile s op.right) op =
      wordResult W (s.reg op.left) (s.reg op.right) op := by
  by_cases ha : 2 ≤ op.opcode
  · have ha' := Function.update_of_ne (Nat.ne_of_gt (hal ha)) s.pc s.reg
    rw [asRegisterFile, ha']
    by_cases hb : op.opcode ≤ 5
    · rw [Function.update_of_ne (Nat.ne_of_gt (har ⟨ha, hb⟩))]
    · interval_cases ho : op.opcode <;> simp [wordResult, ho] at *
  · have ho : op.opcode = 0 ∨ op.opcode = 1 := by omega
    rcases ho with ho | ho <;> simp [wordResult, ho]

theorem fileStep_agrees (W : ℕ) (s : State) :
    fileStep W (asRegisterFile s) = (step W s).map asRegisterFile := by
  obtain ⟨_, hle, _, _, _, hdest, _, hleft, hright⟩ := literalROM_wellFormed s.pc
  change (decode (rom s.pc)).opcode ≤ 11 at hle
  change (1 ≤ (decode (rom s.pc)).opcode ∧ (decode (rom s.pc)).opcode ≤ 9 →
    2 ≤ (decode (rom s.pc)).dest) at hdest
  change (2 ≤ (decode (rom s.pc)).opcode → 0 < (decode (rom s.pc)).left) at hleft
  change (2 ≤ (decode (rom s.pc)).opcode ∧ (decode (rom s.pc)).opcode ≤ 5 →
    0 < (decode (rom s.pc)).right) at hright
  have hpc : asRegisterFile s 0 = s.pc := Function.update_self _ _ _
  unfold fileStep step
  simp only [hpc]
  generalize hop : decode (rom s.pc) = op at *
  by_cases h₀ : op.opcode = 0
  · simp only [h₀, ite_true, Option.map_none]
  rw [ite_eq_right h₀, ite_eq_right h₀]
  by_cases h₁₀ : op.opcode = 10
  · have a : asRegisterFile s op.left = s.reg op.left :=
      Function.update_of_ne (Nat.ne_of_gt (hleft (by omega))) _ _
    simp only [h₁₀, ite_true, a, Option.map_some]
    simp only [asRegisterFile, Function.update_idem]
  rw [ite_eq_right h₁₀, ite_eq_right h₁₀]
  by_cases h₁₁ : op.opcode = 11
  · have a : asRegisterFile s op.left = s.reg op.left :=
      Function.update_of_ne (Nat.ne_of_gt (hleft (by omega))) _ _
    simp only [h₁₁, ite_true, a, Option.map_some]
    simp only [asRegisterFile, Function.update_idem]
  rw [ite_eq_right h₁₁, ite_eq_right h₁₁]
  have hd : op.dest ≠ 0 := by have := hdest (by omega); omega
  rw [fileWordResult s W op hle hleft hright]
  simp only [Option.map_some, asRegisterFile]
  rw [Function.update_comm hd.symm, Function.update_idem]

def runFile (W : ℕ) : ℕ → (ℕ → ℕ) → (ℕ → ℕ)
  | 0, file => file
  | fuel + 1, file => match fileStep W file with
    | none => file
    | some file' => runFile W fuel file'

theorem runFile_agrees (W fuel : ℕ) (s : State) :
    runFile W fuel (asRegisterFile s) = asRegisterFile (run W fuel s) := by
  induction fuel generalizing s with
  | zero => rfl
  | succ fuel ih =>
    rw [runFile, fileStep_agrees, run]
    cases h : step W s with
    | none => rfl
    | some t => exact ih t

end ChainGap.WordVM
