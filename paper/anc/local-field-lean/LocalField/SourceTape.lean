import LocalField.TapeCompiler

namespace LocalField

open RobustGap

/-- The source program's division-by-two loop, shared by tape cells and jump targets.
The zero case is the caller's exhaustion test. -/
def peelTapeCell (t : ℕ) : ℕ × ℕ :=
  if hz : t = 0 then (0, 0)
  else if t % 2 = 0 then
    let rest := peelTapeCell (t / 2)
    (rest.1 + 1, rest.2)
  else (0, t / 2)
termination_by t
decreasing_by exact Nat.div_lt_self (Nat.pos_of_ne_zero hz) (by decide)

private theorem peelTapeCell_repack (t : ℕ) (ht : 0 < t) :
    t = tapeCons (peelTapeCell t).1 (peelTapeCell t).2 := by
  have hz : t ≠ 0 := Nat.ne_of_gt ht
  by_cases even : t % 2 = 0
  · have half : 0 < t / 2 := by omega
    have ih := peelTapeCell_repack (t / 2) half
    have e : t = (t / 2) * 2 := by omega
    conv_rhs => rw [peelTapeCell]
    simp only [dite_eq_right hz, ite_eq_left even]
    calc
      t = (t / 2) * 2 := e
      _ = tapeCons (peelTapeCell (t / 2)).1 (peelTapeCell (t / 2)).2 * 2 :=
        congrArg (· * 2) ih
      _ = _ := by simp only [tapeCons, pow_succ]; ac_rfl
  · conv_rhs => rw [peelTapeCell]
    simp only [dite_eq_right hz, ite_eq_right even, tapeCons, pow_zero, Nat.one_mul]
    omega
termination_by t
decreasing_by exact Nat.div_lt_self ht (by decide)

/-- The arithmetic peeling loop agrees with the exact cell decoder on every natural number. -/
theorem peelTapeCell_exact (t : ℕ) :
    peelTapeCell t = (tapeHead t, tapeTail t) := by
  by_cases ht : t = 0
  · subst t
    rw [peelTapeCell]
    simp [tapeHead, tapeTail]
  · have hc := peelTapeCell_repack t (Nat.pos_of_ne_zero ht)
    apply Prod.ext
    · change (peelTapeCell t).1 = tapeHead t
      exact (congrArg tapeHead hc).trans (tapeHead_cons _ _) |>.symm
    · change (peelTapeCell t).2 = tapeTail t
      exact (congrArg tapeTail hc).trans (tapeTail_cons _ _) |>.symm

/-- The source's scan starts at the original code for each fetch, including a jump past
the end of the tape. -/
def sourceFetch : ℕ → ℕ → ℕ
  | t, 0 => if t = 0 then 0 else (peelTapeCell t).1
  | t, pc + 1 => if t = 0 then 0 else sourceFetch (peelTapeCell t).2 pc

private theorem instructionAt_zero (pc : ℕ) : instructionAt 0 pc = 0 := by
  induction pc with
  | zero => simp [instructionAt, tapeHead]
  | succ pc ih => simpa [instructionAt, tapeTail, tapeHead] using ih

theorem sourceFetch_exact (t pc : ℕ) : sourceFetch t pc = instructionAt t pc := by
  induction pc generalizing t with
  | zero => by_cases ht : t = 0 <;> simp [sourceFetch, ht, instructionAt, peelTapeCell_exact, tapeHead]
  | succ pc ih =>
    by_cases ht : t = 0
    · simp [sourceFetch, ht, instructionAt_zero]
    · simp [sourceFetch, ht, peelTapeCell_exact, ih, instructionAt]

/-- The source tests successive truncated decrements of the opcode residue. -/
def sourceOpcode (word : ℕ) : CMInstr ℕ :=
  match word with
  | 0 => .accept
  | i + 1 =>
    let op := i % 4
    let arg := i / 4
    if op = 0 then .incA arg
    else if op - 1 = 0 then .incB arg
    else
      let targets := peelTapeCell (arg + 1)
      if op - 2 = 0 then .decA targets.2 targets.1
      else .decB targets.2 targets.1

def sourceInstruction (t pc : ℕ) : CMInstr ℕ := sourceOpcode (sourceFetch t pc)

/-- The source fetch, decoding and dispatch algorithm has the exact tape semantics. -/
theorem sourceInstruction_exact (t pc : ℕ) :
    sourceInstruction t pc = twoCounterInstruction t pc := by
  unfold sourceInstruction twoCounterInstruction
  rw [sourceFetch_exact]
  cases instructionAt t pc with
  | zero => rfl
  | succ i =>
    have hr : i % 4 < 4 := Nat.mod_lt i (by decide)
    rcases (show i % 4 = 0 ∨ i % 4 = 1 ∨ i % 4 = 2 ∨ i % 4 = 3 by omega)
      with h | h | h | h <;> simp [sourceOpcode, h, peelTapeCell_exact]

/-- The source-level interpreter and the exact emitted tape language accept the same codes. -/
theorem sourceTapeHalts_iff (t : ℕ) :
    CMAccepts (sourceInstruction t) 0 0 0 ↔ physicalBlankHalts t := by
  rw [show sourceInstruction t = twoCounterInstruction t from funext (sourceInstruction_exact t)]
  rfl

end LocalField
