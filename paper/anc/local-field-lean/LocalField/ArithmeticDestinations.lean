import LocalField.StationArithmetic

namespace LocalField

/-- A local arithmetic destination is another unit row or one of the three
exit tokens, which the enclosing macro graph interprets. -/
def ArithmeticDestination (rows : ArithmeticRole → Option ArithmeticRow) : ArithmeticRole → Prop
  | .yes | .no | .fault => True
  | r => (rows r).isSome

abbrev ArithmeticDestinations (rows : ArithmeticRole → Option ArithmeticRow) : Prop :=
  ∀ r line, rows r = some line →
    ArithmeticDestination rows line.success ∧ ArithmeticDestination rows line.blocked

theorem mul_destinations (d : ℕ) : ArithmeticDestinations (mulRow d) := by
  intro r line row
  cases r <;> simp [mulRow] at row <;> subst line
  all_goals constructor <;> dsimp only <;> (try unfold undoRole) <;> (try split_ifs) <;> simp [ArithmeticDestination, mulRow]

theorem div_destinations (d : ℕ) : ArithmeticDestinations (divRow d) := by
  intro r line row
  cases r <;> simp [divRow] at row <;> subst line
  all_goals constructor <;> dsimp only <;> (try unfold restoreRole) <;> (try split_ifs) <;> simp [ArithmeticDestination, divRow]

theorem floor_destinations (d : ℕ) : ArithmeticDestinations (floorRow d) := by
  intro r line row
  cases r <;> simp [floorRow, divRow] at row <;> subst line
  all_goals constructor <;> dsimp only <;> (try split_ifs) <;> simp [ArithmeticDestination, floorRow, divRow]

theorem arithmetic_step_destination {rows : ArithmeticRole → Option ArithmeticRow}
    (checked : ArithmeticDestinations rows) {M : ℕ} {s t : ArithmeticState}
    (step : arithmeticStep rows M s = some t) : ArithmeticDestination rows t.role := by
  cases h : rows s.role with
  | none => simp [arithmeticStep, h] at step
  | some line =>
    obtain ⟨yes, no⟩ := checked _ _ h
    cases axis : line.action <;> simp [arithmeticStep, h, axis] at step
    all_goals split at step <;> subst t <;> first | exact yes | exact no


theorem arithmetic_has_step {rows : ArithmeticRole → Option ArithmeticRow}
    {M : ℕ} {s : ArithmeticState} (present : (rows s.role).isSome) :
    ∃ t, arithmeticStep rows M s = some t :=
  Option.isSome_iff_exists.mp (by simpa only [arithmeticStep, Option.isSome_map] using present)


end LocalField

