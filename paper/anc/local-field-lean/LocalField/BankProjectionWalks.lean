import LocalField.BankWalks

namespace LocalField
namespace Banks

private theorem plusBatch (M a b : ℕ) (j : Fin 3) (fit : a + j.val ≤ M) :
    Walk (emittedRouting (.plus j)) M (entry (.row 0) a (b + 1))
      (entry (.row 0) (a + j.val) b) := by
  fin_cases j
  · have step := walk_bdec (program := emittedRouting (.plus 0)) (M := M) (pc := 0)
      (a := a) (b := b + 1) (y := .row 0) (n := .yes) rfl
    rw [ite_eq_right (Nat.succ_ne_zero b), Nat.add_sub_cancel] at step
    exact step
  · change a + 1 ≤ M at fit
    have first := walk_bdec (program := emittedRouting (.plus 1)) (M := M) (pc := 0)
      (a := a) (b := b + 1) (y := .row 1) (n := .yes) rfl
    have second := walk_up (program := emittedRouting (.plus 1)) (M := M) (pc := 1)
      (a := a) (b := b) (y := .row 0) (n := .fault) rfl
    rw [ite_eq_right (Nat.succ_ne_zero b), Nat.add_sub_cancel] at first
    rw [ite_eq_left (show a < M by omega)] at second
    exact first.trans second
  · change a + 2 ≤ M at fit
    have first := walk_bdec (program := emittedRouting (.plus 2)) (M := M) (pc := 0)
      (a := a) (b := b + 1) (y := .row 1) (n := .yes) rfl
    have second := walk_up (program := emittedRouting (.plus 2)) (M := M) (pc := 1)
      (a := a) (b := b) (y := .row 2) (n := .fault) rfl
    have third := walk_up (program := emittedRouting (.plus 2)) (M := M) (pc := 2)
      (a := a + 1) (b := b) (y := .row 0) (n := .fault) rfl
    rw [ite_eq_right (Nat.succ_ne_zero b), Nat.add_sub_cancel] at first
    rw [ite_eq_left (show a < M by omega)] at second
    rw [ite_eq_left (show a + 1 < M by omega)] at third
    exact (first.trans second).trans third

private theorem minusBatch (M a b : ℕ) (j : Fin 3) (fit : j.val ≤ a) :
    Walk (emittedRouting (.minus j)) M (entry (.row 0) a (b + 1))
      (entry (.row 0) (a - j.val) b) := by
  fin_cases j
  · have step := walk_bdec (program := emittedRouting (.minus 0)) (M := M) (pc := 0)
      (a := a) (b := b + 1) (y := .row 0) (n := .yes) rfl
    rw [ite_eq_right (Nat.succ_ne_zero b), Nat.add_sub_cancel] at step
    exact step
  · change 1 ≤ a at fit
    have first := walk_bdec (program := emittedRouting (.minus 1)) (M := M) (pc := 0)
      (a := a) (b := b + 1) (y := .row 1) (n := .yes) rfl
    have second := walk_down (program := emittedRouting (.minus 1)) (M := M) (pc := 1)
      (a := a) (b := b) (y := .row 0) (n := .fault) rfl
    rw [ite_eq_right (Nat.succ_ne_zero b), Nat.add_sub_cancel] at first
    rw [ite_eq_right (show a ≠ 0 by omega)] at second
    exact first.trans second
  · change 2 ≤ a at fit
    have first := walk_bdec (program := emittedRouting (.minus 2)) (M := M) (pc := 0)
      (a := a) (b := b + 1) (y := .row 1) (n := .yes) rfl
    have second := walk_down (program := emittedRouting (.minus 2)) (M := M) (pc := 1)
      (a := a) (b := b) (y := .row 2) (n := .fault) rfl
    have third := walk_down (program := emittedRouting (.minus 2)) (M := M) (pc := 2)
      (a := a - 1) (b := b) (y := .row 0) (n := .fault) rfl
    rw [ite_eq_right (Nat.succ_ne_zero b), Nat.add_sub_cancel] at first
    rw [ite_eq_right (show a ≠ 0 by omega)] at second
    rw [ite_eq_right (show a - 1 ≠ 0 by omega), Nat.sub_sub] at third
    exact (first.trans second).trans third

/-- The three increasing comparison graphs, including the turn graph, send a
point to its in-range projected column. -/
theorem plus_realizes (M a b : ℕ) (j : Fin 3) (fit : a + j.val * b ≤ M) :
    Walk (emittedRouting (.plus j)) M (entry (.row 0) a b) (entry .yes (a + j.val * b) 0) := by
  induction b generalizing a with
  | zero =>
    have stop : (emittedRouting (.plus j))[0]? =
        some ⟨.bdec, .row (if j.val = 0 then 0 else 1), .yes⟩ := by fin_cases j <;> rfl
    simpa using walk_bdec (M := M) (a := a) (b := 0) stop
  | succ b ih =>
    rw [Nat.mul_succ] at fit ⊢
    have step := plusBatch M a b j (by omega)
    have rest := ih (a + j.val) (by omega)
    rw [show a + (j.val * b + j.val) = a + j.val + j.val * b by omega]
    exact step.trans rest

theorem minus_realizes (M a b : ℕ) (j : Fin 3) (fit : j.val * b ≤ a) :
    Walk (emittedRouting (.minus j)) M (entry (.row 0) a b) (entry .yes (a - j.val * b) 0) := by
  induction b generalizing a with
  | zero =>
    have stop : (emittedRouting (.minus j))[0]? =
        some ⟨.bdec, .row (if j.val = 0 then 0 else 1), .yes⟩ := by fin_cases j <;> rfl
    simpa using walk_bdec (M := M) (a := a) (b := 0) stop
  | succ b ih =>
    rw [Nat.mul_succ] at fit ⊢
    have step := minusBatch M a b j (by omega)
    have rest := ih (a - j.val) (by omega)
    rw [show a - (j.val * b + j.val) = a - j.val - j.val * b by omega]
    exact step.trans rest

private theorem plusBatch_fault (M a b : ℕ) (j : Fin 3)
    (inside : a ≤ M) (outside : M < a + j.val) :
    ∃ x y, Walk (emittedRouting (.plus j)) M (entry (.row 0) a (b + 1)) (entry .fault x y) := by
  fin_cases j
  · change M < a at outside
    omega
  · have first := walk_bdec (program := emittedRouting (.plus 1)) (M := M) (pc := 0)
      (a := a) (b := b + 1) (y := .row 1) (n := .yes) rfl
    have second := walk_up (program := emittedRouting (.plus 1)) (M := M) (pc := 1)
      (a := a) (b := b) (y := .row 0) (n := .fault) rfl
    change M < a + 1 at outside
    rw [ite_eq_right (Nat.succ_ne_zero b), Nat.add_sub_cancel] at first
    rw [ite_eq_right (show ¬ a < M by omega)] at second
    exact ⟨_, _, first.trans second⟩
  · have first := walk_bdec (program := emittedRouting (.plus 2)) (M := M) (pc := 0)
      (a := a) (b := b + 1) (y := .row 1) (n := .yes) rfl
    have second := walk_up (program := emittedRouting (.plus 2)) (M := M) (pc := 1)
      (a := a) (b := b) (y := .row 2) (n := .fault) rfl
    rw [ite_eq_right (Nat.succ_ne_zero b), Nat.add_sub_cancel] at first
    change M < a + 2 at outside
    by_cases room : a < M
    · have third := walk_up (program := emittedRouting (.plus 2)) (M := M) (pc := 2)
        (a := a + 1) (b := b) (y := .row 0) (n := .fault) rfl
      rw [ite_eq_left room] at second
      rw [ite_eq_right (show ¬ a + 1 < M by omega)] at third
      exact ⟨_, _, (first.trans second).trans third⟩
    · rw [ite_eq_right room] at second
      exact ⟨_, _, first.trans second⟩

private theorem minusBatch_fault (M a b : ℕ) (j : Fin 3) (outside : a < j.val) :
    ∃ x y, Walk (emittedRouting (.minus j)) M (entry (.row 0) a (b + 1)) (entry .fault x y) := by
  fin_cases j
  · change a < 0 at outside
    omega
  · have first := walk_bdec (program := emittedRouting (.minus 1)) (M := M) (pc := 0)
      (a := a) (b := b + 1) (y := .row 1) (n := .yes) rfl
    have second := walk_down (program := emittedRouting (.minus 1)) (M := M) (pc := 1)
      (a := a) (b := b) (y := .row 0) (n := .fault) rfl
    change a < 1 at outside
    rw [ite_eq_right (Nat.succ_ne_zero b), Nat.add_sub_cancel] at first
    rw [ite_eq_left (show a = 0 by omega)] at second
    exact ⟨_, _, first.trans second⟩
  · have first := walk_bdec (program := emittedRouting (.minus 2)) (M := M) (pc := 0)
      (a := a) (b := b + 1) (y := .row 1) (n := .yes) rfl
    have second := walk_down (program := emittedRouting (.minus 2)) (M := M) (pc := 1)
      (a := a) (b := b) (y := .row 2) (n := .fault) rfl
    rw [ite_eq_right (Nat.succ_ne_zero b), Nat.add_sub_cancel] at first
    change a < 2 at outside
    by_cases zero : a = 0
    · rw [ite_eq_left zero] at second
      exact ⟨_, _, first.trans second⟩
    · have third := walk_down (program := emittedRouting (.minus 2)) (M := M) (pc := 2)
        (a := a - 1) (b := b) (y := .row 0) (n := .fault) rfl
      rw [ite_eq_right zero] at second
      rw [ite_eq_left (show a - 1 = 0 by omega)] at third
      exact ⟨_, _, (first.trans second).trans third⟩

/-- Positive-face overflow goes to the fault stop. No comparison output is
emitted even when only the last step of a batch is blocked. -/
theorem plus_overflow (M a b : ℕ) (j : Fin 3) (inside : a ≤ M)
    (outside : M < a + j.val * b) :
    ∃ c, Walk (emittedRouting (.plus j)) M (entry (.row 0) a b) (entry .fault c 0) := by
  induction b generalizing a with
  | zero => simp at outside; omega
  | succ b ih =>
    rw [Nat.mul_succ] at outside
    by_cases fits : a + j.val ≤ M
    · obtain ⟨c, rest⟩ := ih (a + j.val) fits (by omega)
      exact ⟨c, (plusBatch M a b j fits).trans rest⟩
    · obtain ⟨x, y, h⟩ := plusBatch_fault M a b j inside (by omega)
      exact ⟨x, h.trans (fault_drain_realizes _ _ _ _)⟩

theorem minus_overflow (M a b : ℕ) (j : Fin 3) (outside : a < j.val * b) :
    ∃ c, Walk (emittedRouting (.minus j)) M (entry (.row 0) a b) (entry .fault c 0) := by
  induction b generalizing a with
  | zero => simp at outside
  | succ b ih =>
    rw [Nat.mul_succ] at outside
    by_cases fits : j.val ≤ a
    · obtain ⟨c, rest⟩ := ih (a - j.val) (by omega)
      exact ⟨c, (minusBatch M a b j fits).trans rest⟩
    · obtain ⟨x, y, h⟩ := minusBatch_fault M a b j (by omega)
      exact ⟨x, h.trans (fault_drain_realizes _ _ _ _)⟩


/-- The transfer of a pure-power ordinate to the input axis and then to the
front copy face uses the checked plus-one and identity walks. -/
theorem seed_transfer (M power : ℕ) (cap : power ≤ M) :
    Walk (emittedRouting .takeY) M (entry (.row 0) power 0) (entry .yes power 0) ∧
    Walk (emittedRouting (.plus 1)) M (entry (.row 0) 0 power) (entry .yes power 0) ∧
    Walk (emittedRouting .direct) M (entry (.row 0) power 0) (entry .yes power 0) := by
  have route := plus_realizes M 0 power 1 (by simpa using cap)
  exact ⟨takeY_realizes _ _ _, by simpa using route, direct_realizes _ _⟩

end Banks
end LocalField

