import LocalField.BankCompression

namespace LocalField
namespace Banks

private theorem binFault (M a b : ℕ) : Terminates binRows M (entry .fault a b) :=
  drain_terminates _ _ _ _ _ (Or.inr rfl)

private theorem binYes (M a b : ℕ) : Terminates binRows M (entry .yes a b) :=
  drain_terminates _ _ _ _ _ (Or.inl rfl)

private theorem affine_overflow {program : List MacroRow} {M pc a : ℕ} {out : Target}
    (line : program[pc]? = some ⟨.mul 22, .row (pc + 1), .fault⟩)
    (inc : program[pc + 1]? = some ⟨.up, out, .fault⟩)
    (hp : 0 < a) (cap : a ≤ M) (overflow : M < affine a) :
    Terminates program M (entry (.row pc) a 0) := by
  have mul := walk_mul (a := a) line (by decide) hp cap
  by_cases fit : a * 22 ≤ M
  · rw [ite_eq_left fit] at mul
    have up := walk_up (a := a * 22) (b := 0) (M := M) inc
    have full : ¬ a * 22 < M := by unfold affine at overflow; omega
    rw [ite_eq_right full] at up
    exact Terminates.prepend (mul.trans up) (drain_terminates _ _ _ _ _ (Or.inr rfl))
  · rw [ite_eq_right fit] at mul
    exact Terminates.prepend mul (drain_terminates _ _ _ _ _ (Or.inr rfl))

private theorem bin_scan_last (M u : ℕ) (hu : 0 < u)
    (fit : affine u ≤ M) (overflow : M < affine (u + 1)) :
    Terminates binRows M (entry (.row 68) u 0) := by
  have room : u < M := by unfold affine at fit; omega
  have first := countTest_realizes binFirstCountLayout (M := M) (by decide) hu fit
  simp only [Nat.div_one, ← scanParity.eq_def] at first
  by_cases even : scanParity M u = 0
  · rw [ite_eq_left even] at first
    have up := walk_up (program := binRows) (M := M) (pc := 78) (a := u) (b := 0)
      (y := .row 79) (n := .fault) rfl
    rw [ite_eq_left room] at up
    exact Terminates.prepend (first.trans up) (affine_overflow binEvenCountLayout.mul
      binEvenCountLayout.inc (Nat.succ_pos _) (by omega) overflow)
  · rw [ite_eq_right even] at first
    have up := walk_up (program := binRows) (M := M) (pc := 89) (a := u) (b := 0)
      (y := .row 90) (n := .fault) rfl
    rw [ite_eq_left room] at up
    exact Terminates.prepend (first.trans up) (affine_overflow binOddCountLayout.mul
      binOddCountLayout.inc (Nat.succ_pos _) (by omega) overflow)

private theorem bin_scan_header (M a b : ℕ) (ha : a ≤ M) :
    Terminates binRows M (entry (.row 68) a b) := by
  by_cases normal : b = 0 ∧ 0 < a
  · obtain ⟨rfl, hp⟩ := normal
    by_cases fit : affine (a + 1) ≤ M
    · have step := scanStep M a hp fit
      by_cases same : scanParity M a = scanParity M (a + 1)
      · rw [ite_eq_left same] at step
        have room : a < M := by unfold affine at fit; omega
        exact Terminates.prepend step (bin_scan_header M (a + 1) 0 (by omega))
      · rw [ite_eq_right same] at step
        exact Terminates.prepend step (binYes M a 0)
    · by_cases fit' : affine a ≤ M
      · exact bin_scan_last M a hp fit' (by omega)
      · exact affine_overflow binFirstCountLayout.mul binFirstCountLayout.inc hp ha (by omega)
  · exact mul_bad_entry binFirstCountLayout.mul (by omega)
termination_by M - a
decreasing_by omega

private theorem bin_scan_down (M a b : ℕ) (r : ArithmeticRole) :
    Terminates binRows M ⟨.row 100 r, a, b⟩ :=
  legal_role_down (program := binRows) (pc := 100) (y := .yes) (n := .fault) rfl
    (fun _ => binYes M (a - 1) b) (fun _ => binFault M a b)

private theorem bin_scan_even (M pc a b : ℕ) (r : ArithmeticRole)
    (ha : a ≤ M) (hb : b ≤ M) (lo : 79 ≤ pc) (hi : pc < 89)
    (valid : EmittedRole binRows ⟨.row pc r, a, b⟩) :
    Terminates binRows M ⟨.row pc r, a, b⟩ :=
  count_slice_terminates binEvenCountLayout
    (fun a b ha _ => bin_scan_header M a b ha)
    (fun a b _ _ => bin_scan_down M a b .scratch)
    (by decide) lo hi ha hb valid

private theorem bin_scan_odd (M pc a b : ℕ) (r : ArithmeticRole)
    (ha : a ≤ M) (hb : b ≤ M) (lo : 90 ≤ pc) (hi : pc < 100)
    (valid : EmittedRole binRows ⟨.row pc r, a, b⟩) :
    Terminates binRows M ⟨.row pc r, a, b⟩ :=
  count_slice_terminates binOddCountLayout
    (fun a b _ _ => bin_scan_down M a b .scratch)
    (fun a b ha _ => bin_scan_header M a b ha)
    (by decide) lo hi ha hb valid

private theorem bin_scan_next_even (M a b : ℕ) (r : ArithmeticRole) (hb : b ≤ M) :
    Terminates binRows M ⟨.row 78 r, a, b⟩ :=
  legal_role_up (program := binRows) (pc := 78) (y := .row 79) (n := .fault) rfl
    (fun room => bin_scan_even M 79 (a + 1) b .scratch (by omega) hb (by decide) (by decide)
      (by simp only [EmittedRole, binEvenCountLayout.mul, Option.elim_some]; trivial))
    (fun _ => binFault M a b)

private theorem bin_scan_next_odd (M a b : ℕ) (r : ArithmeticRole) (hb : b ≤ M) :
    Terminates binRows M ⟨.row 89 r, a, b⟩ :=
  legal_role_up (program := binRows) (pc := 89) (y := .row 90) (n := .fault) rfl
    (fun room => bin_scan_odd M 90 (a + 1) b .scratch (by omega) hb (by decide) (by decide)
      (by simp only [EmittedRole, binOddCountLayout.mul, Option.elim_some]; trivial))
    (fun _ => binFault M a b)

/-- Every emitted bin scan role terminates. An arbitrary partial scan can
jump to the header once. Each subsequent completed return increases the input. -/
theorem bin_scan_terminates (M pc a b : ℕ) (r : ArithmeticRole)
    (ha : a ≤ M) (hb : b ≤ M) (lo : 68 ≤ pc) (hi : pc ≤ 100)
    (valid : EmittedRole binRows ⟨.row pc r, a, b⟩) :
    Terminates binRows M ⟨.row pc r, a, b⟩ := by
  by_cases early : pc < 78
  · exact count_slice_terminates binFirstCountLayout
      (fun a b _ hb => bin_scan_next_even M a b .scratch hb)
      (fun a b _ hb => bin_scan_next_odd M a b .scratch hb)
      (by decide) lo early ha hb valid
  · by_cases ev : pc = 78
    · subst pc
      exact bin_scan_next_even M a b r hb
    · by_cases evInterior : pc < 89
      · exact bin_scan_even M pc a b r ha hb (by omega) evInterior valid
      · by_cases od : pc = 89
        · subst pc
          exact bin_scan_next_odd M a b r hb
        · by_cases odInterior : pc < 100
          · exact bin_scan_odd M pc a b r ha hb (by omega) odInterior valid
          · have he : pc = 100 := by omega
            subst pc
            exact bin_scan_down M a b r


private theorem bin_floor (M a b : ℕ) (r : ArithmeticRole)
    (ha : a ≤ M) (hb : b ≤ M)
    (valid : EmittedRole binRows ⟨.row 67 r, a, b⟩) :
    Terminates binRows M ⟨.row 67 r, a, b⟩ := by
  have line : binRows[67]? = some ⟨.floor 22, .row 68, .fault⟩ := rfl
  refine floor_slot_terminates line (by decide) ha hb ?_ ?_ ?_
  · simpa only [EmittedRole, line, Option.elim_some] using valid
  · exact fun a b ha _ => bin_scan_header M a b ha
  · exact fun a b _ _ => binFault M a b

private theorem bin_floor_start (M a b : ℕ) (r : ArithmeticRole)
    (ha : a ≤ M) (hb : b ≤ M) :
    Terminates binRows M ⟨.row 66 r, a, b⟩ :=
  legal_role_down (program := binRows) (pc := 66) (y := .row 67) (n := .fault) rfl
    (fun _ => bin_floor M (a - 1) b .scratch ((Nat.sub_le _ _).trans ha) hb (by
      have line : binRows[67]? = some ⟨.floor 22, .row 68, .fault⟩ := rfl
      simp only [EmittedRole, line, Option.elim_some]
      trivial))
    (fun _ => binFault M a b)

private def expandPhase (pc : ℕ) : ℕ := if pc = 50 then 0 else 66 - pc

private theorem bin_expand_row (pc : ℕ) (lo : 51 ≤ pc) (hi : pc < 66) :
    binRows[pc]? = some ⟨.mul 11, .row (if pc = 65 then 50 else pc + 1), .fault⟩ := by
  interval_cases pc <;> rfl

private theorem bin_expand_entry (M pc a b : ℕ)
    (ha : a ≤ M) (hb : b ≤ M) (lo : 50 ≤ pc) (hi : pc < 66) :
    Terminates binRows M (entry (.row pc) a b) := by
  by_cases header : pc = 50
  · subst pc
    have line : binRows[50]? = some ⟨.div 2, .row 51, .row 66⟩ := rfl
    by_cases normal : b = 0 ∧ 0 < a
    · obtain ⟨rfl, hp⟩ := normal
      have run := walk_div (a := a) line (M := M) (by decide) hp ha
      by_cases div : 2 ∣ a
      · rw [ite_eq_left div] at run
        have val : (a / 2).factorization 2 + 1 = a.factorization 2 := by
          have hn : a / 2 ≠ 0 := (Nat.div_pos (Nat.le_of_dvd hp div) (by decide)).ne'
          have eq : a / 2 * 2 = a := Nat.div_mul_cancel div
          calc
            (a / 2).factorization 2 + 1 = (a / 2 * 2).factorization 2 := by
              rw [Nat.factorization_mul hn (by decide), Finsupp.add_apply]
              rw [show (2 : ℕ).factorization 2 = 1 by simp [Nat.prime_two.factorization]]
            _ = a.factorization 2 := congrArg (fun n => n.factorization 2) eq
        exact Terminates.prepend run
          (bin_expand_entry M 51 (a / 2) 0 ((Nat.div_le_self _ _).trans ha) hb (by decide) (by decide))
      · rw [ite_eq_right div] at run
        exact Terminates.prepend run (bin_floor_start M a 0 .scratch ha hb)
    · exact div_bad_entry line (by omega)
  · let next := if pc = 65 then 50 else pc + 1
    have line : binRows[pc]? = some ⟨.mul 11, .row next, .fault⟩ :=
      bin_expand_row pc (by omega) hi
    by_cases normal : b = 0 ∧ 0 < a
    · obtain ⟨rfl, hp⟩ := normal
      have run := walk_mul (a := a) line (M := M) (by decide) hp ha
      by_cases fit : a * 11 ≤ M
      · rw [ite_eq_left fit] at run
        have val : (a * 11).factorization 2 = a.factorization 2 := by
          rw [Nat.factorization_mul hp.ne' (by decide), Finsupp.add_apply,
            Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ 2 ∣ (11 : ℕ)), Nat.add_zero]
        have nextLo : 50 ≤ next := by unfold next; split <;> omega
        have nextHi : next < 66 := by unfold next; split <;> omega
        have phase : expandPhase next < expandPhase pc := by
          unfold expandPhase next
          simp only [ite_eq_right header]
          split <;> split <;> omega
        exact Terminates.prepend run
          (bin_expand_entry M next (a * 11) 0 fit hb nextLo nextHi)
      · rw [ite_eq_right fit] at run
        exact Terminates.prepend run (binFault M a 0)
    · exact mul_bad_entry line (by omega)
termination_by 16 * a.factorization 2 + expandPhase pc
decreasing_by
  · simp only [header, expandPhase, ite_true, ite_false, Nat.reduceEqDiff, Nat.reduceSub]
    omega
  · rw [val]
    unfold next at phase
    omega

private theorem bin_expand (M pc a b : ℕ) (r : ArithmeticRole)
    (ha : a ≤ M) (hb : b ≤ M) (lo : 50 ≤ pc) (hi : pc < 66)
    (valid : EmittedRole binRows ⟨.row pc r, a, b⟩) :
    Terminates binRows M ⟨.row pc r, a, b⟩ := by
  by_cases head : pc = 50
  · subst pc
    have line : binRows[50]? = some ⟨.div 2, .row 51, .row 66⟩ := rfl
    exact div_slot_terminates line (by decide) ha hb (valid_div line valid)
      (fun a b ha hb => bin_expand_entry M 51 a b ha hb (by decide) (by decide))
      (fun a b ha hb => bin_floor_start M a b .scratch ha hb)
  · let next := if pc = 65 then 50 else pc + 1
    have line : binRows[pc]? = some ⟨.mul 11, .row next, .fault⟩ :=
      bin_expand_row pc (by omega) hi
    exact mul_slot_terminates line (by decide) ha hb (valid_mul line valid)
      (fun a b ha hb => bin_expand_entry M next a b ha hb
        (by unfold next; split <;> omega) (by unfold next; split <;> omega))
      (fun a b _ _ => binFault M a b)

private theorem bin_compress_row (pc : ℕ) (lo : 33 ≤ pc) (hi : pc < 49) :
    binRows[pc]? = some ⟨.div 11, .row (pc + 1), if pc = 33 then .row 50 else .fault⟩ := by
  interval_cases pc <;> rfl

private theorem bin_compress_blocked (M pc a b : ℕ) (ha : a ≤ M) (hb : b ≤ M) :
    Terminates binRows M (entry (if pc = 33 then .row 50 else .fault) a b) := by
  by_cases first : pc = 33
  · simpa only [ite_eq_left first] using
      bin_expand_entry M 50 a b ha hb (by decide) (by decide)
  · simpa only [ite_eq_right first] using binFault M a b

private theorem bin_compress_entry (M pc a b : ℕ)
    (ha : a ≤ M) (hb : b ≤ M) (lo : 33 ≤ pc) (hi : pc ≤ 49) :
    Terminates binRows M (entry (.row pc) a b) := by
  by_cases last : pc = 49
  · subst pc
    have line : binRows[49]? = some ⟨.mul 2, .row 33, .fault⟩ := rfl
    by_cases normal : b = 0 ∧ 0 < a
    · obtain ⟨rfl, hp⟩ := normal
      have run := walk_mul (a := a) line (M := M) (by decide) hp ha
      by_cases fit : a * 2 ≤ M
      · rw [ite_eq_left fit] at run
        have lt : a * 2 < a * (11 : ℕ)^16 := Nat.mul_lt_mul_of_pos_left (by decide) hp
        exact Terminates.prepend run (bin_compress_entry M 33 (a * 2) 0 fit hb (by decide) (by decide))
      · rw [ite_eq_right fit] at run
        exact Terminates.prepend run (binFault M a 0)
    · exact mul_bad_entry line (by omega)
  · have line := bin_compress_row pc lo (by omega)
    by_cases normal : b = 0 ∧ 0 < a
    · obtain ⟨rfl, hp⟩ := normal
      have run := walk_div (a := a) line (M := M) (by decide) hp ha
      by_cases divides : 11 ∣ a
      · rw [ite_eq_left divides] at run
        have weight : a / 11 * 11 ^ (pc + 1 - 33) = a * 11 ^ (pc - 33) := by
          calc
            a / 11 * 11 ^ (pc + 1 - 33) = (a / 11 * 11) * 11 ^ (pc - 33) := by
              rw [show pc + 1 - 33 = (pc - 33) + 1 by omega, pow_succ]
              ac_rfl
            _ = a * 11 ^ (pc - 33) := by rw [Nat.div_mul_cancel divides]
        exact Terminates.prepend run (bin_compress_entry M (pc + 1) (a / 11) 0
          ((Nat.div_le_self _ _).trans ha) hb (by omega) (by omega))
      · rw [ite_eq_right divides] at run
        exact Terminates.prepend run (bin_compress_blocked M pc a 0 ha hb)
    · exact div_bad_entry line (by omega)
termination_by 17 * (a * 11 ^ (pc - 33)) + (49 - pc)
decreasing_by
  · simp only [last, Nat.reduceSub, pow_zero, Nat.mul_one]
    omega
  · rw [weight]
    omega

private theorem bin_compress (M pc a b : ℕ) (r : ArithmeticRole)
    (ha : a ≤ M) (hb : b ≤ M) (lo : 33 ≤ pc) (hi : pc ≤ 49)
    (valid : EmittedRole binRows ⟨.row pc r, a, b⟩) :
    Terminates binRows M ⟨.row pc r, a, b⟩ := by
  by_cases last : pc = 49
  · subst pc
    have line : binRows[49]? = some ⟨.mul 2, .row 33, .fault⟩ := rfl
    exact mul_slot_terminates line (by decide) ha hb (valid_mul line valid)
      (fun a b ha hb => bin_compress_entry M 33 a b ha hb (by decide) (by decide))
      (fun a b _ _ => binFault M a b)
  · have line := bin_compress_row pc lo (by omega)
    exact div_slot_terminates line (by decide) ha hb (valid_div line valid)
      (fun a b ha hb => bin_compress_entry M (pc + 1) a b ha hb (by omega) (by omega))
      (fun a b ha hb => bin_compress_blocked M pc a b ha hb)

private theorem bin_rollback_row (pc : ℕ) (lo : 18 ≤ pc) (hi : pc < 33) :
    binRows[pc]? = some ⟨.div 11, .row (pc + 1), .fault⟩ := by
  interval_cases pc <;> rfl

private theorem bin_rollback_entry (M pc a b : ℕ)
    (ha : a ≤ M) (hb : b ≤ M) (lo : 18 ≤ pc) (hi : pc ≤ 33) :
    Terminates binRows M (entry (.row pc) a b) := by
  by_cases endGroup : pc = 33
  · subst pc
    exact bin_compress_entry M 33 a b ha hb (by decide) (by decide)
  · have line := bin_rollback_row pc lo (by omega)
    exact div_slot_terminates line (by decide) ha hb trivial
      (fun a b ha hb => bin_rollback_entry M (pc + 1) a b ha hb (by omega) (by omega))
      (fun a b _ _ => binFault M a b)
termination_by 33 - pc
decreasing_by omega

private theorem bin_saturation_row (phase : ℕ) (inside : phase < 16) :
    binRows[2 + phase]? = some ⟨.mul 11, .row (2 + (phase + 1) % 16), .row (33 - phase)⟩ := by
  interval_cases phase <;> rfl

private theorem bin_saturation_entry (M phase a b : ℕ) (inside : phase < 16)
    (ha : a ≤ M) (hb : b ≤ M) :
    Terminates binRows M (entry (.row (2 + phase)) a b) := by
  by_cases normal : b = 0 ∧ 0 < a
  · obtain ⟨rfl, hp⟩ := normal
    have sat := saturationExponent_spec 11 M a (by decide) hp ha
    have run := walk_saturate_from bin_saturation_row (by decide) inside hp sat
    have range : (phase + saturationExponent 11 M a) % 16 < 16 := Nat.mod_lt _ (by decide)
    exact Terminates.prepend run (bin_rollback_entry M _ _ 0 sat.1 hb (by omega) (Nat.sub_le _ _))
  · exact mul_bad_entry (bin_saturation_row phase inside) (by omega)

private theorem bin_setup_inc (M a b : ℕ) (r : ArithmeticRole) (hb : b ≤ M) :
    Terminates binRows M ⟨.row 1 r, a, b⟩ :=
  legal_role_up (program := binRows) (pc := 1) (y := .row 2) (n := .fault) rfl
    (fun room => bin_saturation_entry M 0 (a + 1) b (by decide) (by omega) hb)
    (fun _ => binFault M a b)

/-- The bin graph terminates from every emitted role on the finite square.
The ranks cover partial groups, the two prime exchanges, and both scan branches. -/
theorem bin_walks_terminate (M : ℕ) (s : UnitState)
    (ha : s.a ≤ M) (hb : s.b ≤ M) (valid : EmittedRole binRows s) :
    Terminates binRows M s := by
  obtain ⟨r, a, b⟩ := s
  cases r with
  | drainY => exact binYes M a b
  | drainN => exact binFault M a b
  | row pc r =>
    by_cases initial : pc = 0
    · subst pc
      have line : binRows[0]? = some ⟨.mul 22, .row 1, .fault⟩ := rfl
      exact mul_slot_terminates line (by decide) ha hb (valid_mul line valid)
        (fun a b _ hb => bin_setup_inc M a b .scratch hb) (fun a b _ _ => binFault M a b)
    · by_cases inc : pc = 1
      · subst pc
        exact bin_setup_inc M a b r hb
      · by_cases sat : pc < 18
        · have eq : pc = 2 + (pc - 2) := by omega
          have hr : pc - 2 < 16 := by omega
          have line := bin_saturation_row (pc - 2) hr
          rw [← eq] at line
          exact mul_slot_terminates line (by decide) ha hb (valid_mul line valid)
            (fun a b ha hb => bin_saturation_entry M _ a b (Nat.mod_lt _ (by decide)) ha hb)
            (fun a b ha hb => bin_rollback_entry M _ a b ha hb (by omega) (by omega))
        · by_cases roll : pc < 33
          · have line := bin_rollback_row pc (by omega) roll
            exact div_slot_terminates line (by decide) ha hb (valid_div line valid)
              (fun a b ha hb => bin_rollback_entry M (pc + 1) a b ha hb (by omega) (by omega))
              (fun a b _ _ => binFault M a b)
          · by_cases comp : pc ≤ 49
            · exact bin_compress M pc a b r ha hb (by omega) comp valid
            · by_cases expand : pc < 66
              · exact bin_expand M pc a b r ha hb (by omega) expand valid
              · by_cases down : pc = 66
                · subst pc
                  exact bin_floor_start M a b r ha hb
                · by_cases floor : pc = 67
                  · subst pc
                    exact bin_floor M a b r ha hb valid
                  · by_cases scan : pc ≤ 100
                    · exact bin_scan_terminates M pc a b r ha hb (by omega) scan valid
                    · have absent : binRows[pc]? = none := List.getElem?_eq_none (by change 101 ≤ pc; omega)
                      exact ⟨_, .refl, by simp [unitStep, absent]⟩



/-- All thirteen emitted routing graphs other than the separately lowered
station jobs terminate on their finite squares. -/
theorem routing_walks_terminate (graph : Graph) (M : ℕ) (s : UnitState)
    (nonstation : ∀ j, graph ≠ .station j) (ha : s.a ≤ M) (hb : s.b ≤ M)
    (valid : EmittedRole (emittedRouting graph) s) :
    Terminates (emittedRouting graph) M s := by
  cases graph with
  | count => exact count_walks_terminate M s ha hb valid
  | bin => exact bin_walks_terminate M s ha hb valid
  | direct => exact transfer_walks_terminate M s |>.1
  | takeY => exact transfer_walks_terminate M s |>.2
  | move j => exact move_walks_terminate M j s ha hb valid
  | plus j => exact projection_walks_terminate M j s |>.1
  | minus j => exact projection_walks_terminate M j s |>.2
  | station j => exact False.elim (nonstation j rfl)


end Banks
end LocalField

