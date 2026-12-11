import LocalField.BankProjectionWalks
import LocalField.BankSettling
import LocalField.RearProjections

namespace LocalField
namespace Banks

open StationSelection

private theorem same_terminal {program : List MacroRow} {M : ℕ} {s a b : UnitState}
    (left : Walk program M s a) (right : Walk program M s b)
    (aStop : unitStep program M a = none) (bStop : unitStep program M b = none) : a = b := by
  rcases StateTransition.reaches_total left right with path | path
  · exact unitWalk_from_stop aStop path
  · exact (unitWalk_from_stop bStop path).symm

private theorem same_yes {program : List MacroRow} {M a b : ℕ} {s : UnitState}
    (left : Walk program M s (entry .yes a 0)) (right : Walk program M s (entry .yes b 0)) : a = b :=
  congrArg UnitState.a (same_terminal left right (stop_yes ..) (stop_yes ..))

private theorem yes_not_fault {program : List MacroRow} {M a b : ℕ} {s : UnitState}
    (left : Walk program M s (entry .yes a 0)) (right : Walk program M s (entry .fault b 0)) : False :=
  Role.noConfusion (congrArg UnitState.role (same_terminal left right (stop_yes ..) (stop_fault ..)))

private theorem count_fault (M u : ℕ) (hu : 0 < u) (inside : u ≤ M) (outside : M < affine u) :
    ∃ a, Walk (emittedRouting .count) M (entry (.row 0) u 0) (entry .fault a 0) := by
  have start := walk_mul countLayout.mul (by decide) hu inside
  by_cases fits : u * 22 ≤ M
  · have full : ¬u * 22 < M := by unfold affine at outside; omega
    have step := walk_up (M := M) (a := u * 22) (b := 0) countLayout.inc
    rw [ite_eq_left fits] at start
    rw [ite_eq_right full] at step
    exact ⟨_, start.trans step⟩
  · rw [ite_eq_right fits] at start
    exact ⟨u, start⟩

/-- The count bank has one source at each eligible column of its rear row.
A read of a column beyond the square has no occupation. -/
def CountBit (M u : ℕ) : Prop :=
  0 < u ∧ u ≤ M ∧ Walk (emittedRouting .count) M (entry (.row 0) u 0) (entry .yes u 0)

theorem count_bit_exact (M u : ℕ) (hu : 0 < u) :
    CountBit M u ↔ groupCount M u % 2 = 1 := by
  by_cases fit : affine u ≤ M
  · have within : u ≤ M := by unfold affine at fit; omega
    have report := count_report M u hu fit
    change Walk (emittedRouting .count) M (entry (.row 0) u 0)
      (entry (if groupCount M u % 2 = 0 then .fault else .yes) u 0) at report
    by_cases zero : groupCount M u % 2 = 0
    · rw [ite_eq_left zero] at report
      exact ⟨fun h => False.elim (yes_not_fault h.2.2 report), fun h => False.elim (by omega)⟩
    · rw [ite_eq_right zero] at report
      exact ⟨fun _ => by omega, fun _ => ⟨hu, within, report⟩⟩
  · have outside := Nat.lt_of_not_ge fit
    have none : groupCount M u = 0 := by
      have hdiv := Nat.div_eq_of_lt outside
      simp only [groupCount, saturationExponent, hdiv, Nat.log_zero_right, Nat.zero_div]
    refine ⟨fun h => ?_, fun h => False.elim (by omega)⟩
    obtain ⟨_, run⟩ := count_fault M u hu h.2.1 outside
    exact False.elim (yes_not_fault h.2.2 run)

def BinMarked (M u : ℕ) : Prop :=
  0 < u ∧ ((CountBit M u ∧ ¬ CountBit M (u + 1)) ∨ (¬ CountBit M u ∧ CountBit M (u + 1)))

theorem bin_sources_exact (M u : ℕ) :
    BinMarked M u ↔ ∃ i, Eligible M i ∧ inputBin M i = u := by
  constructor
  · rintro ⟨hu, sign⟩
    rw [count_bit_exact M u hu, count_bit_exact M (u + 1) (Nat.succ_pos _)] at sign
    apply (bin_mark_exact M u hu).mp
    rcases sign with ⟨a, b⟩ | ⟨a, b⟩ <;> omega
  · rintro ⟨i, hi, rfl⟩
    have hu := inputBin_pos hi
    have diff := (bin_mark_exact M (inputBin M i) hu).mpr ⟨i, hi, rfl⟩
    refine ⟨hu, ?_⟩
    rw [count_bit_exact M _ hu, count_bit_exact M _ (Nat.succ_pos _)]
    simp only [Nat.succ_eq_add_one] at *
    omega

def BinContribution (M u v : ℕ) : Prop :=
  BinMarked M u ∧ Walk (emittedRouting .bin) M (entry (.row 0) u 0) (entry .yes v 0)

theorem bin_contribution_exact (M u v : ℕ) :
    BinContribution M u v ↔ ∃ i, Eligible M i ∧ inputBin M i = u ∧ outputBin M i = v := by
  constructor
  · rintro ⟨mark, run⟩
    obtain ⟨i, hi, rfl⟩ := (bin_sources_exact M u).mp mark
    exact ⟨i, hi, rfl, same_yes (bin_report M i hi) run⟩
  · rintro ⟨i, hi, rfl, rfl⟩
    exact ⟨(bin_sources_exact M (inputBin M i)).mpr ⟨i, hi, rfl⟩, bin_report M i hi⟩

theorem bin_contribution_unique {M u w v : ℕ}
    (a : BinContribution M u v) (b : BinContribution M w v) : u = w := by
  obtain ⟨i, hi, rfl, outI⟩ := (bin_contribution_exact M u v).mp a
  obtain ⟨k, hk, rfl, outK⟩ := (bin_contribution_exact M w v).mp b
  have iEq := outputBin_saturation M i hi
  have kEq := outputBin_saturation M k hk
  rw [outI] at iEq
  rw [outK, iEq] at kEq
  rw [kEq]

def BinBit (M v : ℕ) : Prop := ∃ u, BinContribution M u v

def MoveContribution (M : ℕ) (j : Fin 3) (v x : ℕ) : Prop :=
  BinBit M v ∧ Walk (emittedRouting (.move j)) M (entry (.row 0) v 0) (entry .yes x 0)

theorem move_contribution_exact (M : ℕ) (j : Fin 3) (v x : ℕ) :
    MoveContribution M j v x ↔ ∃ i, Eligible M i ∧ outputBin M i = v ∧ rearColumn M j i = x := by
  constructor
  · rintro ⟨⟨u, bin⟩, run⟩
    obtain ⟨i, hi, _, rfl⟩ := (bin_contribution_exact M u v).mp bin
    exact ⟨i, hi, rfl, same_yes (move_report_exact M i j hi) run⟩
  · rintro ⟨i, hi, rfl, rfl⟩
    exact ⟨⟨inputBin M i, (bin_contribution_exact M _ _).mpr ⟨i, hi, rfl, rfl⟩⟩,
      move_report_exact M i j hi⟩

theorem move_contribution_unique {M u v x : ℕ} {j : Fin 3}
    (a : MoveContribution M j u x) (b : MoveContribution M j v x) : u = v := by
  obtain ⟨i, hi, rfl, xi⟩ := (move_contribution_exact M j u x).mp a
  obtain ⟨k, hk, rfl, xk⟩ := (move_contribution_exact M j v x).mp b
  rw [rear_column_injective M j hi hk (xi.trans xk.symm)]

def RearList (M : ℕ) (j : Fin 3) (x : ℕ) : Prop := ∃ v, MoveContribution M j v x

theorem rear_list_exact (M : ℕ) (j : Fin 3) (x : ℕ) :
    RearList M j x ↔ ∃ i, Eligible M i ∧ rearColumn M j i = x := by
  constructor
  · rintro ⟨v, h⟩
    obtain ⟨i, hi, _, hx⟩ := (move_contribution_exact M j v x).mp h
    exact ⟨i, hi, hx⟩
  · rintro ⟨i, hi, rfl⟩
    exact ⟨outputBin M i, (move_contribution_exact M j _ _).mpr ⟨i, hi, rfl, rfl⟩⟩

def RearAt (M x y : ℕ) : Prop :=
  x + 2 * y ≤ M ∧ RearList M 0 x ∧ RearList M 1 (x + y) ∧ RearList M 2 (x + 2 * y)

theorem rear_points_exact (M x y : ℕ) :
    RearAt M x y ↔ ∃ i, Eligible M i ∧ x = rearColumn M 0 i ∧ y = seedPower i := by
  constructor
  · rintro ⟨_, hx, hxy, hxyy⟩
    obtain ⟨i, hi, eqI⟩ := (rear_list_exact M 0 _).mp hx
    obtain ⟨j, hj, eqJ⟩ := (rear_list_exact M 1 _).mp hxy
    obtain ⟨k, hk, eqK⟩ := (rear_list_exact M 2 _).mp hxyy
    have eq : rearColumn M 0 i + rearColumn M 2 k = 2 * rearColumn M 1 j := by omega
    obtain ⟨rfl, rfl⟩ := rear_progression_exact M i j k hi hj hk eq
    simp only [rearColumn, show (0 : Fin 3).val = 0 by rfl, Nat.add_zero] at eqI
    simp only [rearColumn, show (1 : Fin 3).val = 1 by rfl, Nat.add_mul, Nat.one_mul] at eqJ
    exact ⟨i, hi, by simpa [rearColumn] using eqI.symm, by omega⟩
  · rintro ⟨i, hi, rfl, rfl⟩
    have eq1 : rearColumn M 0 i + seedPower i = rearColumn M 1 i := by
      simp [rearColumn, Nat.add_mul]
    have eq2 : rearColumn M 0 i + 2 * seedPower i = rearColumn M 2 i := by
      simp [rearColumn, Nat.add_mul]
    unfold RearAt
    rw [eq1, eq2]
    exact ⟨move_value_fits M i 2 hi, (rear_list_exact M 0 _).mpr ⟨i, hi, rfl⟩,
      (rear_list_exact M 1 _).mpr ⟨i, hi, rfl⟩, (rear_list_exact M 2 _).mpr ⟨i, hi, rfl⟩⟩

/-- From a rear point, the ordinate graph drains along x, the turn graph
copies back to x, and the identity graph carries that column to the front. -/
def SeedContribution (M x y seed : ℕ) : Prop :=
  RearAt M x y ∧ ∃ ordinate turn,
    Walk (emittedRouting .takeY) M (entry (.row 0) y x) (entry .yes ordinate 0) ∧
    Walk (emittedRouting (.plus 1)) M (entry (.row 0) 0 ordinate) (entry .yes turn 0) ∧
    Walk (emittedRouting .direct) M (entry (.row 0) turn 0) (entry .yes seed 0)

theorem seed_contribution_exact (M x y seed : ℕ) :
    SeedContribution M x y seed ↔ RearAt M x y ∧ seed = y := by
  constructor
  · rintro ⟨rear, d, t, ord, turn, final⟩
    have dy := same_yes ord (takeY_realizes M y x)
    subst d
    have fits : y ≤ M := by have := rear.1; omega
    have ty := same_yes turn (seed_transfer M y fits).2.1
    subst t
    exact ⟨rear, same_yes final (direct_realizes M y)⟩
  · rintro ⟨rear, eq⟩
    subst seed
    have fits : y ≤ M := by have := rear.1; omega
    exact ⟨rear, y, y, takeY_realizes M y x, (seed_transfer M y fits).2⟩

def RoutedSeed (M seed : ℕ) : Prop := ∃ x y, SeedContribution M x y seed

/-- All upstream banks produce exactly the admitted pure powers at the front.
The addresses are given by actual normal walks of the emitted graph rows. -/
theorem routed_seed_exact (M seed : ℕ) :
    RoutedSeed M seed ↔ ∃ i, Eligible M i ∧ seed = seedPower i := by
  constructor
  · rintro ⟨x, y, contribution⟩
    obtain ⟨rear, eq⟩ := (seed_contribution_exact M x y seed).mp contribution
    obtain ⟨i, hi, _, hy⟩ := (rear_points_exact M x y).mp rear
    exact ⟨i, hi, eq.trans hy⟩
  · rintro ⟨i, hi, rfl⟩
    have rear := (rear_points_exact M (rearColumn M 0 i) (seedPower i)).mpr ⟨i, hi, rfl, rfl⟩
    exact ⟨_, _, (seed_contribution_exact M _ _ _).mpr ⟨rear, rfl⟩⟩

theorem seedPower_strictMono : StrictMono seedPower := by
  intro i j lt
  exact Nat.pow_lt_pow_right (by decide) (seedExponent_strictMono lt)

/-- No two eligible rear points cancel in the ordinate bank. The argument
uses the strictly increasing pure powers, and not the moving x coordinates. -/
theorem seed_contribution_unique {M x y x' y' a : ℕ}
    (left : SeedContribution M x y a) (right : SeedContribution M x' y' a) : x = x' ∧ y = y' := by
  obtain ⟨rear, eq⟩ := (seed_contribution_exact M x y a).mp left
  obtain ⟨rear', eq'⟩ := (seed_contribution_exact M x' y' a).mp right
  obtain ⟨i, _, rfl, rfl⟩ := (rear_points_exact M x y).mp rear
  obtain ⟨k, _, rfl, rfl⟩ := (rear_points_exact M x' y').mp rear'
  have same := seedPower_strictMono.injective (eq.symm.trans eq')
  rw [same]
  exact ⟨rfl, rfl⟩

theorem routed_seed_eventually (i : ℕ) (hi : 0 < i) :
    ∃ cap, ∀ M ≥ cap, RoutedSeed M (seedPower i) :=
  ⟨affine 1 * 11 ^ (16 * i), fun M fit => (routed_seed_exact M _).mpr ⟨i, ⟨hi, fit⟩, rfl⟩⟩

theorem routed_seed_admitted : EventualSeedMarks fun M i => RoutedSeed M (seedPower (i + 1)) := by
  intro i
  obtain ⟨cap, seed⟩ := routed_seed_eventually (i + 1) (Nat.succ_pos _)
  refine ⟨max cap (seedPower (i + 1)), fun M h =>
    ⟨seed M ((le_max_left _ _).trans h), (le_max_right _ _).trans h⟩⟩

/-- Settling of the front points with the complete upstream seed route
discharged, including stations with nonhalting optional tapes. -/
theorem routed_front_settles (n : ℕ) :
    ∃ cap, ∀ M ≥ cap, ∀ x ≤ n, ∀ y,
      (FrontAt (PrintedAt (fun M i => RoutedSeed M (seedPower (i + 1))) M) x y ↔
        ∃ i, SelectedAccepts i ∧ x = stationX i ∧ y = stationK i) :=
  front_points_settle _ routed_seed_admitted n

end Banks
end LocalField

