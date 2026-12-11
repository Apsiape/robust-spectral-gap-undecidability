import LocalField.BankSpecification
import LocalField.StationCorrespondence

namespace LocalField
namespace Banks

open StationSelection

noncomputable section

def stationX (i : ℕ) : ℕ := 2 ^ (cursor i).output * stationLength (cursor i).tier
def stationK (i : ℕ) : ℕ := stationLength (cursor i).tier
def column (j : Fin 3) (i : ℕ) : ℕ := (2 ^ (cursor i).output - j.val) * stationK i

theorem column_eq (j : Fin 3) (i : ℕ) : column j i = stationX i - j.val * stationK i := by
  unfold column stationX stationK
  rw [Nat.sub_mul]

private theorem cursorNext (i : ℕ) :
    (cursor i).tier ≤ (cursor (i + 1)).tier ∧
      (cursor (i + 1)).previous = (cursor i).output := by
  rw [cursor_succ]
  by_cases last : (cursor i).remaining = 1
  · rw [Cursor.advance_next last]
    exact ⟨Nat.le_succ _, rfl⟩
  · rw [Cursor.advance_same last]
    exact ⟨le_rfl, rfl⟩

theorem stageExponent_increases (i : ℕ) : (cursor i).output + 100 < (cursor (i + 1)).output := by
  have spec := leastExponent_spec (cursor (i + 1)).tier (cursor (i + 1)).bound
  have h := (le_max_right (1000 * stationLength (cursor (i + 1)).tier)
    ((cursor (i + 1)).previous + 100)).trans_lt spec.1
  rwa [(cursorNext i).2] at h

theorem stationK_positive (i : ℕ) : 0 < stationK i := by
  unfold stationK stationLength
  positivity

theorem stationX_positive (i : ℕ) : 0 < stationX i := by
  exact Nat.mul_pos (by positivity) (stationK_positive i)

theorem stationX_margin (i : ℕ) : 8 * stationK i ≤ stationX i := by
  have spec := leastExponent_spec (cursor i).tier (cursor i).bound
  have lower := (le_max_left (1000 * stationK i) ((cursor i).previous + 100)).trans_lt spec.1
  change 1000 * stationK i < (cursor i).output at lower
  have h3 : 3 ≤ (cursor i).output := by have := stationK_positive i; omega
  have h8 := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) h3
  exact Nat.mul_le_mul_right _ h8

private theorem stationX_step (i : ℕ) : 16 * stationX i ≤ stationX (i + 1) := by
  have hexp : (cursor i).output + 4 ≤ (cursor (i + 1)).output := by
    have := stageExponent_increases i
    omega
  have hk : stationK i ≤ stationK (i + 1) := by
    apply Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ))
    have := (cursorNext i).1
    omega
  have hpow := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) hexp
  have factor (x k : ℕ) : 16 * (2 ^ x * k) = 2 ^ (x + 4) * k := by
    rw [pow_add]
    change 16 * (2 ^ x * k) = (2 ^ x * 16) * k
    ac_rfl
  rw [stationX, factor]
  exact Nat.mul_le_mul hpow hk

private theorem address_strictMono : StrictMono stationX :=
  strictMono_nat_of_lt_succ fun i => (by have := stationX_positive i; omega : stationX i < 16 * stationX i)
    |>.trans_le (stationX_step i)

theorem stationX_separated {i j : ℕ} (h : i < j) : 16 * stationX i ≤ stationX j :=
  (stationX_step i).trans (address_strictMono.monotone (Nat.succ_le_of_lt h))

private theorem column_range (j : Fin 3) (i : ℕ) :
    column j i ≤ stationX i ∧ 4 * column j i ≥ 3 * stationX i := by
  have js : j.val ≤ 2 := by have := j.isLt; omega
  have h := Nat.mul_le_mul_right (stationK i) js
  have margin := stationX_margin i
  rw [column_eq]
  omega

theorem column_strictMono (j : Fin 3) : StrictMono (column j) := by
  intro i k ne
  have h1 := column_range j i
  have h2 := column_range j k
  have hs := stationX_separated ne
  have hp := stationX_positive i
  omega

theorem index_le_column (j : Fin 3) (i : ℕ) : i ≤ column j i := by
  induction i with
  | zero => exact Nat.zero_le _
  | succ i ih =>
    have h := column_strictMono j (show i < i + 1 by omega)
    omega

/-- The three selected front lists admit a progression only from one station
index. This uses the gap between exponents, so it also holds for any subset
of stations emitted at a finite capacity. -/
theorem no_mixed_front_progression (i j k : ℕ)
    (h : column 0 i + column 2 k = 2 * column 1 j) : i = j ∧ j = k := by
  let m := max i (max j k)
  have mi : i ≤ m := by dsimp [m]; omega
  have mj : j ≤ m := by dsimp [m]; omega
  have mk : k ≤ m := by dsimp [m]; omega
  have hm : i = m ∨ j = m ∨ k = m := by dsimp [m]; omega
  have mi' : i ≠ m → 16 * stationX i ≤ stationX m :=
    fun hi => stationX_separated (Nat.lt_of_le_of_ne mi hi)
  have mj' : j ≠ m → 16 * stationX j ≤ stationX m :=
    fun hj => stationX_separated (Nat.lt_of_le_of_ne mj hj)
  have mk' : k ≠ m → 16 * stationX k ≤ stationX m :=
    fun hk => stationX_separated (Nat.lt_of_le_of_ne mk hk)
  have ui := column_range 0 i
  have uj := column_range 1 j
  have uk := column_range 2 k
  have positive := stationX_positive m
  by_cases hi : i = m <;> by_cases hj : j = m <;> by_cases hk : k = m
  all_goals first
    | exact ⟨hi.trans hj.symm, hj.trans hk.symm⟩
    | exfalso
      simp [hi, hj, hk] at hm mi' mj' mk' ui uj uk h <;> omega

def PrintedAt (seedMark : ℕ → ℕ → Prop) (M : ℕ) (j : Fin 3) (x : ℕ) : Prop :=
  ∃ i, seedMark M i ∧ (stationSeed (seedExponent (i + 1))).counter ≤ M ∧
    UnitReaches (jobUnitStep (fullStationJob j) M)
      (jobUnitEntry 0 (stationSeed (seedExponent (i + 1))).counter)
      (jobUnitEntry (fullStationJob j).length x)

def IdealAt (j : Fin 3) (x : ℕ) : Prop := ∃ i, SelectedAccepts i ∧ column j i = x

theorem printedAt_sound {seedMark : ℕ → ℕ → Prop} {M x : ℕ} {j : Fin 3}
    (printed : PrintedAt seedMark M j x) : IdealAt j x := by
  obtain ⟨i, _, fit, run⟩ := printed
  have h := stationJob_selected_sound i M x j fit run
  exact ⟨i, h.1, h.2.symm⟩

theorem uniformNatCap {P : ℕ → ℕ → Prop} (n : ℕ)
    (each : ∀ i, ∃ cap, ∀ M ≥ cap, P i M) :
    ∃ cap, ∀ M ≥ cap, ∀ i ≤ n, P i M := by
  induction n with
  | zero =>
    obtain ⟨cap, hc⟩ := each 0
    exact ⟨cap, fun M h i hi => (Nat.eq_zero_of_le_zero hi).symm ▸ hc M h⟩
  | succ n ih =>
    obtain ⟨c₀, h₀⟩ := ih
    obtain ⟨c₁, h₁⟩ := each (n + 1)
    refine ⟨max c₀ c₁, fun M h i hi => ?_⟩
    by_cases h' : i ≤ n
    · exact h₀ M ((le_max_left _ _).trans h) i h'
    · have e : i = n + 1 := by omega
      rw [e]
      exact h₁ M ((le_max_right _ _).trans h)

def EventualSeedMarks (seedMark : ℕ → ℕ → Prop) : Prop :=
  ∀ i, ∃ cap, ∀ M ≥ cap, seedMark M i ∧ (stationSeed (seedExponent (i + 1))).counter ≤ M

/-- On every bounded range of columns the exact Y lists of the emitted jobs
settle, provided the upstream banks eventually supply each prescribed seed. -/
theorem job_columns_settle (seedMark : ℕ → ℕ → Prop) (seeds : EventualSeedMarks seedMark) (n : ℕ) :
    ∃ cap, ∀ M ≥ cap, ∀ (j : Fin 3) (x : ℕ), x ≤ n →
      (PrintedAt seedMark M j x ↔ IdealAt j x) := by
  let on (i M : ℕ) := SelectedAccepts i →
    seedMark M i ∧ (stationSeed (seedExponent (i + 1))).counter ≤ M ∧
      ∀ j : Fin 3, UnitReaches (jobUnitStep (fullStationJob j) M)
        (jobUnitEntry 0 (stationSeed (seedExponent (i + 1))).counter)
        (jobUnitEntry (fullStationJob j).length (column j i))
  have each (i : ℕ) : ∃ cap, ∀ M ≥ cap, on i M := by
    classical
    by_cases accept : SelectedAccepts i
    · obtain ⟨sCap, seed⟩ := seeds i
      obtain ⟨jCap, jobs⟩ := stationJob_selected_eventually i accept
      refine ⟨max sCap jCap, fun M h _ => ?_⟩
      obtain ⟨mark, fits⟩ := seed M ((le_max_left _ _).trans h)
      exact ⟨mark, fits, jobs M ((le_max_right _ _).trans h)⟩
    · exact ⟨0, fun _ _ yes => False.elim (accept yes)⟩
  obtain ⟨cap, stable⟩ := uniformNatCap (P := on) n each
  refine ⟨cap, fun M h j x hx => ⟨printedAt_sound, ?_⟩⟩
  rintro ⟨i, select, rfl⟩
  have hi := (index_le_column j i).trans hx
  obtain ⟨mark, fits, output⟩ := stable M h i hi select
  exact ⟨i, mark, fits, output j⟩

def FrontAt (read : Fin 3 → ℕ → Prop) (x y : ℕ) : Prop :=
  2 * y ≤ x ∧ read 0 x ∧ read 1 (x - y) ∧ read 2 (x - 2 * y)

theorem idealFront_exact (x y : ℕ) :
    FrontAt IdealAt x y ↔ ∃ i, SelectedAccepts i ∧ x = stationX i ∧ y = stationK i := by
  constructor
  · rintro ⟨inRange, ⟨i, selected, hx⟩, ⟨j, _, hy⟩, ⟨k, _, hz⟩⟩
    have prog : column 0 i + column 2 k = 2 * column 1 j := by omega
    obtain ⟨rfl, rfl⟩ := no_mixed_front_progression i j k prog
    have hK := stationX_margin i
    rw [column_eq] at hx hy
    change stationX i - 0 * stationK i = x at hx
    change stationX i - 1 * stationK i = x - y at hy
    exact ⟨i, selected, by omega, by omega⟩
  · rintro ⟨i, selected, rfl, rfl⟩
    have hK := stationX_margin i
    exact ⟨by omega, ⟨i, selected, by simp [column_eq]⟩,
      ⟨i, selected, by simp [column_eq]⟩, ⟨i, selected, by simp [column_eq]⟩⟩

/-- Minus projection settles on exactly the intended front points on each
bounded region, once the exact station seeds are supplied. -/
theorem front_points_settle (seedMark : ℕ → ℕ → Prop) (seeds : EventualSeedMarks seedMark) (n : ℕ) :
    ∃ cap, ∀ M ≥ cap, ∀ x ≤ n, ∀ y,
      (FrontAt (PrintedAt seedMark M) x y ↔
        ∃ i, SelectedAccepts i ∧ x = stationX i ∧ y = stationK i) := by
  obtain ⟨cap, stable⟩ := job_columns_settle seedMark seeds n
  refine ⟨cap, fun M h x hx y => ?_⟩
  rw [← idealFront_exact x y]
  unfold FrontAt
  rw [stable M h 0 x hx, stable M h 1 _ (by omega), stable M h 2 _ (by omega)]

/-- Any moving fault occupation, with arbitrary values on authorized stops,
vanishes inside a fixed box once the receding faces leave that box. -/
theorem moving_faults_absent (bits : ℕ → Bank → Site → Prop)
    (authorized : ∀ M b p, bits M b p → ∃ col, faultSite b M col = some p)
    {n M : ℕ} (far : n < M) (b : Bank) (p : Site) (inside : InCube n p) :
    ¬ bits M b p := by
  intro h
  obtain ⟨c, atStop⟩ := authorized M b p h
  rcases faultSite_recedes b M c p atStop with h | h
  · exact (not_le_of_gt far) (h ▸ inside.2.1)
  · exact (not_le_of_gt far) (h ▸ inside.2.2)

end

end Banks
end LocalField

