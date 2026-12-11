import LocalField.PurePowerRouting

namespace LocalField
namespace Banks

open StationSelection

def seedPower (i : ℕ) : ℕ := 7 ^ seedExponent i

def rearColumn (M : ℕ) (j : Fin 3) (i : ℕ) : ℕ :=
  (affine (outputBin M i) + j.val) * seedPower i

private def numerator (top i : ℕ) : ℕ := seedPower i * 11 ^ (top - i)

private def leading (M top i : ℕ) : ℕ := M * numerator top i

private def errorBound (top : ℕ) : ℕ := 24 * 11 ^ (2 * top)

private theorem seedPower_le (i : ℕ) : seedPower i ≤ 11 ^ i :=
  Nat.pow_log_le_self _ (by positivity)

private theorem seedPower_coprime (i : ℕ) : (11 : ℕ).Coprime (seedPower i) :=
  (show (11 : ℕ).Coprime 7 by decide).pow_right _

private theorem numerator_residue {top i : ℕ} (hi : i ≤ top) :
    numerator top i ≡ (if i = top then 1 else 0) * seedPower top [MOD 11] := by
  by_cases atTop : i = top
  · subst i
    simp [numerator, Nat.ModEq]
  · have positive : 0 < top - i := by omega
    have divides : 11 ∣ numerator top i := dvd_mul_of_dvd_right (dvd_pow_self _ positive.ne') _
    simpa [atTop] using Nat.modEq_zero_iff_dvd.mpr divides

private theorem numerator_injective {i j top : ℕ} (hi : i ≤ top) (hj : j ≤ top)
    (greatest : i = top ∨ j = top) (eq : numerator top i = numerator top j) : i = j := by
  have left := numerator_residue hi
  have right := numerator_residue hj
  rw [eq] at left
  have same := Nat.ModEq.cancel_right_of_coprime (seedPower_coprime top) (left.symm.trans right)
  have tiny : ((if i = top then 1 else 0) : ℕ) = (if j = top then 1 else 0) :=
    same.eq_of_lt_of_lt (by split <;> decide) (by split <;> decide)
  by_cases h : i = top <;> by_cases h' : j = top <;> simp_all

private theorem numerator_no_mixed {i j k top : ℕ} (hi : i ≤ top) (hj : j ≤ top) (hk : k ≤ top)
    (greatest : i = top ∨ j = top ∨ k = top)
    (eq : numerator top i + numerator top k = 2 * numerator top j) : i = j ∧ j = k := by
  have side1 := (numerator_residue hi).add (numerator_residue hk)
  have side2 := (numerator_residue hj).mul_left 2
  rw [eq, ← Nat.add_mul] at side1
  rw [← Nat.mul_assoc] at side2
  have modul := Nat.ModEq.cancel_right_of_coprime (seedPower_coprime top) (side1.symm.trans side2)
  have tiny := modul.eq_of_lt_of_lt (by split <;> split <;> decide) (by split <;> decide)
  by_cases a : i = top <;> by_cases b : j = top <;> by_cases c : k = top <;> simp_all

private theorem unscaled_error (M : ℕ) (j : Fin 3) {i : ℕ} (h : Eligible M i) :
    let q := (11 : ℕ)^i
    let v := affine (outputBin M i) + j.val
    v * q ≤ M + 24 * q ∧ M ≤ v * q + 24 * q := by
  let q := (11 : ℕ)^i
  let D := M / q
  let B := affine (outputBin M i)
  let v := B + j.val
  have qp : 0 < q := by unfold q; positivity
  have power : q ≤ 11 ^ (16 * i) := Nat.pow_le_pow_right (by decide) (by omega)
  have qm : q ≤ M :=
    power.trans ((Nat.le_mul_of_pos_left _ (by decide : 0 < affine 1)).trans h.2)
  have interval := affine_floor D (Nat.div_pos qm qp)
  change B ≤ D ∧ D < affine (outputBin M i + 1) at interval
  rw [affine_succ] at interval
  have j2 : j.val ≤ 2 := by have := j.isLt; omega
  have pad : v ≤ D + 24 := by dsimp [v]; omega
  have pad' : D + 1 ≤ v + 24 := by dsimp [v]; omega
  have round : D * q ≤ M := Nat.div_mul_le_self _ _
  have next : M < (D + 1) * q := (Nat.div_lt_iff_lt_mul qp).mp (Nat.lt_succ_self _)
  change v * q ≤ M + 24 * q ∧ M ≤ v * q + 24 * q
  constructor
  · refine (Nat.mul_le_mul_right _ pad).trans ?_
    rw [Nat.add_mul]
    omega
  · refine next.le.trans ((Nat.mul_le_mul_right _ pad').trans ?_)
    rw [Nat.add_mul]

private theorem scaled_error (M : ℕ) (j : Fin 3) {i top : ℕ} (hi : i ≤ top)
    (eligible : Eligible M i) :
    rearColumn M j i * 11 ^ top ≤ leading M top i + errorBound top ∧
      leading M top i ≤ rearColumn M j i * 11 ^ top + errorBound top := by
  let q := (11 : ℕ)^i
  let v := affine (outputBin M i) + j.val
  let num := numerator top i
  have round : q * num = seedPower i * 11 ^ top := by
    dsimp only [q, num, numerator]
    calc
      _ = seedPower i * (11 ^ (top - i) * 11 ^ i) := by ac_rfl
      _ = _ := by rw [← pow_add, Nat.sub_add_cancel hi]
  have scaled : v * q * num = rearColumn M j i * 11 ^ top := by
    rw [Nat.mul_assoc, round, ← Nat.mul_assoc]
    rfl
  have pad : 24 * q * num ≤ errorBound top := by
    have d := (seedPower_le i).trans (Nat.pow_le_pow_right (by decide : 0 < (11 : ℕ)) hi)
    rw [Nat.mul_assoc, round]
    unfold errorBound
    rw [show 2 * top = top + top by omega, pow_add]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ d)
  obtain ⟨up, down⟩ := unscaled_error M j eligible
  have up' := Nat.mul_le_mul_right num up
  have down' := Nat.mul_le_mul_right num down
  change v * q * num ≤ (M + 24 * q) * num at up'
  change M * num ≤ (v * q + 24 * q) * num at down'
  rw [scaled, Nat.add_mul] at up'
  rw [Nat.add_mul, scaled] at down'
  exact ⟨by unfold leading; dsimp only [num] at up' pad; omega,
    by unfold leading; dsimp only [num] at down' pad; omega⟩

private theorem error_strict {M top : ℕ} (h : Eligible M top) : 4 * errorBound top < M := by
  have exp : 2 * top + 1 ≤ 16 * top := by have := h.1; omega
  have le := Nat.pow_le_pow_right (by decide : 0 < (11 : ℕ)) exp
  calc
    4 * errorBound top = 96 * 11 ^ (2 * top) := by unfold errorBound; rw [← Nat.mul_assoc]
    _ < 23 * 11 ^ (2 * top + 1) := by
      rw [pow_succ (11 : ℕ) (2 * top), ← Nat.mul_assoc, Nat.mul_right_comm 23 _ 11]
      exact Nat.mul_lt_mul_of_pos_right (by decide : 96 < (23 : ℕ) * 11) (by positivity)
    _ ≤ M := (Nat.mul_le_mul_left 23 le).trans h.2

private theorem equal_from_scaled {M a b e : ℕ} (he : e < M)
    (h1 : M * a ≤ M * b + e) (h2 : M * b ≤ M * a + e) : a = b := by
  by_contra ne
  rcases lt_or_gt_of_ne ne with h | h
  · have hb := Nat.mul_le_mul_left M (Nat.succ_le_of_lt h)
    rw [Nat.mul_succ] at hb
    omega
  · have ha := Nat.mul_le_mul_left M (Nat.succ_le_of_lt h)
    rw [Nat.mul_succ] at ha
    omega

/-- Each rear list is injective on the indices eligible at that capacity. -/
theorem rear_column_injective (M : ℕ) (j : Fin 3) {i k : ℕ}
    (hi : Eligible M i) (hk : Eligible M k)
    (eq : rearColumn M j i = rearColumn M j k) : i = k := by
  let top := max i k
  have ti : i ≤ top := le_max_left _ _
  have tk : k ≤ top := le_max_right _ _
  have greatest : i = top ∨ k = top := by dsimp [top]; omega
  have htop : Eligible M top := greatest.elim (fun h => h ▸ hi) (fun h => h ▸ hk)
  have small := error_strict htop
  obtain ⟨ai, bi⟩ := scaled_error M j ti hi
  obtain ⟨ak, bk⟩ := scaled_error M j tk hk
  rw [eq] at ai bi
  unfold leading at ai bi ak bk
  apply numerator_injective ti tk greatest
  apply equal_from_scaled (M := M) (e := 2 * errorBound top) (by omega)
  · omega
  · omega

/-- The only arithmetic progressions across the ordered rear lists use
three entries from the same eligible index. -/
theorem rear_progression_exact (M i j k : ℕ)
    (hi : Eligible M i) (hj : Eligible M j) (hk : Eligible M k)
    (eq : rearColumn M 0 i + rearColumn M 2 k = 2 * rearColumn M 1 j) :
    i = j ∧ j = k := by
  let top := max i (max j k)
  have ti : i ≤ top := by dsimp [top]; omega
  have tj : j ≤ top := by dsimp [top]; omega
  have tk : k ≤ top := by dsimp [top]; omega
  have greatest : i = top ∨ j = top ∨ k = top := by dsimp [top]; omega
  have htop : Eligible M top :=
    greatest.elim (fun h => h ▸ hi) fun cases' => cases'.elim (fun h => h ▸ hj) (fun h => h ▸ hk)
  obtain ⟨ai, bi⟩ := scaled_error M 0 ti hi
  obtain ⟨aj, bj⟩ := scaled_error M 1 tj hj
  obtain ⟨ak, bk⟩ := scaled_error M 2 tk hk
  have scaled : rearColumn M 0 i * 11 ^ top + rearColumn M 2 k * 11 ^ top =
      2 * (rearColumn M 1 j * 11 ^ top) := by
    rw [← Nat.add_mul, eq, Nat.mul_assoc]
  unfold leading at ai bi aj bj ak bk
  apply numerator_no_mixed ti tj tk greatest
  apply equal_from_scaled (M := M) (e := 4 * errorBound top) (error_strict htop)
  · rw [Nat.mul_add, Nat.mul_left_comm M 2]
    omega
  · rw [Nat.mul_add, Nat.mul_left_comm M 2]
    omega

end Banks
end LocalField

