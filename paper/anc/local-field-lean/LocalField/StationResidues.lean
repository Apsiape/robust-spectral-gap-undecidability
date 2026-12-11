import Mathlib.NumberTheory.Multiplicity

namespace LocalField

private theorem valuation_exponent {p : ℕ} [prime : Fact p.Prime] (e k : ℕ) :
    padicValNat p (p ^ e * (1 + p * k)) = e := by
  have hp : 1 < p := prime.out.one_lt
  have hnd : ¬ p ∣ 1 + p * k := by
    intro h
    have hm := Nat.mod_eq_zero_of_dvd h
    rw [Nat.add_mod, Nat.mul_mod_right, Nat.mod_eq_of_lt hp, Nat.add_zero,
      Nat.mod_eq_of_lt hp] at hm
    contradiction
  rw [padicValNat.mul (pow_ne_zero _ prime.out.ne_zero) (by positivity), padicValNat.pow,
    padicValNat.self hp, padicValNat.eq_zero_of_not_dvd hnd, Nat.mul_one, Nat.add_zero]

private theorem factor_of_valuation {p q a ell : ℕ} [Fact p.Prime] (ha : 0 < a)
    (hval : padicValNat p a = ell) (hq : ¬q ∣ a) :
    ∃ u, 0 < u ∧ a = u * p ^ ell ∧ ¬p ∣ u ∧ ¬q ∣ u := by
  obtain ⟨u, hu⟩ := (padicValNat_dvd_iff_le (Nat.ne_of_gt ha)).mpr hval.ge
  have hup : 0 < u := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h, Nat.mul_zero] at hu
    omega
  refine ⟨u, hup, hu.trans (Nat.mul_comm _ _), ?_, ?_⟩
  · rintro ⟨v, hv⟩
    have h : p ^ (ell + 1) ∣ a := ⟨v, by rw [hu, hv, pow_succ, Nat.mul_assoc]⟩
    have := (padicValNat_dvd_iff_le (Nat.ne_of_gt ha)).mp h
    omega
  · intro h
    exact hq (hu ▸ dvd_mul_of_dvd_right h (p ^ ell))

private theorem shift_not_dvd {d n j r : ℕ} (hj : j ≤ n) (hr : n % d = r)
    (hjd : j < d) (h : r ≠ j) : ¬d ∣ n - j := by
  rintro ⟨k, hk⟩
  have he := Nat.sub_add_cancel hj
  rw [hk] at he
  rw [← he, Nat.add_mod, Nat.mul_mod_right, Nat.zero_add, Nat.mod_eq_of_lt hjd,
    Nat.mod_eq_of_lt hjd] at hr
  exact h hr.symm

/-- The two residue conditions in the paper imply the exact valuations and absence
of the spare prime for its two shifted projections. -/
theorem stationProjection_residues (T ell : ℕ) (he : 0 < ell) (hT : 2 ≤ T)
    (h5 : T % (4 * 5 ^ ell) = 4 * 5 ^ (ell - 1))
    (h7 : T % (3 * 7 ^ ell) = 1 + 3 * 7 ^ (ell - 1)) :
    (∃ u, 0 < u ∧ 2 ^ T - 1 = u * 5 ^ ell ∧ ¬5 ∣ u ∧ ¬7 ∣ u) ∧
    (∃ u, 0 < u ∧ 2 ^ T - 2 = u * 7 ^ ell ∧ ¬7 ∣ u ∧ ¬5 ∣ u) := by
  let e := ell - 1
  have he' : ell = e + 1 := (Nat.sub_add_cancel he).symm
  let k5 := T / (4 * 5 ^ ell)
  let k7 := T / (3 * 7 ^ ell)
  let n5 := 5 ^ e * (1 + 5 * k5)
  let n7 := 7 ^ e * (1 + 7 * k7)
  have ht5 : T = 4 * n5 := calc
    T = T % (4 * 5 ^ ell) + (4 * 5 ^ ell) * k5 := (Nat.mod_add_div _ _).symm
    _ = 4 * n5 := by rw [h5, he', pow_succ]; dsimp [n5, e]; ring
  have ht7 : T = 1 + 3 * n7 := calc
    T = T % (3 * 7 ^ ell) + (3 * 7 ^ ell) * k7 := (Nat.mod_add_div _ _).symm
    _ = 1 + 3 * n7 := by rw [h7, he', pow_succ]; dsimp [n7, e]; ring
  have D5 : (2 : ℕ)^T = 16 ^ n5 := by rw [ht5, pow_mul]; rfl
  have D7 : (2 : ℕ)^T = 2 * 8 ^ n7 := by rw [ht7, pow_add, pow_mul]; rfl
  have m5 : (2 : ℕ)^T % 5 = 1 := by rw [D5, Nat.pow_mod]; simp
  have m7 : (2 : ℕ)^T % 7 = 2 := by
    have hm : 8 ^ n7 % 7 = 1 := by rw [Nat.pow_mod]; simp
    rw [D7, Nat.mul_mod, hm]
  have large : 2 < (2 : ℕ)^T :=
    (by decide : 2 < (2 : ℕ)^2).trans_le (Nat.pow_le_pow_right (by decide) hT)
  have n5p : n5 ≠ 0 := by dsimp [n5]; positivity
  have n7p : n7 ≠ 0 := by dsimp [n7]; positivity
  let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  let _ : Fact (Nat.Prime 7) := ⟨by decide⟩
  have base5 : padicValNat 5 (16 - 1) = 1 := by
    change padicValNat 5 (5 * 3) = 1
    rw [padicValNat.mul (by decide) (by decide), padicValNat.self (by decide),
      padicValNat.eq_zero_of_not_dvd (by decide : ¬5 ∣ (3 : ℕ)), Nat.add_zero]
  have v5 : padicValNat 5 (2 ^ T - 1) = ell := by
    have h := padicValNat.pow_sub_pow (p := 5) (x := 16) (y := 1)
      (by decide) (by decide) (by decide) (by decide) n5p
    rw [one_pow, base5, valuation_exponent e k5] at h
    rw [D5, h, he', Nat.add_comm]
  have v7 : padicValNat 7 (2 ^ T - 2) = ell := by
    have h := padicValNat.pow_sub_pow (p := 7) (x := 8) (y := 1)
      (by decide) (by decide) (by decide) (by decide) n7p
    rw [one_pow, show padicValNat 7 (8 - 1) = 1 from padicValNat.self (by decide), valuation_exponent e k7] at h
    have ht : 1 < 8 ^ n7 := by
      simpa using Nat.pow_lt_pow_left (by decide : 1 < 8) n7p
    rw [D7, ← Nat.mul_sub 2 (8 ^ n7) 1,
      padicValNat.mul (by decide) (Nat.sub_ne_zero_of_lt ht),
      padicValNat.eq_zero_of_not_dvd (by decide : ¬7 ∣ (2 : ℕ)), Nat.zero_add, h, he', Nat.add_comm]
  exact ⟨factor_of_valuation (by omega) v5 (shift_not_dvd (by omega) m7 (by decide) (by decide)),
    factor_of_valuation (by omega) v7 (shift_not_dvd (by omega) m5 (by decide) (by decide))⟩

end LocalField
