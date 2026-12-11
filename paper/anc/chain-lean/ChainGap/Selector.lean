import ChainGap.SeedEncoding

/-! Integer clearing and the quantitative estimate in (30). -/
namespace ChainGap

def clearing (p : ℕ) : ℕ := 4 * (1 + (2 ^ (p - 1)) ^ 2)

theorem clearingRightLine (p h : ℕ) (hh : h ≤ 2) :
    (clearing p : ℚ) * ((1 / (2 : ℚ) ^ (p - 1)) ^ h /
      (1 + (1 / (2 : ℚ) ^ (p - 1)) ^ 2)) =
      (4 * (2 ^ (p - 1)) ^ (2 - h) : ℕ) := by
  let z : ℚ := 2 ^ (p - 1)
  have hz : 0 < z := by dsimp [z]; positivity
  have h₁ : 1 + (1 / z) ^ 2 ≠ 0 := by positivity
  change (clearing p : ℚ) * ((1 / z) ^ h / (1 + (1 / z) ^ 2)) = _
  unfold clearing
  push_cast
  change 4 * (1 + z ^ 2) * ((1 / z) ^ h / (1 + (1 / z) ^ 2)) = 4 * z ^ (2 - h)
  interval_cases h <;> norm_num only [Nat.reduceSub, pow_zero, pow_one] <;>
    field_simp <;> ring

private theorem clearingBound (p : ℕ) (hp : 1 ≤ p) : clearing p ≤ 2 ^ (2*p+1) := by
  have h : 1 ≤ (2 ^ (p - 1)) ^ 2 := Nat.succ_le_iff.mpr (by positivity)
  calc
    clearing p ≤ 4 * (2 * (2 ^ (p - 1)) ^ 2) := by
      unfold clearing
      exact Nat.mul_le_mul_left _ (by omega)
    _ = 2 ^ (2 * p + 1) := by
      rw [← pow_mul, ← Nat.mul_assoc, show 4*2 = (2:ℕ)^3 by decide, ← pow_add]
      congr 1
      omega

private theorem lengthBound (p : ℕ) (hp : 1 ≤ p) : 20 * (4*p + 1) ≤ 2 ^ (8*p) := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le hp
  clear hp
  induction n with
  | zero => decide
  | succ n ih =>
    rw [show 8 * (1 + (n + 1)) = 8*(1+n)+8 by omega, pow_add]
    exact (show 20 * (4 * (1 + (n + 1)) + 1) ≤ 20 * (4 * (1 + n) + 1) * 2 ^ 8 by omega).trans
      (Nat.mul_le_mul_right _ ih)

private theorem linearExponentBound (p : ℕ) (hp : 1 ≤ p) : 10 * p + 1 ≤ 2 ^ (4*p) := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le hp
  clear hp
  induction n with
  | zero => decide
  | succ n ih =>
    rw [show 4 * (1 + (n + 1)) = 4*(1+n)+4 by omega, pow_add]
    exact (show 10*(1+(n+1))+1 ≤ (10*(1+n)+1)*2^4 by omega).trans
      (Nat.mul_le_mul_right _ ih)

theorem determinantExponent (p k l : ℕ) (hp : 1 ≤ p) (hl : l ≤ 4*p) :
    8 * (clearing p) ^ (4 ^ l) * (20*(l+1)) ^ (4 ^ l - 1) <
      2 ^ (2 ^ (20*p + k + 10)) := by
  let d := 4 ^ l
  have hd : d ≤ 2 ^ (8*p) := by
    change 4^l ≤ _
    rw [show (4:ℕ) = 2 ^ 2 by decide, ← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have hB : 20*(l+1) ≤ 2 ^ (8*p) :=
    (Nat.mul_le_mul_left 20 (Nat.add_le_add_right hl 1)).trans (lengthBound p hp)
  have hx : 3 + (2*p+1)*d + (8*p)*(d-1) < 2 ^ (20*p + k + 10) := by
    calc
      _ ≤ 3 + (2*p+1)*d + (8*p)*d :=
        Nat.add_le_add_left (Nat.mul_le_mul_left (8*p) (Nat.sub_le d 1)) _
      _ = 3 + (10*p+1)*d := by
        rw [Nat.add_assoc, ← Nat.add_mul, show 2*p+1+8*p = 10*p+1 by omega]
      _ ≤ 3 + 2 ^ (4*p) * 2 ^ (8*p) :=
        Nat.add_le_add_left (Nat.mul_le_mul (linearExponentBound p hp) hd) 3
      _ < 2 ^ (20*p + k + 10) := by
        rw [← pow_add, show 4*p+8*p = 12*p by omega]
        have h₁ : 3 + 2 ^ (12*p) < 2 ^ (12*p + 2) := by
          rw [pow_add]
          have : 1 < 2 ^ (12*p) := Nat.one_lt_pow (by omega) (by decide)
          omega
        exact h₁.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  calc
    _ ≤ 8 * (2 ^ (2*p+1)) ^ d * (2 ^ (8*p)) ^ (d-1) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (clearingBound p hp) _))
        (Nat.pow_le_pow_left hB _)
    _ = 2 ^ (3 + (2*p+1)*d + (8*p)*(d-1)) := by
      change (2:ℕ)^3 * (2^(2*p+1))^d * (2^(8*p))^(d-1) = _
      rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_add]
    _ < _ := Nat.pow_lt_pow_right (by decide) hx

/-- Numerical form of (30) for the least eigenvalue in the cleared
determinant argument. The positive spectrum and its product are inputs. -/
theorem selectorGap (p k l : ℕ) (hp : 1 ≤ p) (hl : l ≤ 4*p) (s : ℕ → ℝ)
    (positive : ∀ i, 0 ≤ s i) (bounded : ∀ i, s i ≤ (20*(l+1) : ℕ))
    (determinant : 1 ≤ (clearing p : ℝ) ^ (4^l - 1 + 1) *
      ∏ i ∈ Finset.range (4^l - 1 + 1), s i) :
    4 * (1 / (2 : ℝ) ^ (2 ^ (20*p + k + 10) : ℕ)) < s (4^l - 1) / 2 := by
  let d : ℕ := 4^l
  let B : ℝ := (20*(l+1) : ℕ)
  have hQ : (0 : ℝ) < clearing p := by unfold clearing; positivity
  have hB : 0 < B := by dsimp [B]; positivity
  have hd : d - 1 + 1 = d := Nat.sub_add_cancel (Nat.succ_le_iff.mpr (by dsimp [d]; positivity))
  have detBound := determinantBound (d-1) s (clearing p) B hQ hB positive bounded determinant
  rw [hd] at detBound
  have expBound : 8 * (clearing p : ℝ) ^ d * B ^ (d - 1) <
      (2 : ℝ) ^ (2 ^ (20*p + k + 10) : ℕ) := by
    have hc : ((8 * clearing p ^ (4 ^ l) * (20*(l+1)) ^ (4 ^ l - 1) : ℕ) : ℝ) <
        ((2 ^ (2 ^ (20*p + k + 10)) : ℕ) : ℝ) := Nat.cast_lt.mpr (determinantExponent p k l hp hl)
    simpa only [d, B, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using hc
  have hlt : 8 / (2 : ℝ) ^ (2 ^ (20*p + k + 10) : ℕ) <
      1 / ((clearing p : ℝ) ^ d * B ^ (d-1)) := by
    apply (div_lt_div_iff₀ (by positivity) (by positivity)).mpr
    simpa only [one_mul, ← mul_assoc] using expBound
  have h := hlt.trans_le detBound
  change _ < s (d-1) / 2
  convert div_lt_div_of_pos_right h (by norm_num : (0:ℝ) < 2) using 1
  ring

end ChainGap
