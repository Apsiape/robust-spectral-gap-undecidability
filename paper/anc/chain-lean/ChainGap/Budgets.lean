import ChainGap.SizeBounds
import Mathlib.Analysis.Complex.ExponentialBounds

namespace ChainGap

private theorem nextV (n : ℕ) : n + 1 + 2 ^ 20 = (n + 2 ^ 20) + 1 := by ac_rfl

/-- The register file and fresh visit histories fit the reserved logical volume. -/
theorem historyBudget (n : ℕ) :
    let x := n + 2 ^ 20 + 1
    let W := 256 * fieldWidth (n+1)
    W + 512 + 2^16 * W + 4 * W + 2^46 * W * x^128 < volumeBudget n := by
  dsimp only
  let x := n + 2 ^ 20 + 1
  let W := 256 * fieldWidth (n+1)
  have hw : W ≤ x^2 := by simpa only [W, x, nextV] using wordFits (n+1)
  have hx : 1 ≤ x := by dsimp [x]; omega
  have hlarge : W ≤ x^130 := hw.trans (Nat.pow_le_pow_right hx (by decide))
  have hm : W * x^128 ≤ x^130 := (Nat.mul_le_mul_right _ hw).trans_eq (by rw [← pow_add])
  have hb : 512 ≤ 512 * x^130 := by
    simpa only [mul_one] using Nat.mul_le_mul_left 512 (one_le_pow₀ hx : 1 ≤ x^130)
  have ha : 2^16 * W ≤ 2^16 * x^130 := Nat.mul_le_mul_left _ hlarge
  have h4 : 4 * W ≤ 4 * x^130 := Nat.mul_le_mul_left _ hlarge
  have hy := Nat.mul_le_mul_left (2^46) hm
  rw [← Nat.mul_assoc] at hy
  change W + 512 + 2^16 * W + 4 * W + 2^46 * W * x^128 < 2^100 * x^144
  calc
    _ ≤ x^130 + 512*x^130 + 2^16*x^130 + 4*x^130 + 2^46*x^130 := by
      exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hlarge hb) ha) h4) hy
    _ = (1 + 512 + 2^16 + 4 + 2^46)*x^130 := by ring
    _ < 2^100*x^130 := Nat.mul_lt_mul_of_pos_right (by norm_num) (by positivity)
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hx (by decide))

/-- The expression and word instruction visit estimates are dominated by
the parent's prescribed sweep cap. -/
theorem instructionBudget (n : ℕ) :
    let v := n + 2^20
    let W := 256 * fieldWidth n
    (2^16 * (4*v)^2)^12 * (2^12 * (1+W)^2) < sweepBudget n := by
  dsimp only
  let v := n + 2 ^ 20
  let W := 256 * fieldWidth n
  have hv : 2 ^ 20 ≤ v := by dsimp [v]; omega
  have h1 : 1 ≤ v := by omega
  have h2 : 1 ≤ v^2 := one_le_pow₀ h1
  have hw : W ≤ v^2 := wordFits n
  have hplus : 1+W ≤ 2*v^2 := by omega
  change (2^16 * (4*v)^2)^12 * (2^12 * (1+W)^2) < v^128
  calc
    _ ≤ (2^16 * (4*v)^2)^12 * (2^12 * (2*v^2)^2) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hplus _))
    _ = 2^254 * v^28 := by
      have h₁ : 2^16 * (4*v)^2 = 2^20 * v^2 := by
        rw [mul_pow, ← mul_assoc]
        norm_num
      have h₂ : 2^12 * (2*v^2)^2 = 2^14 * v^4 := by
        rw [mul_pow, ← mul_assoc, ← pow_mul]
        norm_num
      rw [h₁, h₂, mul_pow, ← pow_mul, ← pow_mul, mul_mul_mul_comm, ←pow_add, ←pow_add]
    _ ≤ v^13 * v^28 := Nat.mul_le_mul_right _
      ((show 2^254 ≤ (2^20)^13 by rw [←pow_mul]; exact Nat.pow_le_pow_right (by decide) (by decide)).trans (Nat.pow_le_pow_left hv _))
    _ = v^41 := by rw [← pow_add]
    _ < v^128 := Nat.pow_lt_pow_right (by omega) (by decide)

theorem volumeBudgetBound (n : ℕ) : volumeBudget n ≤ (n + 2^20)^150 := by
  let v : ℕ := n + 2^20
  have hv : 2^20 ≤ v := by dsimp [v]; omega
  have hvr : (0 : ℝ) < v := by exact_mod_cast (show 0 < v by omega)
  have hsmall : (144 : ℝ) / v ≤ 1/2 := by
    apply (div_le_iff₀ hvr).mpr
    have h : (288 : ℝ) ≤ v := by exact_mod_cast (show 288 ≤ v by omega)
    linarith
  have hexp : Real.exp (1/2) ≤ 2 := by
    have hsq : Real.exp (1/2) * Real.exp (1/2) ≤ 4 := by
      rw [← Real.exp_add, show (1/2:ℝ)+(1/2)=1 by norm_num]
      exact Real.exp_one_lt_d9.le.trans (by norm_num)
    by_contra! h
    have K := mul_lt_mul'' h h (show (0:ℝ) ≤ 2 by norm_num) (by positivity)
    linarith only [K, hsq]
  have hlin : 1 + 1 / (v : ℝ) ≤ Real.exp (1 / (v : ℝ)) := by
    simpa only [add_comm] using Real.add_one_le_exp (1 / (v : ℝ))
  have hpos : (0 : ℝ) ≤ 1 + 1 / (v : ℝ) :=
    add_nonneg zero_le_one (one_div_nonneg.mpr hvr.le)
  have hratio : (1 + 1 / (v : ℝ)) ^ 144 ≤ 2 := by
    calc
      _ ≤ Real.exp (1 / (v : ℝ)) ^ 144 :=
        pow_le_pow_left₀ hpos hlin 144
      _ = Real.exp (144 / (v : ℝ)) := by rw [← Real.exp_nat_mul]; norm_num; ring_nf
      _ ≤ _ := (Real.exp_le_exp.mpr hsmall).trans hexp
  have hr : ((v : ℝ) + 1)^144 ≤ 2 * (v : ℝ)^144 := by
    rw [show (v : ℝ) + 1 = (1 + 1 / (v : ℝ)) * (v : ℝ) by field_simp]
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right hratio (by positivity)
  have hn : (v+1)^144 ≤ 2*v^144 := by exact_mod_cast hr
  change 2^100*(v+1)^144 ≤ v^150
  calc
    _ ≤ 2^100*(2*v^144) := Nat.mul_le_mul_left _ hn
    _ = 2^101*v^144 := by rw [← mul_assoc, ← pow_succ]
    _ ≤ v^6*v^144 := Nat.mul_le_mul_right _
      ((show 2^101 ≤ (2^20)^6 by rw [←pow_mul]; exact Nat.pow_le_pow_right (by decide) (by decide)).trans (Nat.pow_le_pow_left hv _))
    _ = _ := by rw [← pow_add]

end ChainGap
