import PlanarGap.Controller
import PlanarGap.Definitions

/-! The quantitative antidiagonal selector from §4.2. -/

namespace PlanarGap
noncomputable section

theorem selectorGap_pos (a : ℕ) : 0 < selectorGap a := by
  unfold selectorGap selectorRate
  positivity

theorem selectorGap_eq (a : ℕ) : selectorGap a = 1 / (selectorGapDen a : ℝ) := by
  unfold selectorGap selectorRate selectorGapDen
  push_cast
  field_simp

/-- An antidiagonal of length (j) pays the selector gap for every bit different from its
prescribed constant. A mixed string has at least one wall. The entry bit of a constant string is
its common value. -/
theorem selector_excess (a j n w : ℕ) (bonus first : Bool) (hj : 0 < j) (hn : n ≤ j)
    (hwall : 0 < n → n < j → 1 ≤ w) (hzero : n = 0 → first = false)
    (hone : n = j → first = true) :
    selectorGap a * (Nat.dist n (idealOnes a j bonus) : ℝ) ≤
      selectorEnergy a n w bonus first - idealEnergy a j bonus := by
  let α := selectorRate a
  let κ := selectorGap a
  have hα : 0 < α := by unfold α selectorRate; positivity
  have hκ : 0 < κ := selectorGap_pos a
  have hκq : κ * (2 * ((a : ℝ) + 1)) = α := by
    unfold κ selectorGap α
    field_simp
  have hαq : α * ((a : ℝ) + 1 / 2) = 1 / 4 := by
    unfold α selectorRate
    field_simp
  have hκle : κ ≤ α := by nlinarith
  have hshort : α * (a : ℝ) ≤ 1 / 4 := by nlinarith
  have hlong : (α - κ) * ((a : ℝ) + 1) = 1 / 4 := by nlinarith
  change κ * (Nat.dist n (idealOnes a j bonus) : ℝ) ≤ _
  have hnR : (n : ℝ) ≤ j := by exact_mod_cast hn
  have hW : (0 : ℝ) ≤ w := Nat.cast_nonneg _
  cases bonus with
  | false =>
    simp [idealEnergy, idealOnes, selectorEnergy, Nat.dist]
    change κ * (n : ℝ) ≤ (w : ℝ) + α * n
    nlinarith [mul_le_mul_of_nonneg_right hκle (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  | true =>
    by_cases hja : j ≤ a
    · have hjR : (j : ℝ) ≤ a := by exact_mod_cast hja
      have hjα : α * (j : ℝ) ≤ 1 / 4 := by nlinarith
      have hjκ : κ * (j : ℝ) ≤ α / 2 := by nlinarith
      have hdist : (Nat.dist n j : ℝ) = (j : ℝ) - n := by
        rw [Nat.dist, Nat.sub_eq_zero_of_le hn, zero_add, Nat.cast_sub hn]
      simp only [idealEnergy, idealOnes, hja, decide_true, Bool.and_true, selectorEnergy,
        Bool.true_and, ite_true, Nat.cast_zero, zero_add, hdist]
      change κ * ((j : ℝ) - n) ≤ (w : ℝ) + α * n - (if first then 1/4 else 0) - (α * j - 1/4)
      rcases eq_or_lt_of_le hn with rfl | hnj
      · simp [hone rfl, hW]
      · by_cases hz : n = 0
        · simp only [hz, Nat.cast_zero, sub_zero, mul_zero, add_zero, hzero hz, Bool.false_eq_true, ite_false]
          nlinarith
        · have hw : (1 : ℝ) ≤ w := by exact_mod_cast hwall (Nat.pos_of_ne_zero hz) hnj
          have hmul := mul_le_mul_of_nonneg_right hκle (sub_nonneg.mpr hnR)
          cases first <;> simp <;> nlinarith
    · have hjaR : (a : ℝ) + 1 ≤ j := by exact_mod_cast (show a + 1 ≤ j by omega)
      have hjα : (α - κ) * ((a : ℝ) + 1) ≤ (α - κ) * j :=
        mul_le_mul_of_nonneg_left hjaR (sub_nonneg.mpr hκle)
      simp only [idealEnergy, idealOnes, hja, decide_false, Bool.and_false, selectorEnergy,
        Bool.true_and, Bool.false_and, Bool.false_eq_true, ite_false, Nat.cast_zero,
        mul_zero, add_zero, sub_zero, Nat.dist, Nat.sub_zero, Nat.zero_sub]
      change κ * (n : ℝ) ≤ (w : ℝ) + α * n - (if first then 1/4 else 0)
      rcases eq_or_lt_of_le hn with rfl | hnj
      · simp only [hone rfl, ite_true]
        nlinarith
      · by_cases hz : n = 0
        · simp [hz, hzero hz, hW]
        · have hw : (1 : ℝ) ≤ w := by exact_mod_cast hwall (Nat.pos_of_ne_zero hz) hnj
          have hmul := mul_le_mul_of_nonneg_right hκle (Nat.cast_nonneg n : (0 : ℝ) ≤ n)
          cases first <;> simp <;> nlinarith

end
end PlanarGap
