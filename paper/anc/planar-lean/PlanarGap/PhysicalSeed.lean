import PlanarGap.Selector
import PlanarGap.Definitions
import PlanarGap.Countershift

/-! The collar, selector, transport, and two-spin terms of the physical local table.
The balanced base letter rule is exposed as a finite predicate interface. -/

namespace PlanarGap
open RobustGap
open scoped Matrix.Norms.L2Operator
noncomputable section

private theorem hopPair_comm {C₀ : ℕ} {α : Type} [DecidableEq α] (u v : LocalWord C₀ α)
    (canFlip : LocalWord C₀ α → Bool) (flip : LocalWord C₀ α → LocalWord C₀ α) :
    hopPair canFlip flip u v = hopPair canFlip flip v u := by
  unfold hopPair hopPairCount
  rw [Bool.and_comm (canFlip u && decide (v = flip u))]

theorem bareTable_hermitian {C₀ q : ℕ} {α : Type} [DecidableEq α] (rule : LetterRule α)
    (e : ProgramSite C₀ α ≃ Fin q) (p M : ℕ) : (bareTable rule e p M).IsHermitian := by
  apply Matrix.IsHermitian.ext
  intro x y
  rw [Complex.star_def]
  unfold bareTable
  rw [Matrix.of_apply, Complex.conj_ofReal, Matrix.of_apply]
  by_cases h : x = y
  · subst y
    rfl
  · simp only [h, Ne.symm h, ite_false]
    rw [hopPair_comm (e.symm ∘ x) (e.symm ∘ y) canFlipHorizontal flipHorizontal,
      hopPair_comm (e.symm ∘ x) (e.symm ∘ y) canFlipVertical flipVertical]

private theorem diagonalCounts_hops {C₀ : ℕ} {α : Type} [DecidableEq α] (rule : LetterRule α)
    (M : ℕ) (u : LocalWord C₀ α) : (diagonalCounts rule M u).hops = 0 := rfl

theorem bareTable_entryValue {A C₀ q : ℕ} (rule : LetterRule (Fin A))
    (alphabet : ProgramSite C₀ (Fin A) ≃ Fin q) (p M : ℕ) (x y : BoxCfg q 3 2) :
    bareTable rule alphabet p M x y = ((physicalEntryCounts rule alphabet M x y).value C₀ p : ℂ) := by
  simp only [bareTable, Matrix.of_apply, physicalEntryCounts, hopPair, diagonalCost]
  by_cases h : x = y
  · simp only [h, ite_true, SeedCounts.value, diagonalCounts_hops, Nat.cast_zero, mul_zero,
      sub_zero, Nat.cast_add]
  · simp [h, SeedCounts.value, Nat.cast_add]

theorem entryDenominator_pos (a : ℕ) : 0 < entryDenominator a := by
  unfold entryDenominator selectorGapDen
  positivity

theorem seedDenominator_pos (C₀ scale p : ℕ) : 0 < seedDenominator C₀ scale p :=
  Nat.mul_pos (pow_pos (by decide) _) (entryDenominator_pos _)

theorem seedNumerators_le (c : SeedCounts) (a : ℕ) :
    c.positiveNumerator a + c.negativeNumerator a ≤ entryDenominator a * c.mass := by
  have hsel : 20000 * (a + 1) ≤ entryDenominator a := by
    unfold entryDenominator selectorGapDen
    nlinarith
  have hwall : 100 ≤ entryDenominator a := by unfold entryDenominator selectorGapDen; nlinarith
  have hbonus : 2500 * selectorGapDen a ≤ entryDenominator a := by
    unfold entryDenominator
    omega
  have hhop : 1 ≤ entryDenominator a := Nat.succ_le_of_lt (entryDenominator_pos a)
  have hs := Nat.mul_le_mul_right c.selectorSites hsel
  have hw := Nat.mul_le_mul_right c.walls hwall
  have hb := Nat.mul_le_mul_right c.bonusSites hbonus
  have hh := Nat.mul_le_mul_right c.hops hhop
  simp only [one_mul] at hh
  calc
    c.positiveNumerator a + c.negativeNumerator a ≤
        entryDenominator a * c.fixedCost + entryDenominator a * c.fixedGain +
        entryDenominator a * c.selectorSites + entryDenominator a * c.bonusSites +
        entryDenominator a * c.walls + entryDenominator a * c.hops := by
      unfold SeedCounts.positiveNumerator SeedCounts.negativeNumerator
      omega
    _ = entryDenominator a * c.mass := by unfold SeedCounts.mass; ring

private theorem selectorRate_eq (a : ℕ) : selectorRate a = 1 / (2 * (2 * (a : ℝ) + 1)) := by
  unfold selectorRate
  field_simp
  ring

theorem seedValue_eq_fraction (c : SeedCounts) (C₀ p : ℕ) :
    c.value C₀ p =
      ((c.positiveNumerator (threshold C₀ p) : ℝ) - c.negativeNumerator (threshold C₀ p)) /
        entryDenominator (threshold C₀ p) := by
  unfold SeedCounts.value hoppingStrength wallPrice
  rw [selectorRate_eq, selectorGap_eq]
  unfold SeedCounts.positiveNumerator SeedCounts.negativeNumerator entryDenominator selectorGapDen
  push_cast
  field_simp
  ring

private theorem seedValue_abs_le (c : SeedCounts) (C₀ p : ℕ) : |c.value C₀ p| ≤ c.mass := by
  let a := threshold C₀ p
  have hden : (0 : ℝ) < entryDenominator a := by exact_mod_cast entryDenominator_pos a
  have hnum : (c.positiveNumerator a : ℝ) + c.negativeNumerator a ≤
      (entryDenominator a : ℝ) * c.mass := by exact_mod_cast seedNumerators_le c a
  rw [seedValue_eq_fraction]
  change |((c.positiveNumerator a : ℝ) - c.negativeNumerator a) / (entryDenominator a : ℝ)| ≤ _
  rw [abs_div, abs_of_pos hden]
  apply (div_le_iff₀ hden).2
  rw [abs_le, mul_comm]
  have hp : (0 : ℝ) ≤ c.positiveNumerator a := Nat.cast_nonneg _
  have hn : (0 : ℝ) ≤ c.negativeNumerator a := Nat.cast_nonneg _
  exact ⟨by linarith, by linarith⟩

theorem bareSeed_norm_bound {A C₀ q : ℕ} (rule : LetterRule (Fin A))
    (alphabet : ProgramSite C₀ (Fin A) ≃ Fin q) (M p : ℕ) :
    ‖bareTable rule alphabet p M‖ ≤ (bareSeedBound rule alphabet M : ℝ) := by
  refine (norm_le_sum_entries _).trans ?_
  unfold bareSeedBound
  push_cast
  refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
  rw [bareTable_entryValue, Complex.norm_real, Real.norm_eq_abs]
  exact seedValue_abs_le _ _ _

theorem physicalScale_large {A C₀ q : ℕ} (rule : LetterRule (Fin A))
    (alphabet : ProgramSite C₀ (Fin A) ≃ Fin q) (M : ℕ) :
    2 * bareSeedBound rule alphabet M ≤ 2 ^ physicalScale rule alphabet M := by
  have h := Nat.lt_two_pow_self (n := physicalScale rule alphabet M)
  unfold physicalScale at h ⊢
  omega

theorem scaledSeed_hermitian {A C₀ q : ℕ} (rule : LetterRule (Fin A))
    (alphabet : ProgramSite C₀ (Fin A) ≃ Fin q) (M scale p : ℕ) :
    (scaledSeed rule alphabet M scale p).IsHermitian := by
  unfold scaledSeed
  apply (bareTable_hermitian rule alphabet p M).smul
  change star ((1 / (2 : ℝ) ^ scale : ℝ) : ℂ) = _
  rw [Complex.star_def, Complex.conj_ofReal]

theorem scaledSeed_norm_bound {A C₀ q : ℕ} (rule : LetterRule (Fin A))
    (alphabet : ProgramSite C₀ (Fin A) ≃ Fin q) (M p : ℕ) :
    ‖scaledSeed rule alphabet M (physicalScale rule alphabet M) p‖ ≤ 1 / 2 := by
  let scale := physicalScale rule alphabet M
  have hscale : 2 * (bareSeedBound rule alphabet M : ℝ) ≤ (2 : ℝ) ^ scale := by
    exact_mod_cast physicalScale_large rule alphabet M
  have hpow : (0 : ℝ) < 2 ^ scale := by positivity
  calc
    ‖scaledSeed rule alphabet M scale p‖ =
        (1 / (2 : ℝ) ^ scale) * ‖bareTable rule alphabet p M‖ := by
      rw [scaledSeed, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
    _ ≤ (1 / (2 : ℝ) ^ scale) * (bareSeedBound rule alphabet M : ℝ) :=
      mul_le_mul_of_nonneg_left (bareSeed_norm_bound rule alphabet M p) (by positivity)
    _ ≤ 1 / 2 := by
      rw [one_div_mul_eq_div, div_le_iff₀ hpow]
      linarith

end
end PlanarGap
