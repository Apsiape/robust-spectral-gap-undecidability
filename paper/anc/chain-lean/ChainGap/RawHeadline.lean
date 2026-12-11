import ChainGap.Theorem
import ChainGap.LevelOneSource

namespace ChainGap
open RobustGap
open scoped Matrix.Norms.L2Operator
noncomputable section

theorem scaledSeed_hermitian_of_raw (k : ℕ) (raw : (rawTable k).IsHermitian) :
    (scaledSeed k).IsHermitian := by
  apply Matrix.IsHermitian.ext
  intro i j
  have same := raw.apply i j
  change star (↑(rawEntry k (atSites j) (atSites i)) : ℂ) =
    ↑(rawEntry k (atSites i) (atSites j)) at same
  rw [star_ratCast] at same
  change star (↑(rawEntry k (atSites j) (atSites i) / scaleDen : ℚ) : ℂ) =
    ↑(rawEntry k (atSites i) (atSites j) / scaleDen : ℚ)
  rw [star_ratCast]
  simp only [Rat.cast_div, Rat.cast_natCast, same]

theorem canonicalSeed_eq_scaledSeed_of_move_checks {D : ℕ} (e : ChainBasis D)
    (matching : LevelOneMoveChecks) : canonicalSeed e = scaledSeed := by
  funext k
  exact canonicalSeed_agrees e k (scaledSeed_hermitian_of_raw k
    (rawTable_hermitian_from_move_checks k matching))

/-- This statement takes the analytic hypotheses on the scaled raw table.
It requires the universal descriptor certificate to identify the seed. -/
theorem inseparabilityFromRawTable {D : ℕ} (e : ChainBasis D)
    (C : ℕ) (majorant : ℕ → ℕ) (effective : Computable majorant)
    {α β J : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (frame : J → AnalysisFrame α β)
    (reference : ∀ _k L : ℕ, Matrix (Cfg localDimension 1 L) (Cfg localDimension 1 L) ℂ)
    (matching : LevelOneMoveChecks)
    (spectral : ChainInputs (openChain localDimension) scaledSeed
      (radiusPrecision C majorant) halts frame reference) :
    ∃ F : ℕ → LocalTable localDimension, ExactFamily e F ∧
      F = family e scaledSeed ∧
      (∀ n, (F n).IsHermitian ∧ ‖F n‖ < 3/2) ∧
      ∀ V : LocalTable localDimension, V.IsHermitian → HasTableName e V → ‖V‖ < (radius : ℝ) →
        ∃ index, IndexReduction (openChain localDimension) F V index halts ∧
          ¬ HasDecidableSeparator (gappedSetVia (openChain localDimension) F V)
            (gaplessSetVia (openChain localDimension) F V) := by
  rw [← canonicalSeed_eq_scaledSeed_of_move_checks e matching] at spectral ⊢
  exact inseparabilityFromLocalTable e C majorant effective frame reference spectral

end
end ChainGap
