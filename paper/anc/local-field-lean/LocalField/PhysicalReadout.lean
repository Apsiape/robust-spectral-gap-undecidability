import LocalField.Spectral
import LocalField.StationROM
import LocalField.TapeUniversality
import LocalField.DigitSeries
import LocalField.EffectiveTable

open scoped BigOperators Matrix.Norms.L2Operator

namespace LocalField

open RobustGap

noncomputable section

def paperDigit (δ : ℕ → ℝ) (n : ℕ) : ℝ :=
  if bits physicalBlankHalts n then δ n else 0

/-- The clean series in (7), indexed by n = ℓ − 32. Approximants and tail estimates are
outputs of the clean exchange calculation. -/
structure PhysicalCalibration (x : ℝ) where
  weight : ℕ → ℝ
  ordinary : ℝ
  summable_ordinary : Summable (fun n => (ordinaryCount n : ℝ) * weight n)
  ordinary_eq : ordinary = ∑' n, (ordinaryCount n : ℝ) * weight n
  value_eq : x = ordinary + ∑' n, paperDigit weight n
  weight_bounds : ∀ n,
    2 * coupling ^ ((11/10 : ℝ) * stationLength n) ≤ weight n ∧
    weight n ≤ 2 * coupling ^ ((9/10 : ℝ) * stationLength n)
  ordinaryApprox : ℕ → RatCode
  weightApprox : ℕ → ℕ → RatCode
  precision : ℕ → ℕ
  computable_ordinary : Computable ordinaryApprox
  computable_weight : Computable₂ weightApprox
  computable_precision : Computable precision
  ordinary_error : ∀ k, |(ordinaryApprox k).val - ordinary| ≤ 1 / 2^k
  weight_error : ∀ n k, |(weightApprox n k).val - weight n| ≤ 1 / 2^k
  margin : ∀ n, 16 / 2^precision n ≤ weight n
  summable_digits : Summable (paperDigit weight)
  optional_tail : ∀ n, ∑' i, paperDigit weight (n+1+i) ≤ weight n / 4

def PhysicalCalibration.cuts {x : ℝ} (C : PhysicalCalibration x) :
    ReadoutCuts physicalBlankHalts x := by
  have hsplit (n : ℕ) : x = prefixEnergy physicalBlankHalts C.ordinary C.weight n +
      paperDigit C.weight n + ∑' i, paperDigit C.weight (n+1+i) := by
    calc
      x = C.ordinary + ∑' i, paperDigit C.weight i := C.value_eq
      _ = _ := by
        rw [← C.summable_digits.sum_add_tsum_nat_add (n+1), Finset.sum_range_succ]
        simp only [prefixEnergy, paperDigit, Nat.add_comm _ (n+1), add_assoc]
  refine cutsFromSeries physicalBlankHalts x C.ordinary C.weight C.ordinaryApprox C.weightApprox
    C.precision C.computable_ordinary C.computable_weight C.computable_precision C.ordinary_error
    C.weight_error C.margin ?_ ?_
  · classical
    intro n h
    have hn : paperDigit C.weight n = 0 := by simp [paperDigit, bits, h]
    refine (hsplit n).trans_le ?_
    rw [hn, add_zero]
    exact add_le_add_right (C.optional_tail n) _
  · classical
    intro n h
    have hn : paperDigit C.weight n = C.weight n := by simp [paperDigit, bits, h]
    refine le_trans ?_ (hsplit n).symm.le
    rw [hn]
    apply le_add_of_nonneg_right
    refine tsum_nonneg fun i => ?_
    have hn : 0 ≤ C.weight (n+1+i) := (by positivity : (0 : ℝ) ≤ 16/2^C.precision (n+1+i))
      |>.trans (C.margin _)
    unfold paperDigit
    split
    · exact hn
    · exact le_rfl

/-- Exact tape-language version of the physical statement. The calibration uses (7). -/
def PrintedFieldInseparability : Prop :=
  ∀ (A T F : Table paperSiteDim paperSide 3) (f : Branch paperSiteDim paperSide),
    let M := paperMaterial A T F
    PerturbationExpansion M f →
    (∃ x : ℝ, Nonempty (PhysicalCalibration x) ∧
      ∀ V, HermitianField V → InBall V paperRadius →
        (∀ q : ℂ, f V 0 q = q - (x : ℂ)) ∧
        (∀ u q, 0 < (f V (scaleAt u : ℂ) (priceAt M.priceCap.val q : ℂ)).re →
          queryIndex u q ∈ GappedSet M.family V) ∧
        (∀ u q, (f V (scaleAt u : ℂ) (priceAt M.priceCap.val q : ℂ)).re < 0 →
          queryIndex u q ∈ GaplessSet M.family V)) →
    ∀ V : Field paperSiteDim paperSide, HermitianField V → InBall V paperRadius →
      ¬ HasDecidableSeparator (GappedSet M.family V) (GaplessSet M.family V)

theorem printedFieldInseparability : PrintedFieldInseparability := by
  unfold PrintedFieldInseparability
  dsimp only
  intro A T F f hp he V hV hball
  obtain ⟨x, ⟨C⟩, he⟩ := he
  exact inseparabilityVia _ (paperMaterial A T F) f physicalBlankHalts physicalBlankHalts_undecidable
    paperCap_le_one hp ⟨x, ⟨C.cuts⟩, he⟩ V hV hball

end

end LocalField
