import PlanarGap.Definitions
import PlanarGap.SpectralInputs
import PlanarGap.Histogram
import PlanarGap.SeedEncoding

/-! The open-square theorem from the three named estimates and a rational seed realization. -/
namespace PlanarGap
open RobustGap
open scoped Matrix.Norms.L2Operator

/-- The conclusion of §9 with stability and the two-wall result kept separate. -/
theorem inseparabilityFromSpectralInputs {q D : ℕ} (e : BoxCfg q 3 2 ≃ Fin D)
    (seed : ℕ → Coordinates) (hc : Computable seed) (C₀ scale c d : ℕ)
    (bounds : ∀ p, (decodeTable e (seed p)).IsHermitian ∧ ‖decodeTable e (seed p)‖ ≤ 1 / 2)
    (stable : StabilityInput (fun L h => volumeHam q 3 2 L h) (decodeTable e ∘ seed) C₀ scale c d)
    (band : TwoWallBandInput (fun L h => volumeHam q 3 2 L h) (decodeTable e ∘ seed) C₀ scale c d) :
    ∃ F : ℕ → SquareTable q, ExactFamily e F ∧
      (∀ n, (F n).IsHermitian ∧ ‖F n‖ < 1) ∧
      ∀ V : SquareTable q, V.IsHermitian → HasTableName e V → ‖V‖ < (radius : ℝ) →
        ∃ index, IndexReduction (fun L h => volumeHam q 3 2 L h) F V index ∧
          ¬ HasDecidableSeparator (gappedSet F V) (gaplessSet F V) :=
  openSquareInseparability e seed hc C₀ scale c d bounds
    (seedSpectraOfBandInputs _ _ C₀ scale c d stable band)

/-- Inseparability for the explicit countershift family built from the normalized local table.
Only the microscopic rule and the three named estimates are inputs to the construction. -/
theorem inseparabilityFromLocalTable {A C₀ q D : ℕ} (rule : LetterRule (Fin A))
    (alphabet : ProgramSite C₀ (Fin A) ≃ Fin q) (e : BoxCfg q 3 2 ≃ Fin D)
    (M c d : ℕ) :
    let scale := physicalScale rule alphabet M
    let T := scaledSeed rule alphabet M scale
    let F := family e T
    HistogramInput (Fin A) C₀ (boardFaults rule) →
    (HistogramInput (Fin A) C₀ (boardFaults rule) →
      StabilityInput (fun L h => volumeHam q 3 2 L h) T C₀ scale c d) →
    TwoWallBandInput (fun L h => volumeHam q 3 2 L h) T C₀ scale c d →
    ExactFamily e F ∧ (∀ n, (F n).IsHermitian ∧ ‖F n‖ < 1) ∧
      ∀ V : SquareTable q, V.IsHermitian → HasTableName e V → ‖V‖ < (radius : ℝ) →
        ∃ index, IndexReduction (fun L h => volumeHam q 3 2 L h) F V index ∧
          ¬ HasDecidableSeparator (gappedSet F V) (gaplessSet F V) := by
  dsimp only
  intro histogramBound stable band
  let scale := physicalScale rule alphabet M
  let T := scaledSeed rule alphabet M scale
  obtain ⟨seed, hc, realizes, _⟩ := physicalSeed_verified rule alphabet e M
  have bounds (p : ℕ) : (T p).IsHermitian ∧ ‖T p‖ ≤ 1 / 2 :=
    ⟨scaledSeed_hermitian rule alphabet M scale p, scaledSeed_norm_bound rule alphabet M p⟩
  refine ⟨?_, ?_, ?_⟩
  · simpa only [realizes] using familyExact e seed hc
  · intro n
    obtain ⟨herm, small⟩ := familyBound e T bounds n
    exact ⟨herm, small.trans (by norm_num)⟩
  · intro V herm name small
    have spectra := seedSpectraOfBandInputs _ T C₀ scale c d (stable histogramBound) band
    obtain ⟨index, hindex⟩ := indexReduction _ e T C₀ scale c d spectra V herm name small
    exact ⟨index, hindex, noSeparatorOfReduction _ _ V index hindex⟩

end PlanarGap
