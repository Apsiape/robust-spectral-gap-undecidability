import PlanarGap.Reduction
import PlanarGap.Definitions
import PlanarGap.Layout

/-! Named spectral estimates. These can be instantiated with another volume map for consistency. -/
namespace PlanarGap
open RobustGap
open scoped Matrix.Norms.L2Operator
noncomputable section

variable {q : ℕ} {ι : ℕ → Type} [∀ L, Fintype (ι L)] [∀ L, DecidableEq (ι L)]

theorem seedSpectraOfBandInputs (Vol : ∀ L, SquareTable q → Matrix (ι L) (ι L) ℂ)
    (T : ℕ → SquareTable q) (C₀ scale c d : ℕ)
    (stable : StabilityInput Vol T C₀ scale c d)
    (band : TwoWallBandInput Vol T C₀ scale c d) : SeedSpectra Vol T C₀ scale c d := by
  intro p hp W hW small
  constructor
  · intro h
    obtain ⟨⟨γ, hγ, L₁, h₁⟩, L₂, h₂⟩ := (stable p hp W hW small).1 h
    refine ⟨γ, hγ, max L₁ L₂, fun L hL => ⟨h₂ L ((le_max_right _ _).trans hL), ?_⟩⟩
    exact (h₁ L ((le_max_left _ _).trans hL)).2.2
  · intro h
    obtain ⟨c, hc, hdense⟩ := band p hp W hW small h
    refine ⟨c, hc, fun ε hε => ?_⟩
    obtain ⟨L₀, hL₀⟩ := hdense ε hε
    refine ⟨L₀, fun L hL x hx => ?_⟩
    obtain ⟨k, _, hmem, hdist⟩ := hL₀ L hL x hx
    exact (Metric.infDist_le_dist_of_mem
      (show eigAt (Vol L (T p + W)) k ∈ specSet (Vol L (T p + W)) from hmem)).trans hdist

end
end PlanarGap
