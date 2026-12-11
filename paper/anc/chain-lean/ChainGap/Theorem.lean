import ChainGap.SeedEncoding
import ChainGap.Undecidable
import ChainGap.Radii
import ChainGap.Consistency

/-! The computable common-shift statement for the four-site chain seed. -/
namespace ChainGap
open RobustGap
open scoped Matrix.Norms.L2Operator
noncomputable section

/-- An instance of the interval and degree data in §§12.5–15. Index a
collection of instances by the input, interval, clearance and perturbation. -/
structure AnalysisFrame (α β : Type) [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] where
  lower : ℕ → Submodule ℂ (Matrix α α ℂ)
  upper : ℕ → Submodule ℂ (Matrix β β ℂ)
  coefficient : Matrix α α ℂ →ₗ[ℂ] Matrix β β ℂ
  kernel : Matrix α α ℂ
  low : Matrix α α ℂ
  eligible : Submodule ℂ (Matrix α α ℂ)
  phase : Submodule ℂ (Matrix α α ℂ)
  error : ℝ

variable {α β J : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

def Contracts (frame : J → AnalysisFrame α β) : Prop :=
  ∀ j, RegisterContraction α β (frame j).lower (frame j).upper (frame j).coefficient

def Selects (frame : J → AnalysisFrame α β) : Prop :=
  ∀ j, SelectiveGap (frame j).kernel (frame j).low (frame j).eligible

def Compresses (frame : J → AnalysisFrame α β) : Prop :=
  ∀ j, Compression (frame j).kernel (frame j).eligible (frame j).phase (frame j).error

/-- The four stages are named hypotheses. The last two state the spectral
consequences of the relative form comparison and dense-window transfer. -/
structure ChainInputs {q : ℕ} {ι : ℕ → Type} [∀ L, Fintype (ι L)] [∀ L, DecidableEq (ι L)]
    (Vol : ∀ L, LocalTable q → Matrix (ι L) (ι L) ℂ) (T : ℕ → LocalTable q)
    (precision : ℕ → ℕ) (P : ℕ → Prop) (frame : J → AnalysisFrame α β)
    (reference : ∀ k L : ℕ, Matrix (ι L) (ι L) ℂ) : Prop where
  register : Contracts frame
  selective : Contracts frame → Selects frame
  compression : Contracts frame → Selects frame → Compresses frame
  form : Selects frame → Compresses frame → FormBoundInput Vol T precision reference
  relative : FormBoundInput Vol T precision reference → RelativeFormBound Vol T precision P
  dense : Selects frame → Compresses frame → DenseWindowTransfer Vol T precision P

theorem chainInputsSatisfiable (P : ℕ → Prop) :
    ∃ frame : Unit → AnalysisFrame Unit Unit,
      ChainInputs (mockVolume P) mockSeed mockPrecision P frame
        (fun p L => mockVolume P L (mockSeed p)) := by
  obtain ⟨r,s,c,fm,h,d⟩ := namedInputsConsistent P
  let f : AnalysisFrame Unit Unit := ⟨fun _ => ⊤, fun _ => ⊤, LinearMap.id,
    1, 0, ⊤, ⊤, 1/4⟩
  refine ⟨fun _ => f, ⟨fun _ => r, fun _ _ => ?_, fun _ _ _ => c, fun _ _ => fm, fun _ => h, fun _ _ => d⟩⟩
  intro A hA
  simp [f]

theorem inseparabilityFromLocalTable {D : ℕ} (e : ChainBasis D)
    (C : ℕ) (majorant : ℕ → ℕ) (effective : Computable majorant)
    (frame : J → AnalysisFrame α β)
    (reference : ∀ k L : ℕ, Matrix (Cfg localDimension 1 L) (Cfg localDimension 1 L) ℂ)
    (spectral : ChainInputs (openChain localDimension) (canonicalSeed e)
      (radiusPrecision C majorant) halts frame reference) :
    ∃ F : ℕ → LocalTable localDimension, ExactFamily e F ∧
      F = family e (canonicalSeed e) ∧
      (∀ n, (F n).IsHermitian ∧ ‖F n‖ < 3/2) ∧
      ∀ V : LocalTable localDimension, V.IsHermitian → HasTableName e V → ‖V‖ < (radius : ℝ) →
        ∃ index, IndexReduction (openChain localDimension) F V index halts ∧
          ¬ HasDecidableSeparator (gappedSetVia (openChain localDimension) F V)
            (gaplessSetVia (openChain localDimension) F V) := by
  let precision := radiusPrecision C majorant
  have hp : Computable precision := radiusPrecision_computable C majorant effective
  have selected := spectral.selective spectral.register
  have compressed := spectral.compression spectral.register selected
  have spectra := seedSpectraOfInputs _ _ precision halts
    (spectral.relative (spectral.form selected compressed)) (spectral.dense selected compressed)
  let F := family e (canonicalSeed e)
  have decodes : decodeTable e ∘ seedCoordinates e = canonicalSeed e :=
    funext (seedCoordinates_realize e)
  have he : ExactFamily e F := by
    rw [show F = family e (canonicalSeed e) from rfl, ← decodes]
    exact familyExact e _ (seedCoordinates_primrec e).to_comp
  refine ⟨F, he, rfl, familyBound e _ (fun k => ⟨canonicalSeed_hermitian e k,
    canonicalSeed_norm e k⟩), ?_⟩
  intro V herm name small
  obtain ⟨index, works⟩ := indexReduction _ e _ precision hp halts spectra V herm name small
  exact ⟨index, works, noSeparatorOfReduction _ _ V index halts
    (fun _ h => h.1) haltingUndecidable works⟩

end
end ChainGap
