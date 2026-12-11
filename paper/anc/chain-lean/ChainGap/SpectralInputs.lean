import ChainGap.Reduction
import Mathlib.LinearAlgebra.Matrix.PosDef

/-! Named analytic interfaces. The contraction and compression conclusions
are stated on operator filtrations. The stability interface uses the
spectral consequence of (19) needed for the halting branch. -/
namespace ChainGap
open RobustGap
open scoped Matrix.Norms.L2Operator ComplexOrder
noncomputable section

variable {q : ℕ} {ι : ℕ → Type} [∀ L, Fintype (ι L)] [∀ L, DecidableEq (ι L)]

/-- The matrix-coefficient contraction across a register blocking step (§13.4). -/
def RegisterContraction (α β : Type*) [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β]
    (lower : ℕ → Submodule ℂ (Matrix α α ℂ))
    (upper : ℕ → Submodule ℂ (Matrix β β ℂ))
    (coefficient : Matrix α α ℂ →ₗ[ℂ] Matrix β β ℂ) : Prop :=
  ∀ m, ∀ A ∈ lower m, coefficient A ∈ upper (100 * m / 101)

/-- Writing P for the local kernel projection, lowEnergy for the positive
spectral projection below the selective cutoff, and B for the filtered
operators supported in the cleared interval, the forbidden block vanishes. -/
def SelectiveGap {α : Type*} [Fintype α]
    (P lowEnergy : Matrix α α ℂ) (B : Submodule ℂ (Matrix α α ℂ)) : Prop :=
  ∀ A ∈ B, lowEnergy * A * P = 0

/-- Compress into the indicated phase algebra with a norm-controlled
representative, as in (17). The geometric existence and bounds on the
regions and phase readers belong to the analytic input. -/
def Compression {α : Type*} [Fintype α] [DecidableEq α]
    (P : Matrix α α ℂ) (B phase : Submodule ℂ (Matrix α α ℂ)) (η : ℝ) : Prop :=
  ∀ A ∈ B, A.IsHermitian →
    ∃ Z ∈ phase, Z.IsHermitian ∧ ‖Z‖ ≤ ‖A‖ ∧ ‖P * (A - Z) * P‖ ≤ η * ‖A‖

/-- Equation (19), including the unitary and the unobservable scalar
energy shift. The comparison is to the positive reference, which is
specified separately from the original translate sum. -/
def FormComparison {α : Type*} [Fintype α] [DecidableEq α]
    (reference actual : Matrix α α ℂ) : Prop :=
  ∃ (dressed U : Matrix α α ℂ) (shift a : ℝ), 0 ≤ a ∧ a < 1 ∧
    (star U) * U = 1 ∧ U * (star U) = 1 ∧
    actual = (star U) * dressed * U + (shift : ℂ) • (1 : Matrix α α ℂ) ∧
    (dressed - ((1 - a : ℝ) : ℂ) • reference).PosSemidef ∧
    (((1 + a : ℝ) : ℂ) • reference - dressed).PosSemidef

def FormBoundInput (Vol : ∀ L, LocalTable q → Matrix (ι L) (ι L) ℂ)
    (T : ℕ → LocalTable q) (precision : ℕ → ℕ)
    (reference : ∀ k L : ℕ, Matrix (ι L) (ι L) ℂ) : Prop :=
  ∀ k, 0 < k → ∀ W : LocalTable q, W.IsHermitian → ‖W‖ < epsilon precision k →
    ∃ L₀, ∀ L ≥ L₀, FormComparison (reference k L) (Vol L (T k + W))

/-- The part of Theorem 7 used to transfer a simple, uniformly gapped
reference sector. The effective majorant in §17.1 specifies precision. -/
def RelativeFormBound (Vol : ∀ L, LocalTable q → Matrix (ι L) (ι L) ℂ)
    (T : ℕ → LocalTable q) (precision : ℕ → ℕ) (halts : ℕ → Prop) : Prop :=
  ∀ k, 0 < k → halts k →
    ∃ b : ℝ, 0 < b ∧ ∀ W : LocalTable q, W.IsHermitian → ‖W‖ < epsilon precision k →
      ∃ L₀, ∀ L ≥ L₀,
        (eigs (Vol L (T k + W))).count (eigAt (Vol L (T k + W)) 0) = 1 ∧
        b ≤ eigAt (Vol L (T k + W)) 1 - eigAt (Vol L (T k + W)) 0

/-- The finite-volume dense-window conclusion of Lemma 8 applied to the
nonhalting reference from §15.4. Density is measured from the actual ground. -/
def DenseWindowTransfer (Vol : ∀ L, LocalTable q → Matrix (ι L) (ι L) ℂ)
    (T : ℕ → LocalTable q) (precision : ℕ → ℕ) (halts : ℕ → Prop) : Prop :=
  ∀ k, 0 < k → ¬ halts k → ∀ W : LocalTable q, W.IsHermitian → ‖W‖ < epsilon precision k →
    ∃ width : ℝ, 0 < width ∧ ∀ δ : ℝ, 0 < δ →
      ∃ L₀, ∀ L ≥ L₀, ∀ x ∈ Set.Icc (eigAt (Vol L (T k + W)) 0)
        (eigAt (Vol L (T k + W)) 0 + width),
        ∃ s ∈ specSet (Vol L (T k + W)), dist x s ≤ δ

theorem seedSpectraOfInputs (Vol : ∀ L, LocalTable q → Matrix (ι L) (ι L) ℂ)
    (T : ℕ → LocalTable q) (precision : ℕ → ℕ) (halts : ℕ → Prop)
    (relative : RelativeFormBound Vol T precision halts)
    (dense : DenseWindowTransfer Vol T precision halts) :
    SeedSpectra Vol T precision halts := by
  intro k hk W hW small
  constructor
  · intro yes
    obtain ⟨b, hb, h⟩ := relative k hk yes
    exact ⟨b, hb, h W hW small⟩
  · intro no
    obtain ⟨c, hc, h⟩ := dense k hk no W hW small
    refine ⟨c, hc, fun δ hδ => ?_⟩
    obtain ⟨L₀, hL₀⟩ := h δ hδ
    refine ⟨L₀, fun L hL x hx => ?_⟩
    obtain ⟨s, hs, hd⟩ := hL₀ L hL x hx
    exact (Metric.infDist_le_dist_of_mem hs).trans hd

end
end ChainGap
