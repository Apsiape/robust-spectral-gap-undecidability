import LocalField.Fields
import RobustGap.C1

open scoped Matrix.Norms.L2Operator

namespace LocalField

open RobustGap

noncomputable section

/-- A constant change of the clean table is an admissible change of an arbitrary field
whenever its norm is below the radius of the ball. -/
theorem translate_in_ball {d R : ℕ} (W : Field d R) (D : Table d R 3) (ρ : ℝ)
    (hW : HermitianField W) (hD : D.IsHermitian) (hρ : ‖D‖ < ρ) :
    HermitianField (W + constant D) ∧ InBall ((W + constant D) - W) ρ := by
  refine ⟨fun v => (hW v).add hD, ‖D‖, hρ, fun v => ?_⟩
  change ‖W v + D - W v‖ ≤ ‖D‖
  rw [add_sub_cancel_left]

/-- The sup-norm obstruction applies even at a noncomputable centre. -/
theorem movingInput {d R D : ℕ} (e : BoxCfg d R 3 ≃ Fin D)
    (h : ℕ → Table d R 3) (W : Field d R) (ρ : ℝ)
    (hH : ∀ n, (h n).IsHermitian) (hc : ComputableFamily e h)
    (hb : ∃ B : ℝ, ∀ n, ‖h n‖ ≤ B) (hW : HermitianField W) (hρ : 0 < ρ)
    (hstable : ∀ V, HermitianField V → InBall (V - W) ρ →
      GappedSet h V = GappedSet h W) :
    ComputablePred (fun n => n ∈ GappedSet h W) := by
  refine computablePred_of_locallyConstant e h hc hb _ ρ hρ (fun n m hnm => ?_)
  let V := W + constant (h m - h n)
  have hV := translate_in_ball W (h m - h n) ρ hW ((hH m).sub (hH n))
    (by simpa only [norm_sub_rev] using hnm)
  have hadd : constant (h n) + V = constant (h m) + W := by
    funext v
    change h n + (W v + (h m - h n)) = h m + W v
    abel
  calc
    n ∈ GappedSet h W ↔ n ∈ GappedSet h V := by rw [hstable V hV.1 hV.2]
    _ ↔ m ∈ GappedSet h W := by
      change Gapped (fun L => anchoredVolume d R L (constant (h n) + V)) ↔
        Gapped (fun L => anchoredVolume d R L (constant (h m) + W))
      rw [hadd]

end

end LocalField

