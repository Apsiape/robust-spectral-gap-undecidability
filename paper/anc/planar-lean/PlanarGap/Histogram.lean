import PlanarGap.Layout
import PlanarGap.Definitions

/-! The finite-volume histogram statement from §4. -/
open RobustGap
namespace PlanarGap

theorem zoom_succ_le (C₀ k : ℕ) : zoom C₀ (k + 1) ≤ 2 * zoom C₀ k := by
  unfold zoom boxSide
  rw [show C₀ + (k + 1) = C₀ + k + 1 by omega, pow_succ]
  omega

theorem zoom_le_period_succ (C₀ k : ℕ) : zoom C₀ k ≤ period C₀ (k + 1) := by
  have h := period_ge_succ C₀ k
  simpa [period] using Nat.mul_le_mul_left (zoom C₀ k) (show 1 ≤ period C₀ k by omega)

theorem observationPeriod_polynomial (C₀ : ℕ) :
    ∃ C : ℕ, 0 < C ∧ ∀ r, observationPeriod C₀ r ≤ C * (1 + r) ^ 3 := by
  refine ⟨max (period C₀ 2) 8000, by omega, fun r => ?_⟩
  let k := Nat.find (existsLargePeriod C₀ r)
  change period C₀ (k + 1) ≤ _
  have hleast : ∀ s < k, period C₀ s ≤ 10 * (r + 1) := by
    intro s hs
    exact Nat.le_of_not_gt (Nat.find_min (existsLargePeriod C₀ r) hs)
  have hpositive : 0 < k := by
    by_contra h
    have hk : k = 0 := by omega
    have h := Nat.find_spec (existsLargePeriod C₀ r)
    change 10 * (r + 1) < period C₀ k at h
    rw [hk, period] at h
    omega
  rcases k with _ | _ | k
  · omega
  · have hpow : 1 ≤ (1 + r) ^ 3 := Nat.succ_le_of_lt (pow_pos (by omega) _)
    simpa using Nat.mul_le_mul (le_max_left (period C₀ 2) 8000) hpow
  · have hp := hleast (k + 1) (by omega)
    have hz := zoom_le_period_succ C₀ k
    have hz₁ := zoom_succ_le C₀ k
    have hz₂ : zoom C₀ (k + 2) ≤ 2 * zoom C₀ (k + 1) := zoom_succ_le C₀ (k + 1)
    have hm := Nat.mul_le_mul
      (show zoom C₀ (k + 2) ≤ 4 * (10 * (r + 1)) by omega)
      (Nat.mul_le_mul (show zoom C₀ (k + 1) ≤ 2 * (10 * (r + 1)) by omega) hp)
    have per (t : ℕ) : period C₀ (t + 1) = zoom C₀ t * period C₀ t := by rw [period]
    rw [per (k + 2), per (k + 1)]
    refine hm.trans ?_
    calc
      _ = 8000 * (1 + r) ^ 3 := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (le_max_right _ _)

theorem histogramConsistency (C₀ : ℕ) : HistogramInput Unit C₀ (fun _ _ => 0) := by
  obtain ⟨C, hC, bound⟩ := observationPeriod_polynomial C₀
  refine ⟨fun _ _ => ⟨fun _ => (), rfl⟩, C, hC, fun L r _ => ⟨bound r, ?_⟩⟩
  intro u v _
  have same : v = u := Subsingleton.elim _ _
  subst v
  simp [histogramDistance]

end PlanarGap
