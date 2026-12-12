import LocalField.Rational

namespace Additions

/-- Review §1. Count ordered refresh pairs through one global edge.
The edge need not have the exterior E. Each original filling count cancels
before summation over contributing exteriors (including start and stage). -/
theorem global_edge_load {ι : Type} (s : Finset ι) (Ω L P : ℕ) (F visits : ι → ℕ)
    (hΩ : 0 < Ω) (hF : ∀ e ∈ s, 0 < F e)
    (hcount : ∀ e ∈ s, visits e ≤ P * F e) :
    (∑ e ∈ s, (L:ℝ) * visits e / (2 * Ω * F e)) ≤
      (s.card:ℝ) * L * P / (2 * Ω) := by
  have h : (0:ℝ) < Ω := by exact_mod_cast hΩ
  calc
    _ ≤ ∑ _e ∈ s, (L:ℝ) * P / (2 * Ω) := by
      apply Finset.sum_le_sum
      intro e he
      have hf : (0:ℝ) < F e := by exact_mod_cast hF e he
      have hv : (visits e:ℝ) ≤ P * (F e:ℝ) := by exact_mod_cast hcount e he
      calc
        _ ≤ (L:ℝ) * (P * F e) / (2 * Ω * F e) := by gcongr
        _ = _ := by field_simp
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]; ring

/-- Review §2. A term of length d on the ring is counted L-d times.
The interval estimate transfers with loss at most L/(L-J). -/
theorem ring_charge_loss {ι : Type} (s : Finset ι) (L J : ℕ) (d : ι → ℕ)
    (u : ι → ℝ) (B : ℝ) (hL : J < L) (hd : ∀ i ∈ s, d i ≤ J)
    (hu : ∀ i ∈ s, 0 ≤ u i)
    (h : ∑ i ∈ s, ((L-d i : ℕ):ℝ) * u i ≤ L * B) :
    ∑ i ∈ s, u i ≤ (L:ℝ) / (L-J) * B := by
  have hp : (0:ℝ) < (L:ℝ)-J := sub_pos.mpr (by exact_mod_cast hL)
  rw [div_mul_eq_mul_div, le_div_iff₀ hp, mul_comm, Finset.mul_sum]
  refine le_trans (Finset.sum_le_sum ?_) h
  intro i hi
  have hdi := hd i hi
  apply mul_le_mul_of_nonneg_right _ (hu i hi)
  rw [Nat.cast_sub (show d i ≤ L by omega)]
  exact sub_le_sub_left (by exact_mod_cast hdi) _

end Additions
