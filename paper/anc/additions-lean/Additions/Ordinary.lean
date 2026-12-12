import LocalField.Readout
import Additions.Arithmetic

open LocalField
namespace Additions

noncomputable section

/-- Geometry for all positive lengths. At unused lengths the multiplicity may be zero. -/
def bond : ℝ := 7/250
def endFactor : ℝ := (1/16)^2

/-- Only clean singular value estimates and uniform approximants are needed. -/
structure Splitting (δ : ℕ → ℝ) : Prop where
  lower : ∀ K, 0 < K → endFactor * bond^K / 2 ≤ δ K
  upper : ∀ K, endFactor * bond^K ≥ δ K
  nonneg : ∀ K, 0 ≤ δ K
  effective : ∃ w : ℕ → ℕ → RatCode, Computable₂ w ∧
    ∀ i k, |(w i k).val - δ i| ≤ 1/2^k

/-- A useful one-sided remainder estimate, with no effective convergence assumption. -/
theorem geometric_tail (f : ℕ → ℝ) (s r c : ℝ) (n : ℕ)
    (hs : HasSum f s) (hr : 0 ≤ r) (hr' : r < 1)
    (hf : ∀ i, 0 ≤ f (i+n) ∧ f (i+n) ≤ c * r^i) :
    0 ≤ s - ∑ i ∈ Finset.range n, f i ∧
    s - ∑ i ∈ Finset.range n, f i ≤ c * (1-r)⁻¹ := by
  rw [← hasSum_nat_add_iff' n] at hs
  exact ⟨hasSum_le (fun i => (hf i).1) hasSum_zero hs,
    hasSum_le (fun i => (hf i).2) hs ((hasSum_geometric_of_lt_one hr hr').mul_left c)⟩

def ordinaryApprox (a : ℕ → ℕ) (w : ℕ → ℕ → RatCode) (k : ℕ) : RatCode :=
  RatCode.fold RatCode.add (RatCode.nat 0)
    (fun i => (RatCode.nat (a i)).mul (w i (3*(k+2)))) (k+2)

theorem ordinary_computable (a : ℕ → ℕ) (δ : ℕ → ℝ) (s : ℝ)
    (ha : Computable a) (hc : ∀ K, a K ≤ 2 * 2^(K/3)) (hδ : Splitting δ)
    (hs : HasSum (fun i => (a i : ℝ) * δ i) s) : ComputableReal s := by
  obtain ⟨w, hw, he⟩ := hδ.effective
  refine ⟨ordinaryApprox a w, ?_, fun k => ?_⟩
  · have hN := Primrec.nat_add.to_comp.comp (Computable.id (α := ℕ)) (Computable.const 2)
    have ht : Computable₂ fun (k i : ℕ) =>
        (RatCode.nat (a i)).mul (w i (3*(k+2))) :=
      RatCode.primrec_mul.to_comp.comp (RatCode.primrec_nat.to_comp.comp (ha.comp Computable.snd))
        (hw.comp Computable.snd
          (Primrec.nat_mul.to_comp.comp (Computable.const 3) (hN.comp Computable.fst)))
    exact RatCode.computable_fold _ _ RatCode.primrec_add.to_comp _ ht _ hN
  let N := k+2
  have hcount (i : ℕ) : (a i : ℝ) ≤ 2 * 2^i := by
    exact_mod_cast (hc i).trans (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right
      (by decide : 0 < 2) (Nat.div_le_self i 3)))
  have ht := geometric_tail _ s (1/2) ((1/2)^N) N hs (by norm_num) (by norm_num) (by
    intro i
    refine ⟨mul_nonneg (by positivity) (hδ.nonneg _), ?_⟩
    calc
      _ ≤ (2 * 2^(i+N)) * (endFactor * bond^(i+N)) :=
        mul_le_mul (hcount _) (hδ.upper _) (hδ.nonneg _) (by positivity)
      _ = (2*endFactor) * (2*bond)^(i+N) := by rw [mul_pow]; ring
      _ ≤ 1 * (1/2 : ℝ)^(i+N) :=
        mul_le_mul (by norm_num [endFactor]) (pow_le_pow_left₀ (by norm_num [bond])
          (by norm_num [bond]) _) (by unfold bond; positivity) (by norm_num)
      _ = _ := by rw [one_mul, add_comm, pow_add])
  have ht' : (1/2 : ℝ)^N * (1-1/2)⁻¹ = 1/2^(k+1) := by
    dsimp [N]
    rw [one_div, inv_pow, show k+2 = k+1+1 by omega, pow_succ]
    field_simp
    ring
  rw [ht'] at ht
  let y := ∑ i ∈ Finset.range N, (a i : ℝ) * δ i
  have he' : |(ordinaryApprox a w k).val - y| ≤ 1/2^(k+1) := by
    unfold ordinaryApprox y
    rw [RatCode.val_sum, ← Finset.sum_sub_distrib]
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    calc
      _ ≤ ∑ _i ∈ Finset.range N, (2 * 2^N : ℝ) * (1 / 2^(3*N)) := by
        refine Finset.sum_le_sum (fun i hi => ?_)
        rw [RatCode.val_mul, RatCode.val_nat, ← mul_sub, abs_mul, Nat.abs_cast]
        have hai := (hcount i).trans (mul_le_mul_of_nonneg_left
          (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (Finset.mem_range.mp hi).le)
          (by norm_num))
        exact mul_le_mul hai (he i _) (abs_nonneg _) (by positivity)
      _ = (N : ℝ) * ((2 * 2^N) * (1 / 2^(3*N))) := by simp
      _ ≤ 2^N * ((2 * 2^N) * (1 / 2^(3*N))) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact_mod_cast (Nat.lt_two_pow_self (n := N)).le
      _ = 1/2^(k+1) := by
        rw [show 3*N = N+N+(k+1)+1 by dsimp [N]; omega, pow_succ, pow_add, pow_add]
        field_simp
        all_goals dsimp [N]; ring
  have ht'' : |y-s| ≤ 1/2^(k+1) := by
    rw [abs_sub_comm, abs_of_nonneg ht.1]
    exact ht.2
  exact (abs_sub_le _ y _).trans ((add_le_add he' ht'').trans_eq (by rw [pow_succ]; ring))

end
end Additions
