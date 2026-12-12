import LocalField.Interpolation
import Mathlib.Analysis.Complex.CauchyIntegral

open scoped BigOperators
open Polynomial

namespace LocalField

noncomputable section

/-- Adding the contour point as an extra Lagrange node yields the partial fraction formula. -/
private theorem kernel_decomposition (s : Finset ℕ) (w : ℕ → ℂ) (z : ℂ) (e : ℕ)
    (he : e ∉ s) (hz : z ≠ 0) (hw : Set.InjOn w s) (hne : ∀ i ∈ s, z ≠ w i) :
    z⁻¹ * (∏ j ∈ s, -w j / (z - w j)) =
      z⁻¹ - ∑ i ∈ s, ((Lagrange.basis s w i).eval 0) * (z - w i)⁻¹ := by
  let v := fun j => if j = e then z else w j
  have hv : Set.InjOn v ((insert e s : Finset ℕ) : Set ℕ) := by
    intro i hi j hj hij
    change i ∈ (insert e s : Finset ℕ) at hi
    change j ∈ (insert e s : Finset ℕ) at hj
    rcases Finset.mem_insert.mp hi with (hie | hi)
    · subst i
      rcases Finset.mem_insert.mp hj with (hje | hj)
      · exact hje.symm
      · have hje : j ≠ e := fun heq => he (heq ▸ hj)
        exact (hne j hj (by simpa [v, hje] using hij)).elim
    · have hie : i ≠ e := fun heq => he (heq ▸ hi)
      rcases Finset.mem_insert.mp hj with (hje | hj)
      · subst j
        exact (hne i hi (by simpa [v, hie] using hij.symm)).elim
      · have hje : j ≠ e := fun heq => he (heq ▸ hj)
        exact hw hi hj (by simpa [v, hie, hje] using hij)
  have heval :
      (Lagrange.basis (insert e s) v e).eval 0 = ∏ j ∈ s, -w j / (z - w j) := by
    rw [Lagrange.basis, Finset.erase_insert he, Polynomial.eval_prod]
    apply Finset.prod_congr rfl
    intro j hj
    have hjne : j ≠ e := fun h => he (h ▸ hj)
    simp [Lagrange.basisDivisor, v, hjne, div_eq_mul_inv, mul_comm]
  have hrest (i : ℕ) (hi : i ∈ s) :
      (Lagrange.basis (insert e s) v i).eval 0 =
        (Lagrange.basis s w i).eval 0 * (z * (z - w i)⁻¹) := by
    have hine : i ≠ e := fun h => he (h ▸ hi)
    rw [Lagrange.basis, Finset.erase_insert_of_ne hine.symm, Finset.prod_insert
      (fun h => he (Finset.mem_of_mem_erase h)), Polynomial.eval_mul, Lagrange.basis,
      Polynomial.eval_prod, Polynomial.eval_prod]
    have hprod : (∏ j ∈ s.erase i, (Lagrange.basisDivisor (v i) (v j)).eval 0) =
        ∏ j ∈ s.erase i, (Lagrange.basisDivisor (w i) (w j)).eval 0 := by
      refine Finset.prod_congr rfl (fun j hj => ?_)
      have hjne : j ≠ e := fun h => he (h ▸ Finset.mem_of_mem_erase hj)
      simp [v, hine, hjne]
    rw [hprod]
    simp only [Lagrange.basisDivisor, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_sub, Polynomial.eval_X, zero_sub, v, ite_eq_right hine, ↓reduceIte]
    rw [show w i - z = -(z - w i) by ring, inv_neg]
    ring
  have hsum := congrArg (Polynomial.eval (0 : ℂ)) (Lagrange.sum_basis hv
    (Finset.insert_nonempty e s))
  rw [Polynomial.eval_finsetSum, Polynomial.eval_one, Finset.sum_insert he, heval] at hsum
  have hr : ∑ i ∈ s, (Lagrange.basis (insert e s) v i).eval 0 =
      ∑ i ∈ s, (Lagrange.basis s w i).eval 0 * (z * (z - w i)⁻¹) :=
    Finset.sum_congr rfl hrest
  rw [hr] at hsum
  have heq : ∑ i ∈ s, (Lagrange.basis s w i).eval 0 * (z * (z - w i)⁻¹) =
      z * ∑ i ∈ s, (Lagrange.basis s w i).eval 0 * (z - w i)⁻¹ := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [heq] at hsum
  have hscaled := congrArg (z⁻¹ * ·) hsum
  simp only [mul_add, ← mul_assoc, inv_mul_cancel₀ hz, one_mul, mul_one] at hscaled
  exact eq_sub_of_add_eq hscaled

private theorem node_norm_bound (n i : ℕ) (hi : i ∈ Finset.range (n+1)) :
    ‖(node n i : ℂ)‖ ≤ 101/100 := by
  have hil : (i : ℝ) ≤ (n : ℝ)+1 := by
    exact_mod_cast (Finset.mem_range.mp hi).le
  rw [Complex.norm_real, Real.norm_eq_abs, node_formula, abs_of_nonneg (by positivity)]
  have hdiv : (i : ℝ) / (100*(↑n+1)) ≤ 1/100 := (div_le_iff₀ (by positivity)).mpr (by linarith)
  linarith

private theorem complex_basis_weight (n i : ℕ) (hi : i ∈ Finset.range (n+1)) :
    (((lagrangeWeight n i).val : ℝ) : ℂ) =
      (Lagrange.basis (Finset.range (n+1)) (fun j => (node n j : ℂ)) i).eval 0 := by
  rw [lagrangeWeight_eq_basis n i hi]
  simp only [Lagrange.basis, Polynomial.eval_prod, Lagrange.basisDivisor, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_sub, Polynomial.eval_X, zero_sub]
  push_cast
  rfl

/-- Cauchy's formula on |z|=3 gives the (101/199)^(n+1) interpolation error at zero. -/
theorem lagrangeRemainder_of_holomorphic (Q : ℂ → ℂ) (B : ℝ)
    (hd : DifferentiableOn ℂ Q (Metric.ball 0 4))
    (hB : ∀ z, ‖z‖ < 4 → ‖Q z‖ ≤ B) : LagrangeRemainder Q B := by
  intro n
  classical
  let s := Finset.range (n+1)
  let w := fun j => (node n j : ℂ)
  let a := fun i => ((lagrangeWeight n i).val : ℂ)
  let g := fun z : ℂ => z⁻¹ * (∏ j ∈ s, -w j / (z - w j)) * Q z
  let d := fun t z : ℂ => (z - t)⁻¹ * Q z
  have hd' : DifferentiableOn ℂ Q (Metric.closedBall 0 3) := hd.mono (by
    intro z hz
    simp only [Metric.mem_closedBall, dist_zero_right] at hz
    simp only [Metric.mem_ball, dist_zero_right]
    linarith)
  have hcir (t : ℂ) (ht : ‖t‖ < 3) : CircleIntegrable (d t) 0 3 := by
    apply ContinuousOn.circleIntegrable (by norm_num)
    apply ContinuousOn.mul _ (hd'.continuousOn.mono Metric.sphere_subset_closedBall)
    apply (continuousOn_id.sub continuousOn_const).inv₀
    intro z hz
    have hzn : ‖z‖ = 3 := by simpa [Metric.mem_sphere] using hz
    intro he
    have heq : z = t := sub_eq_zero.mp he
    rw [heq] at hzn
    linarith
  have hdci (t : ℂ) (ht : ‖t‖ < 3) :
      (∮ z in C(0,3), d t z) = (2 * (Real.pi : ℂ) * Complex.I) * Q t := by
    have hmem : t ∈ Metric.ball (0 : ℂ) 3 := by simpa [Metric.mem_ball] using ht
    simpa [d, smul_eq_mul] using hd'.circleIntegral_sub_inv_smul hmem
  have hwi (i : ℕ) (hi : i ∈ s) : ‖w i‖ < 3 :=
    (node_norm_bound n i hi).trans_lt (by norm_num)
  have hcSum : CircleIntegrable (fun z => ∑ i ∈ s, a i * d (w i) z) 0 3 := by
    apply (continuousOn_finsetSum _ fun i hi => ?_).circleIntegrable (by norm_num)
    apply continuousOn_const.mul
    apply ContinuousOn.mul _ (hd'.continuousOn.mono Metric.sphere_subset_closedBall)
    apply (continuousOn_id.sub continuousOn_const).inv₀
    intro z hz he
    have hzn : ‖z‖ = 3 := by simpa [Metric.mem_sphere] using hz
    change z - w i = 0 at he
    rw [sub_eq_zero.mp he] at hzn
    linarith [hwi i hi]
  have heInt : (∮ z in C(0,3), g z) =
      (2 * (Real.pi : ℂ) * Complex.I) * (Q 0 - ∑ i ∈ s, a i * Q (w i)) := by
    calc
      _ = ∮ z in C(0,3), d 0 z - ∑ i ∈ s, a i * d (w i) z := by
        apply circleIntegral.integral_congr (by norm_num)
        intro z hz
        have hzn : ‖z‖ = 3 := by simpa [Metric.mem_sphere] using hz
        have hz₀ : z ≠ 0 := by intro h; simp [h] at hzn
        have hneq (i : ℕ) (hi : i ∈ s) : z ≠ w i := by
          intro hh
          rw [hh] at hzn
          linarith [hwi i hi]
        have hinj : Set.InjOn w s := by
          intro i hi j hj hij
          exact node_injective n (Complex.ofReal_injective hij)
        have hk := kernel_decomposition s w z (n+1) (by simp [s]) hz₀ hinj hneq
        dsimp only [g, d]
        rw [hk, sub_zero, sub_mul, Finset.sum_mul]
        congr 1
        apply Finset.sum_congr rfl
        intro i hi
        rw [show a i = (Lagrange.basis s w i).eval 0 from complex_basis_weight n i hi, mul_assoc]
      _ = _ := by
        rw [circleIntegral.integral_sub (hcir 0 (by norm_num)) hcSum, hdci 0 (by norm_num),
          circleIntegral.integral_fun_sum (fun i hi => by
            exact (hcir (w i) (hwi i hi)).fun_continuousOn_mul continuousOn_const),
          mul_sub, Finset.mul_sum]
        congr 1
        apply Finset.sum_congr rfl
        intro i hi
        rw [circleIntegral.integral_const_mul, hdci _ (hwi i hi)]
        ring
  have hnorm (z : ℂ) (hz : z ∈ Metric.sphere 0 3) :
      ‖g z‖ ≤ B * (101/199 : ℝ)^(n+1) / 3 := by
    have hzn : ‖z‖ = 3 := by simpa [Metric.mem_sphere] using hz
    have hp (i : ℕ) (hi : i ∈ s) : ‖-w i / (z - w i)‖ ≤ (101/199 : ℝ) := by
      have hlower := norm_sub_norm_le z (w i)
      have hwi' := node_norm_bound n i hi
      have hdif : 0 < ‖z - w i‖ := by linarith
      rw [norm_div, norm_neg, div_le_iff₀ hdif]
      linarith
    have hprod : ‖∏ i ∈ s, -w i / (z - w i)‖ ≤ (101/199 : ℝ)^(n+1) := by
      rw [norm_prod]
      simpa only [Finset.prod_const, s, Finset.card_range] using (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) hp)
    dsimp only [g]
    rw [norm_mul, norm_mul, norm_inv, hzn]
    have hB' : 0 ≤ B := (norm_nonneg _).trans (hB z (by rw [hzn]; norm_num))
    calc
      _ ≤ ((3 : ℝ)⁻¹ * (101/199 : ℝ)^(n+1)) * B := by
        gcongr
        exact hB z (by rw [hzn]; norm_num)
      _ = _ := by ring
  have hb := circleIntegral.norm_two_pi_i_inv_smul_integral_le_of_norm_le_const
    (by norm_num : (0 : ℝ) ≤ 3) hnorm
  have hdenom : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
    simp [Real.pi_pos.ne']
  rw [heInt, smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hdenom, one_mul] at hb
  have hb' : ‖Q 0 - ∑ i ∈ s, a i * Q (w i)‖ ≤ B * (101/199 : ℝ)^(n+1) :=
    hb.trans_eq (by ring)
  have hre := (Complex.abs_re_le_norm (Q 0 - ∑ i ∈ s, a i * Q (w i))).trans hb'
  rw [Complex.sub_re, Complex.re_sum, abs_sub_comm] at hre
  apply le_trans _ hre
  apply le_of_eq
  congr 1
  congr 1
  unfold lagrangeEval
  apply Finset.sum_congr rfl
  intro i hi
  have hin : i ≤ n := by have := Finset.mem_range.mp hi; omega
  simp [a, w, node, Complex.mul_re, nodeCode_val hin]

end

end LocalField

