import LocalField.Readout
import Mathlib.LinearAlgebra.Lagrange

open scoped BigOperators

namespace LocalField

open Polynomial

noncomputable section

def node (n i : ℕ) : ℝ := (nodeCode n i).val

theorem node_formula (n i : ℕ) : node n i = 1 + (i : ℝ) / (2*((n : ℝ)+1)) := by
  have he : 2*(n+1)-1+1 = 2*(n+1) := by omega
  have hcast : ((2*(n+1)-1 : ℕ) : ℝ) + 1 = 2*((n : ℝ)+1) := by exact_mod_cast he
  simp only [node, nodeCode, RatCode.val_add, RatCode.val_frac, RatCode.val_nat, Nat.cast_one]
  rw [hcast]

theorem node_injective (n : ℕ) : Function.Injective (node n) := by
  intro a b h
  rw [node_formula, node_formula, add_right_inj] at h
  have hd : (2*((n : ℝ)+1)) ≠ 0 := by positivity
  field_simp at h
  exact_mod_cast h

theorem lagrangeWeight_eq_basis (n i : ℕ) (hi : i ∈ Finset.range (n+1)) :
    (lagrangeWeight n i).val =
      (Lagrange.basis (Finset.range (n+1)) (node n) i).eval 0 := by
  rw [lagrangeWeight, RatCode.val_product, Lagrange.basis, Polynomial.eval_prod]
  rw [← Finset.prod_erase_mul _ _ hi]
  simp only [lagrangeFactor, Bool.cond_decide, ↓reduceIte, RatCode.val_nat, Nat.cast_one, mul_one]
  apply Finset.prod_congr rfl
  intro j hj
  have hji : i ≠ j := (Finset.mem_erase.mp hj).1.symm
  rw [ite_eq_right hji, Lagrange.basisDivisor]
  simp only [node, RatCode.val_mul, RatCode.val_inv, RatCode.val_sub,
    Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub, Polynomial.eval_X,
    zero_sub]
  rw [show (nodeCode n j).val - (nodeCode n i).val =
    -((nodeCode n i).val - (nodeCode n j).val) by ring, inv_neg]
  ring

theorem lagrangeEval_eq_interpolate (Q : ℂ → ℂ) (n : ℕ) :
    lagrangeEval Q n = (Lagrange.interpolate (Finset.range (n+1)) (node n)
      (fun i => (Q (node n i : ℂ)).re)).eval 0 := by
  unfold lagrangeEval
  rw [Lagrange.interpolate_apply, Polynomial.eval_finsetSum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [lagrangeWeight_eq_basis n i hi, Polynomial.eval_mul, Polynomial.eval_C]
  rw [node, nodeCode_val (by have := Finset.mem_range.mp hi; omega)]
  ring

theorem lagrangeRemainder_affine (x a B : ℝ) (hB : 0 ≤ B) (ha : |a| ≤ B*(3/5)) :
    LagrangeRemainder (fun z => (x : ℂ) + (a : ℂ)*z) B := by
  intro n
  rw [lagrangeEval_eq_interpolate]
  cases n with
  | zero =>
    norm_num [Lagrange.interpolate_singleton, node_formula] at *
    exact ha
  | succ n =>
    let P : ℝ[X] := C x + C a * X
    have hdeg : P.degree ≤ 1 := by
      apply (Polynomial.degree_add_le _ _).trans
      refine max_le ?_ ?_
      · exact (Polynomial.degree_C_le).trans (by norm_num)
      · exact (Polynomial.degree_mul_le _ _).trans (by
          rw [Polynomial.degree_X]
          simpa only [zero_add] using add_le_add_left (Polynomial.degree_C_le (a := a)) (1 : WithBot ℕ))
    have he := Lagrange.eq_interpolate_of_eval_eq (s := Finset.range (n+1+1))
      (node_injective (n+1)).injOn
      (hdeg.trans_lt (by
        rw [Finset.card_range]
        change ((1 : ℕ) : WithBot ℕ) < ((n+1+1 : ℕ) : WithBot ℕ)
        exact (WithBot.coe_lt_coe (a := (1 : ℕ)) (b := n+1+1)).mpr (by omega))) (f := P) (r := fun i =>
        ((x : ℂ) + (a : ℂ) * (node (n+1) i : ℂ)).re) (by
          intro i _
          simp [P])
    rw [← he]
    simp only [P, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_X,
      mul_zero, add_zero, Complex.ofReal_re,
      sub_self, abs_zero]
    positivity

end

end LocalField

