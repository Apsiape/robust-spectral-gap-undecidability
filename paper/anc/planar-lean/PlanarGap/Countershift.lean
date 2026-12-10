import RobustGap.C3a
import PlanarGap.Definitions
import PlanarGap.Controller

/-! The effective choice of a countershift at the common radius (§9). -/
namespace PlanarGap
open RobustGap
open scoped Matrix.Norms.L2Operator

theorem residualDen_pos (C₀ scale c d p : ℕ) : 0 < residualDen C₀ scale c d p :=
  Nat.mul_pos (pow_pos (by decide) _) (pow_pos (sizeParam_pos C₀ p) _)

theorem residualDen_primrec (C₀ scale c d : ℕ) : Primrec (residualDen C₀ scale c d) :=
  Primrec.nat_mul.comp (Primrec.const _) (primrec_pow.comp (sizeParam_primrec C₀) (Primrec.const d))

private theorem precision_bound (n : ℕ) (h : 0 < n) :
    1 / (2 : ℝ) ^ (n + 16) < 1 / (n : ℝ) ∧ 1 / (2 : ℝ) ^ (n + 16) < 1 / 16 := by
  have hpow : n + 16 < 2 ^ (n + 16) := Nat.lt_two_pow_self
  have hn : (0 : ℝ) < n := by exact_mod_cast h
  have h₁ : (n : ℝ) < 2 ^ (n + 16) := by exact_mod_cast (show n < 2 ^ (n + 16) by omega)
  have h₂ : (16 : ℝ) < 2 ^ (n + 16) := by exact_mod_cast (show 16 < 2 ^ (n + 16) by omega)
  exact ⟨one_div_lt_one_div_of_lt hn h₁, one_div_lt_one_div_of_lt (by norm_num) h₂⟩

/-- Directly index a sufficiently precise term of the name in the paper's rational list.
The fixed choice of precision supplies both margins that the dovetail search tests. -/
theorem computableCountershift {q D : ℕ} (e : BoxCfg q 3 2 ≃ Fin D) (V : SquareTable q)
    (hV : HasTableName e V) (small : ‖V‖ < (radius : ℝ)) (C₀ scale c d : ℕ) :
    ∃ column : ℕ → ℕ, Computable column ∧
      ∀ p, ‖V - paperList e radius (column p)‖ < tolerance C₀ scale c d p := by
  obtain ⟨name, hn, approximation⟩ := hV
  let precision p := residualDen C₀ scale c d p + 16
  let column p := Encodable.encode (name (precision p))
  have hp : Primrec precision :=
    Primrec.nat_add.comp (residualDen_primrec C₀ scale c d) (Primrec.const 16)
  refine ⟨column, Primrec.encode.to_comp.comp (hn.comp hp.to_comp), fun p => ?_⟩
  obtain ⟨pos, close⟩ := approximation (precision p)
  obtain ⟨margin, ball⟩ := precision_bound _ (residualDen_pos C₀ scale c d p)
  let A := decodeTable e (name (precision p))
  have hA : ‖A‖ < 2 * (radius : ℝ) := by
    have tri := norm_add_le (A - V) V
    rw [sub_add_cancel] at tri
    change ‖A - V‖ ≤ _ at close
    norm_num [radius] at small ⊢
    linarith
  have listed : paperList e radius (column p) = A := by
    cases sh : name (precision p) with
    | mk N rows =>
      rw [sh] at pos
      have hA' : ‖ratTable e N rows‖ < 2 * (radius : ℝ) := by
        simpa only [A, decodeTable, sh] using hA
      simp only [column, A, decodeTable, sh]
      rw [paperList_encode, ite_eq_left ⟨pos, hA'⟩]
  rw [listed, ← norm_sub_rev]
  exact lt_of_le_of_lt close margin

end PlanarGap
