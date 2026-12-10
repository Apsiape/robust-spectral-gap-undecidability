import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import RobustGap.DefsC3a

/-!
# C3a: strict membership by exact principal minors (Section 9.1)

* `norm_lt_iff_posDef`: for Hermitian `X` and `t > 0`,
  `‖X‖ < t ↔ (t•1 - X).PosDef ∧ (t•1 + X).PosDef`, from the spectral theorem;
* `posDef_iff_leadingMinors` (Sylvester's criterion), by induction with the Schur
  complement of the last diagonal entry; Mathlib `56a0058` has neither name (only Sylvester's law
  of inertia elsewhere and the necessity direction `Matrix.PosDef.det_pos`);
* `ratMat_isHermitian`, `ratTable_isRational`: canonical-coordinate tables are rational Hermitian;
* `strictMembershipByMinors_proof`: `‖D‖ < 2r` iff the leading principal minors of `2rI ± D` are
  positive;
* `memTest` (in `RobustGap.MemTest`): the exact test. With `r = num/den` and `s = den·N`, the matrices
  `s(2rI ± D)` have Gaussian-integer entries; their leading principal minors are computed exactly
  by the Leibniz formula over a fixed list of permutations, in Gaussian integers written as
  differences of naturals (`GZ`), and the test asks that each be a positive real.
  `memTest_primrec`: it is primitive recursive in `(N, rows)`; `memTest_iff`: it is correct.
-/

open scoped Matrix.Norms.L2Operator ComplexOrder
open Matrix

namespace RobustGap

/-! ## The operator norm and positive definiteness -/

section NormPosDef

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem norm_lt_iff_abs_eigenvalues {X : Matrix ι ι ℂ} (hX : X.IsHermitian) {t : ℝ} (ht : 0 < t) :
    ‖X‖ < t ↔ ∀ i, |hX.eigenvalues i| < t := by
  have hU : (hX.eigenvectorUnitary : Matrix ι ι ℂ) ∈ unitary (Matrix ι ι ℂ) :=
    hX.eigenvectorUnitary.2
  have hU' : star (hX.eigenvectorUnitary : Matrix ι ι ℂ) ∈ unitary (Matrix ι ι ℂ) :=
    Unitary.star_mem hU
  conv_lhs => rw [hX.spectral_theorem, Unitary.conjStarAlgAut_apply]
  rw [CStarRing.norm_mul_mem_unitary _ hU', CStarRing.norm_mem_unitary_mul _ hU,
    l2_opNorm_diagonal, pi_norm_lt_iff ht]
  simp

/-- `t•1 + c X = U diag(t + c λ_i) U*` for the eigenvector unitary `U` of `X`. -/
theorem smul_one_add_eq_conj {X : Matrix ι ι ℂ} (hX : X.IsHermitian) (t c : ℝ) :
    (t : ℂ) • (1 : Matrix ι ι ℂ) + (c : ℂ) • X =
      (hX.eigenvectorUnitary : Matrix ι ι ℂ) *
        diagonal (fun i => ((t + c * hX.eigenvalues i : ℝ) : ℂ)) *
          star (hX.eigenvectorUnitary : Matrix ι ι ℂ) := by
  set U : Matrix ι ι ℂ := ↑hX.eigenvectorUnitary with hUdef
  have hUU : U * star U = 1 := Unitary.mul_star_self_of_mem hX.eigenvectorUnitary.2
  have hone : (t : ℂ) • (1 : Matrix ι ι ℂ) = U * ((t : ℂ) • 1) * star U := by
    rw [mul_smul_comm, mul_one, smul_mul_assoc, hUU]
  have hX' : (c : ℂ) • X = U * ((c : ℂ) • diagonal (RCLike.ofReal ∘ hX.eigenvalues)) * star U := by
    conv_lhs => rw [hX.spectral_theorem, Unitary.conjStarAlgAut_apply]
    rw [mul_smul_comm, smul_mul_assoc]
  rw [hone, hX', ← add_mul, ← mul_add]
  congr 2
  ext i j
  by_cases h : i = j
  · subst h; simp
  · simp [h, Matrix.one_apply_ne h]

theorem posDef_smul_one_add_iff {X : Matrix ι ι ℂ} (hX : X.IsHermitian) (t c : ℝ) :
    ((t : ℂ) • (1 : Matrix ι ι ℂ) + (c : ℂ) • X).PosDef ↔ ∀ i, 0 < t + c * hX.eigenvalues i := by
  rw [smul_one_add_eq_conj hX t c, IsUnit.posDef_star_right_conjugate_iff Unitary.isUnit_coe,
    posDef_diagonal_iff]
  simp only [Complex.zero_lt_real]

/-- **The operator norm by positive definiteness.** For Hermitian `X` and `t > 0`: `‖X‖ < t ↔ t•1 - X ≻ 0 ∧ t•1 + X ≻ 0`. -/
theorem norm_lt_iff_posDef {X : Matrix ι ι ℂ} (hX : X.IsHermitian) {t : ℝ} (ht : 0 < t) :
    ‖X‖ < t ↔ ((t : ℂ) • 1 - X).PosDef ∧ ((t : ℂ) • 1 + X).PosDef := by
  have hm : (t : ℂ) • (1 : Matrix ι ι ℂ) - X = (t : ℂ) • 1 + ((-1 : ℝ) : ℂ) • X := by
    simp [sub_eq_add_neg]
  have hp : (t : ℂ) • (1 : Matrix ι ι ℂ) + X = (t : ℂ) • 1 + ((1 : ℝ) : ℂ) • X := by simp
  rw [hm, hp, posDef_smul_one_add_iff hX, posDef_smul_one_add_iff hX,
    norm_lt_iff_abs_eigenvalues hX ht]
  simp only [abs_lt, neg_one_mul, one_mul]
  constructor
  · intro h; exact ⟨fun i => by linarith [(h i).2], fun i => by linarith [(h i).1]⟩
  · intro h i; exact ⟨by linarith [h.2 i], by linarith [h.1 i]⟩

end NormPosDef

/-! ## Sylvester's criterion -/

section Sylvester

theorem castLE_comp_castLE {k m n : ℕ} (h1 : k ≤ m) (h2 : m ≤ n) :
    (Fin.castLE h2 ∘ Fin.castLE h1 : Fin k → Fin n) = Fin.castLE (h1.trans h2) := by
  funext a; ext; simp

theorem pos_of_mul_pos_complex {a b : ℂ} (ha : 0 < a) (hab : 0 < a * b) : 0 < b :=
  pos_of_mul_pos_right hab ha.le

/-- **Sylvester's criterion, sufficiency.** A Hermitian matrix whose leading principal minors are all positive
is positive definite (induction on the size, Schur complement of the last diagonal entry). -/
theorem posDef_of_leadingMinors : ∀ (n : ℕ) (M : Matrix (Fin n) (Fin n) ℂ), M.IsHermitian →
    (∀ (k : ℕ) (hk : k ≤ n), 0 < (M.submatrix (Fin.castLE hk) (Fin.castLE hk)).det) → M.PosDef
  | 0, M, hH, _ => Matrix.PosDef.of_dotProduct_mulVec_pos hH fun x hx =>
      absurd (Subsingleton.elim x 0) hx
  | n + 1, M, hH, hmin => by
    set e : Fin n ⊕ Fin 1 ≃ Fin (n + 1) := finSumFinEquiv with he
    set M' : Matrix (Fin n ⊕ Fin 1) (Fin n ⊕ Fin 1) ℂ := M.submatrix e e with hM'
    have hH' : M'.IsHermitian := hH.submatrix e
    set A := M'.toBlocks₁₁ with hAdef
    set B := M'.toBlocks₁₂ with hBdef
    set D := M'.toBlocks₂₂ with hDdef
    have hle : n ≤ n + 1 := Nat.le_succ n
    have hAM : A = M.submatrix (Fin.castLE hle) (Fin.castLE hle) := by
      ext i j
      simp [hAdef, hM', toBlocks₁₁, he]
      rfl
    have hA : A.PosDef := by
      refine posDef_of_leadingMinors n A ?_ ?_
      · rw [hAM]; exact hH.submatrix _
      · intro k hk
        have := hmin k (hk.trans hle)
        rw [hAM, submatrix_submatrix, castLE_comp_castLE]
        exact this
    have hC : M'.toBlocks₂₁ = Bᴴ := by
      ext i j
      simp only [hBdef, toBlocks₂₁, toBlocks₁₂, conjTranspose_apply, of_apply]
      exact (hH'.apply (Sum.inr i) (Sum.inl j)).symm
    have hblocks : M' = fromBlocks A B Bᴴ D := by
      rw [← hC]; exact (fromBlocks_toBlocks M').symm
    have hinv : Invertible A := hA.isUnit.invertible
    have hdetM : 0 < M.det := by
      have := hmin (n + 1) le_rfl
      have hid : (Fin.castLE (le_refl (n + 1)) : Fin (n + 1) → Fin (n + 1)) = id := by
        funext a; ext; simp
      rwa [hid, submatrix_id_id] at this
    have hdetM' : M'.det = A.det * (D - Bᴴ * A⁻¹ * B).det := by
      rw [hblocks, det_fromBlocks₁₁, invOf_eq_nonsing_inv]
    have hdetM'' : M'.det = M.det := det_submatrix_equiv_self e M
    have hS : 0 < (D - Bᴴ * A⁻¹ * B).det :=
      pos_of_mul_pos_complex hA.det_pos (by rw [← hdetM', hdetM'']; exact hdetM)
    set S := D - Bᴴ * A⁻¹ * B with hSdef
    have hSdiag : S = diagonal (fun _ => S 0 0) := by
      ext i j
      rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
      simp
    have hSpos : S.PosSemidef := by
      rw [hSdiag]
      refine (Matrix.PosDef.diagonal fun _ => ?_).posSemidef
      rwa [det_unique] at hS
    have hM'psd : M'.PosSemidef := by
      rw [hblocks]; exact (Matrix.PosDef.fromBlocks₁₁ B D hA).mpr hSpos
    have hM'pd : M'.PosDef := by
      rw [hM'psd.posDef_iff_det_ne_zero, hdetM'']; exact hdetM.ne'
    have hback : M = M'.submatrix e.symm e.symm := by
      rw [hM', submatrix_submatrix]; simp
    rw [hback]
    exact hM'pd.submatrix e.symm.injective

/-- **Sylvester's criterion.** -/
theorem posDef_iff_leadingMinors (n : ℕ) (M : Matrix (Fin n) (Fin n) ℂ) :
    M.PosDef ↔ M.IsHermitian ∧
      ∀ (k : ℕ) (hk : k ≤ n), 0 < (M.submatrix (Fin.castLE hk) (Fin.castLE hk)).det := by
  refine ⟨fun hM => ⟨hM.isHermitian, fun k hk => ?_⟩, fun h => posDef_of_leadingMinors n M h.1 h.2⟩
  exact (hM.submatrix (Fin.castLE_injective hk)).det_pos

end Sylvester

/-! ## Canonical-coordinate tables are rational Hermitian -/

section Canonical

theorem ratMat_isHermitian (Dm N : ℕ) (rows : List (List (ℕ × ℕ))) :
    (ratMat Dm N rows).IsHermitian := by
  refine Matrix.IsHermitian.ext fun i j => ?_
  simp only [ratMat, of_apply, ratEntry]
  rcases lt_trichotomy i j with h | h | h
  · rw [ite_eq_right (not_lt.mpr h.le), ite_eq_right (Ne.symm (ne_of_lt h)), ite_eq_left h,
      star_star]
  · subst h
    rw [ite_eq_right (lt_irrefl _), ite_eq_left rfl]
    exact Complex.conj_ofReal _
  · rw [ite_eq_left h, ite_eq_right (not_lt.mpr h.le), ite_eq_right (ne_of_gt h)]

theorem ratTable_eq_submatrix {ι : Type} {Dm : ℕ} (e : ι ≃ Fin Dm) (N : ℕ)
    (rows : List (List (ℕ × ℕ))) : ratTable e N rows = (ratMat Dm N rows).submatrix e e := rfl

theorem ratTable_isHermitian {ι : Type} {Dm : ℕ} (e : ι ≃ Fin Dm) (N : ℕ)
    (rows : List (List (ℕ × ℕ))) : (ratTable e N rows).IsHermitian := by
  rw [ratTable_eq_submatrix]; exact (ratMat_isHermitian Dm N rows).submatrix e

theorem coordVal_rat (N : ℕ) (ab : ℕ × ℕ) :
    coordVal N ab = ((((ab.1 : ℚ) - N) / N : ℚ) : ℂ) + ((((ab.2 : ℚ) - N) / N : ℚ) : ℂ) * Complex.I := by
  apply Complex.ext <;> simp [coordVal]

theorem ratEntry_rat {Dm : ℕ} (N : ℕ) (rows : List (List (ℕ × ℕ))) (i j : Fin Dm) :
    ∃ a b : ℚ, ratEntry N rows i j = (a : ℂ) + (b : ℂ) * Complex.I := by
  unfold ratEntry
  split_ifs with h1 h2
  · exact ⟨_, _, coordVal_rat N _⟩
  · refine ⟨(((((rows.getD i []).getD i (N, N)).1 : ℚ) - N) / N), 0, ?_⟩
    apply Complex.ext <;> simp
  · refine ⟨((((rows.getD j []).getD i (N, N)).1 : ℚ) - N) / N,
      -(((((rows.getD j []).getD i (N, N)).2 : ℚ) - N) / N), ?_⟩
    apply Complex.ext <;> simp [coordVal]

theorem ratTable_isRational {ι : Type} {Dm : ℕ} (e : ι ≃ Fin Dm) (N : ℕ)
    (rows : List (List (ℕ × ℕ))) : IsRationalTable (ratTable e N rows) := fun x y => by
  obtain ⟨a, b, h⟩ := ratEntry_rat N rows (e x) (e y)
  exact ⟨a, b, by rw [ratTable, of_apply, h]⟩

end Canonical

/-! ## Strict membership by leading principal minors -/

section Minors

variable {ι : Type} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] [DecidableEq ι] in
theorem posDef_submatrix_equiv_iff {Dm : ℕ} (e : ι ≃ Fin Dm) (M : Matrix (Fin Dm) (Fin Dm) ℂ) :
    (M.submatrix e e).PosDef ↔ M.PosDef := by
  refine ⟨fun h => ?_, fun h => h.submatrix e.injective⟩
  have := h.submatrix e.symm.injective
  rwa [submatrix_submatrix, Equiv.self_comp_symm, submatrix_id_id] at this

omit [Fintype ι] in
theorem ratTable_shift_eq {Dm : ℕ} (e : ι ≃ Fin Dm) (N : ℕ) (rows : List (List (ℕ × ℕ)))
    (t c : ℂ) :
    t • (1 : Matrix ι ι ℂ) + c • ratTable e N rows =
      (t • (1 : Matrix (Fin Dm) (Fin Dm) ℂ) + c • ratMat Dm N rows).submatrix e e := by
  ext x y
  simp only [Matrix.add_apply, Matrix.smul_apply, submatrix_apply, ratTable, ratMat, of_apply,
    one_apply, EmbeddingLike.apply_eq_iff_eq]

/-- `‖D‖ < t` for a canonical-coordinate table, in terms of the matrix on the enumerated basis. -/
theorem ratTable_norm_lt_iff {Dm : ℕ} (e : ι ≃ Fin Dm) (N : ℕ) (rows : List (List (ℕ × ℕ)))
    {t : ℝ} (ht : 0 < t) :
    ‖ratTable e N rows‖ < t ↔
      ((t : ℂ) • (1 : Matrix (Fin Dm) (Fin Dm) ℂ) - ratMat Dm N rows).PosDef ∧
        ((t : ℂ) • (1 : Matrix (Fin Dm) (Fin Dm) ℂ) + ratMat Dm N rows).PosDef := by
  rw [norm_lt_iff_posDef (ratTable_isHermitian e N rows) ht]
  have h1 : (t : ℂ) • (1 : Matrix ι ι ℂ) - ratTable e N rows =
      ((t : ℂ) • (1 : Matrix (Fin Dm) (Fin Dm) ℂ) - ratMat Dm N rows).submatrix e e := by
    rw [sub_eq_add_neg, ← neg_one_smul ℂ (ratTable e N rows), ratTable_shift_eq, neg_one_smul,
      ← sub_eq_add_neg]
  have h2 := ratTable_shift_eq e N rows (t : ℂ) 1
  rw [one_smul, one_smul] at h2
  rw [h1, h2, posDef_submatrix_equiv_iff, posDef_submatrix_equiv_iff]

/-- **Section 9.1, strict membership by exact principal minors.** -/
theorem strictMembershipByMinors_proof : StrictMembershipByMinors := by
  intro ι _ _ Dm e r N rows hr
  have ht : (0 : ℝ) < 2 * (r : ℝ) := by have : (0 : ℝ) < r := by exact_mod_cast hr
                                        linarith
  rw [ratTable_norm_lt_iff e N rows ht, posDef_iff_leadingMinors, posDef_iff_leadingMinors]
  have hHm : ((((2 * (r : ℝ) : ℝ) : ℂ)) • (1 : Matrix (Fin Dm) (Fin Dm) ℂ) -
      ratMat Dm N rows).IsHermitian :=
    (isHermitian_one.smul (Complex.conj_ofReal _)).sub (ratMat_isHermitian Dm N rows)
  have hHp : ((((2 * (r : ℝ) : ℝ) : ℂ)) • (1 : Matrix (Fin Dm) (Fin Dm) ℂ) +
      ratMat Dm N rows).IsHermitian :=
    (isHermitian_one.smul (Complex.conj_ofReal _)).add (ratMat_isHermitian Dm N rows)
  constructor
  · rintro ⟨⟨-, h1⟩, ⟨-, h2⟩⟩ k hk; exact ⟨h1 k hk, h2 k hk⟩
  · intro h
    exact ⟨⟨hHm, fun k hk => (h k hk).1⟩, ⟨hHp, fun k hk => (h k hk).2⟩⟩

end Minors

end RobustGap
