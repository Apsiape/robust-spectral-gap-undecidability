import RobustGap.Defs

/-!
# Analytic lemmas: entries versus the operator norm, the spectrum of `eigs`, disjoint promises
-/

open scoped Matrix.Norms.L2Operator
open Matrix

namespace RobustGap

section Norms

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- An entry is bounded by the operator norm. -/
theorem entry_norm_le (A : Matrix ι ι ℂ) (i j : ι) : ‖A i j‖ ≤ ‖A‖ := by
  set x : EuclideanSpace ℂ ι := PiLp.single 2 j (1 : ℂ) with hxdef
  have hx : ‖x‖ = 1 := by simp [x]
  have h1 : ‖toEuclideanCLM (n := ι) (𝕜 := ℂ) A x‖ ≤ ‖A‖ * ‖x‖ := by
    rw [Matrix.cstar_norm_def]; exact (toEuclideanCLM (n := ι) (𝕜 := ℂ) A).le_opNorm x
  have h2 : ‖(toEuclideanCLM (n := ι) (𝕜 := ℂ) A x).ofLp i‖ ≤
      ‖toEuclideanCLM (n := ι) (𝕜 := ℂ) A x‖ :=
    PiLp.norm_apply_le _ i
  have h3 : (toEuclideanCLM (n := ι) (𝕜 := ℂ) A x).ofLp i = A i j := by
    rw [ofLp_toEuclideanCLM]
    simp [x, mulVec, dotProduct]
  rw [h3] at h2
  rw [hx, mul_one] at h1
  exact h2.trans h1

/-- A matrix unit has operator norm at most the norm of its entry. -/
theorem single_norm_le (i j : ι) (c : ℂ) : ‖(Matrix.single i j c : Matrix ι ι ℂ)‖ ≤ ‖c‖ := by
  rw [Matrix.cstar_norm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) (fun x => ?_)
  have hv : (toEuclideanCLM (n := ι) (𝕜 := ℂ) (Matrix.single i j c) x) =
      PiLp.single 2 i (c * x.ofLp j) := by
    ext k
    rw [ofLp_toEuclideanCLM]
    by_cases hk : k = i
    · subst hk; simp [mulVec, dotProduct, Matrix.single_apply]
    · simp [mulVec, dotProduct, hk, Ne.symm hk]
  rw [hv, PiLp.norm_single, norm_mul]
  exact mul_le_mul_of_nonneg_left (PiLp.norm_apply_le x j) (norm_nonneg _)

/-- The operator norm is bounded by the sum of the entry norms. -/
theorem norm_le_sum_entries (A : Matrix ι ι ℂ) : ‖A‖ ≤ ∑ i, ∑ j, ‖A i j‖ := by
  conv_lhs => rw [Matrix.matrix_eq_sum_single A]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  exact single_norm_le i j (A i j)

/-- Entrywise bounds give an operator-norm bound. -/
theorem norm_le_of_entries (A : Matrix ι ι ℂ) (ε : ℝ) (h : ∀ i j, ‖A i j‖ ≤ ε) :
    ‖A‖ ≤ (Fintype.card ι : ℝ) * (Fintype.card ι : ℝ) * ε := by
  refine (norm_le_sum_entries A).trans ?_
  calc ∑ i, ∑ j, ‖A i j‖ ≤ ∑ _i : ι, ∑ _j : ι, ε :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => h i j
    _ = _ := by simp [Finset.sum_const, Finset.card_univ]; ring

end Norms

section Spectrum

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem eigs_eq_eigenvalues (A : Matrix ι ι ℂ) (hA : A.IsHermitian) :
    eigs A = Multiset.map hA.eigenvalues Finset.univ.val := by
  rw [eigs, hA.roots_charpoly_eq_eigenvalues, Multiset.map_map]
  congr 1

theorem sortedEigs_pairwise (A : Matrix ι ι ℂ) : (sortedEigs A).Pairwise (· ≤ ·) :=
  Multiset.pairwise_sort _ _

theorem mem_sortedEigs {A : Matrix ι ι ℂ} {x : ℝ} : x ∈ sortedEigs A ↔ x ∈ eigs A :=
  Multiset.mem_sort _

/-- Every eigenvalue other than `E_0` (read as a list entry beyond the first) is at least `E_1`. -/
theorem eq_eigAt_zero_or_le {A : Matrix ι ι ℂ} {x : ℝ} (hx : x ∈ eigs A) :
    x = eigAt A 0 ∨ eigAt A 1 ≤ x := by
  rw [← mem_sortedEigs] at hx
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
  rcases Nat.eq_zero_or_pos i with h0 | hpos
  · subst h0; left; simp [eigAt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
  · right
    have h1 : 1 < (sortedEigs A).length := lt_of_le_of_lt hpos hi
    have hpw := List.pairwise_iff_getElem.mp (sortedEigs_pairwise A)
    have hE1 : eigAt A 1 = (sortedEigs A)[1] := by
      simp [eigAt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1]
    rw [hE1]
    rcases Nat.lt_or_ge 1 i with hlt | hge
    · exact hpw 1 i h1 hi hlt
    · have : i = 1 := by omega
      subst this; exact le_rfl

end Spectrum

/-- Section 2: the gapped and gapless promises are disjoint. -/
theorem promises_disjoint {ι : ℕ → Type} [∀ L, Fintype (ι L)] [∀ L, DecidableEq (ι L)]
    (H : ∀ L, Matrix (ι L) (ι L) ℂ) (hg : Gapped H) : ¬ Gapless H := by
  rintro ⟨c, hc, hgl⟩
  obtain ⟨γ, hγ, L₁, hL₁⟩ := hg
  set t : ℝ := min γ c / 2 with ht
  have htpos : 0 < t := by have := lt_min hγ hc; positivity
  have htγ : t ≤ γ / 2 := by have := min_le_left γ c; rw [ht]; linarith
  have htc : t ≤ c := by have := min_le_right γ c; rw [ht]; linarith [hc]
  obtain ⟨L₂, hL₂⟩ := hgl (t / 2) (by positivity)
  set L := max L₁ L₂
  obtain ⟨hcount, hgap⟩ := hL₁ L (le_max_left _ _)
  set E0 := eigAt (H L) 0
  have hmem : E0 ∈ eigs (H L) := by
    by_contra hn; rw [Multiset.count_eq_zero.mpr hn] at hcount; exact absurd hcount (by norm_num)
  have hwin : E0 + t ∈ Set.Icc E0 (E0 + c) := ⟨by linarith, by linarith⟩
  have hdist := hL₂ L (le_max_right _ _) (E0 + t) hwin
  have hlow : t ≤ Metric.infDist (E0 + t) (specSet (H L)) := by
    rw [Metric.le_infDist ⟨E0, hmem⟩]
    intro x hx
    rcases eq_eigAt_zero_or_le (A := H L) hx with h | h
    · rw [h, Real.dist_eq]; simp [E0, abs_of_pos htpos]
    · rw [Real.dist_eq, abs_sub_comm]
      have : t ≤ x - (E0 + t) := by
        have := hgap; simp only [E0] at *; linarith
      exact this.trans (le_abs_self _)
  linarith

end RobustGap
