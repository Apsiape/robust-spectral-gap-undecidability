import RobustGap.MemTest
import RobustGap.C2
import RobustGap.Witness

/-!
# C3a: the paper's list `(D_j)`, its effective index, and Theorem A without `EffectiveIndex`

* `paperListClauses_proof`: the four list clauses of Theorem 2.1 hold for `paperList` (every
  `D_j` is Hermitian, rational, of norm `< 2r`, and every such table is listed), for
  `0 < r ≤ 1/2`. Surjectivity: a rational table with entries of modulus `< 1` has exact canonical
  coordinates at any common denominator `N` (`netRows_exact`), and `paperList` decodes `j` into
  coordinates with Mathlib's `Denumerable` bijection.
* `paperListEffective_proof`: `EffectiveIndex` holds for `paperList`: the index of the table with
  coordinates `(N, rows)` is `encode (N, rows)`, returned when the exact test `memTest` accepts
  (`paperIdx`, primitive recursive).
* `inseparabilityVia'_proof`, `inseparabilityThmA'_proof`: the inseparability step of Theorem A
  with hypotheses `SeedsTheorem` (for `D = paperList e r`) and `InterpreterSpec` only.
* `seedsInterfaceSatisfiable'_proof`: the witness of `RobustGap.Witness` with its list replaced by
  the paper's list `paperList we (1/16)`.
-/

open scoped Matrix.Norms.L2Operator ComplexOrder
open Matrix

namespace RobustGap

/-! ## Exact canonical coordinates of a rational table -/

section Exact

variable {ι : Type} [Fintype ι] [DecidableEq ι] {Dm : ℕ}

theorem int_of_den_dvd {q : ℚ} {N : ℕ} (h : q.den ∣ N) : ∃ m : ℤ, (N : ℝ) * (q : ℝ) = m := by
  obtain ⟨k, rfl⟩ := h
  refine ⟨k * q.num, ?_⟩
  have hq : (q : ℝ) * q.den = q.num := by exact_mod_cast Rat.mul_den_eq_num q
  push_cast
  linear_combination (k : ℝ) * hq

omit [DecidableEq ι] in
/-- A rational table has a common denominator `N > 0`. -/
theorem exists_common_den (X : Matrix ι ι ℂ) (hX : IsRationalTable X) :
    ∃ N : ℕ, 0 < N ∧ ∀ x y, (∃ m : ℤ, (N : ℝ) * (X x y).re = m) ∧
      (∃ m : ℤ, (N : ℝ) * (X x y).im = m) := by
  unfold IsRationalTable at hX
  choose a b hab using hX
  refine ⟨∏ p : ι × ι, ((a p.1 p.2).den * (b p.1 p.2).den),
    Finset.prod_pos fun p _ => Nat.mul_pos (a p.1 p.2).den_pos (b p.1 p.2).den_pos, fun x y => ?_⟩
  have hdvd : (a x y).den * (b x y).den ∣ ∏ p : ι × ι, ((a p.1 p.2).den * (b p.1 p.2).den) :=
    Finset.dvd_prod_of_mem (fun p : ι × ι => (a p.1 p.2).den * (b p.1 p.2).den)
      (Finset.mem_univ (x, y))
  have hre : (X x y).re = (a x y : ℝ) := by rw [hab]; simp
  have him : (X x y).im = (b x y : ℝ) := by rw [hab]; simp
  rw [hre, him]
  exact ⟨int_of_den_dvd (dvd_trans (dvd_mul_right _ _) hdvd),
    int_of_den_dvd (dvd_trans (dvd_mul_left _ _) hdvd)⟩

/-- At a scale `N` with `N t` an integer, the canonical coordinate of `t` is exact. -/
theorem coordOf_exact {N : ℕ} (hN : 0 < N) {t : ℝ} (ht : |t| < 1) {m : ℤ}
    (hm : (N : ℝ) * t = m) : (((coordOf N t : ℕ) : ℝ) - N) / N = t := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hlo : -(N : ℝ) < m := by rw [← hm]; nlinarith [abs_lt.mp ht]
  have hnn : 0 ≤ m + N := by
    have h1 : ((-(N : ℤ) : ℤ) : ℝ) < m := by push_cast; exact hlo
    have h2 : -(N : ℤ) < m := by exact_mod_cast h1
    omega
  have hcast : ((coordOf N t : ℕ) : ℤ) = m + N := by
    unfold coordOf
    rw [hm, Int.floor_intCast]
    exact Int.toNat_of_nonneg hnn
  have hreal : ((coordOf N t : ℕ) : ℝ) = (m : ℝ) + N := by
    have h := congrArg (Int.cast : ℤ → ℝ) hcast
    push_cast at h
    exact h
  rw [hreal, add_sub_cancel_right, ← hm]
  exact mul_div_cancel_left₀ t hNr.ne'

theorem coordVal_exact {N : ℕ} (hN : 0 < N) {z : ℂ} (hz : ‖z‖ < 1)
    (hre : ∃ m : ℤ, (N : ℝ) * z.re = m) (him : ∃ m : ℤ, (N : ℝ) * z.im = m) :
    coordVal N (coordOf N z.re, coordOf N z.im) = z := by
  obtain ⟨m1, hm1⟩ := hre
  obtain ⟨m2, hm2⟩ := him
  apply Complex.ext
  · exact coordOf_exact hN (lt_of_le_of_lt (Complex.abs_re_le_norm z) hz) hm1
  · exact coordOf_exact hN (lt_of_le_of_lt (Complex.abs_im_le_norm z) hz) hm2

/-- A Hermitian table of norm `< 1` whose entries are integral at scale `N` is exactly the table of
its canonical grid coordinates at scale `N`. -/
theorem netRows_exact (e : ι ≃ Fin Dm) (X : Matrix ι ι ℂ) (hX : X.IsHermitian) (hX1 : ‖X‖ < 1)
    {N : ℕ} (hN : 0 < N)
    (hint : ∀ x y, (∃ m : ℤ, (N : ℝ) * (X x y).re = m) ∧ (∃ m : ℤ, (N : ℝ) * (X x y).im = m)) :
    ratTable e N (netRows e X N) = X := by
  have hent : ∀ a b : ι, ‖X a b‖ < 1 := fun a b => lt_of_le_of_lt (entry_norm_le _ _ _) hX1
  ext x y
  simp only [ratTable, Matrix.of_apply, ratEntry]
  rcases lt_trichotomy (e x) (e y) with hlt | heq | hgt
  · rw [ite_eq_left hlt, netRows_getD, e.symm_apply_apply, e.symm_apply_apply]
    exact coordVal_exact hN (hent x y) (hint x y).1 (hint x y).2
  · have hxy : x = y := e.injective heq
    subst hxy
    rw [ite_eq_right (lt_irrefl _), ite_eq_left rfl, netRows_getD, e.symm_apply_apply]
    have him : (X x x).im = 0 := by
      have := hX.apply x x
      rw [← Complex.conj_eq_iff_im]; exact this
    obtain ⟨m, hm⟩ := (hint x x).1
    rw [coordOf_exact hN (lt_of_le_of_lt (Complex.abs_re_le_norm _) (hent x x)) hm]
    apply Complex.ext
    · simp
    · simp [him]
  · rw [ite_eq_right (lt_asymm hgt), ite_eq_right (ne_of_gt hgt), netRows_getD, e.symm_apply_apply,
      e.symm_apply_apply, coordVal_exact hN (hent y x) (hint y x).1 (hint y x).2]
    exact hX.apply x y

end Exact

/-! ## The paper's list: the four list clauses -/

section List

variable {q R d Dm : ℕ}

theorem paperList_encode (e : BoxCfg q R d ≃ Fin Dm) (r : ℚ) (N : ℕ)
    (rows : List (List (ℕ × ℕ))) :
    paperList e r (Encodable.encode (N, rows)) =
      if 0 < N ∧ ‖ratTable e N rows‖ < 2 * (r : ℝ) then ratTable e N rows else 0 := by
  simp only [paperList, Denumerable.ofNat_encode]

theorem paperList_mem (e : BoxCfg q R d ≃ Fin Dm) {r : ℚ} (hr : 0 < r) (j : ℕ) :
    (paperList e r j).IsHermitian ∧ IsRationalTable (paperList e r j) ∧
      ‖paperList e r j‖ < 2 * (r : ℝ) := by
  obtain ⟨⟨N, rows⟩, rfl⟩ : ∃ x : ℕ × List (List (ℕ × ℕ)), Encodable.encode x = j :=
    ⟨_, Denumerable.encode_ofNat j⟩
  rw [paperList_encode]
  split_ifs with h
  · exact ⟨ratTable_isHermitian e N rows, ratTable_isRational e N rows, h.2⟩
  · refine ⟨Matrix.isHermitian_zero, fun _ _ => ⟨0, 0, by simp⟩, ?_⟩
    have : (0 : ℝ) < r := by exact_mod_cast hr
    rw [norm_zero]
    linarith

theorem paperList_surj (e : BoxCfg q R d ≃ Fin Dm) {r : ℚ} (hr2 : r ≤ 1 / 2) (X : Table q R d)
    (hX : X.IsHermitian) (hrat : IsRationalTable X) (hn : ‖X‖ < 2 * (r : ℝ)) :
    ∃ j, paperList e r j = X := by
  have hr' : (r : ℝ) ≤ 1 / 2 := by
    have h : ((r : ℚ) : ℝ) ≤ ((1 / 2 : ℚ) : ℝ) := Rat.cast_le.mpr hr2
    have h2 : ((1 / 2 : ℚ) : ℝ) = 1 / 2 := by norm_num
    rwa [h2] at h
  have hX1 : ‖X‖ < 1 := by linarith
  obtain ⟨N, hN, hint⟩ := exists_common_den X hrat
  have hex := netRows_exact e X hX hX1 hN hint
  refine ⟨Encodable.encode (N, netRows e X N), ?_⟩
  rw [paperList_encode, hex, ite_eq_left ⟨hN, hn⟩]

/-- **The list clauses.** The paper's list meets the four list clauses of Theorem 2.1. -/
theorem paperListClauses_proof : PaperListClauses := fun _ _ _ _ e _ hr hr2 =>
  ⟨paperList_mem e hr, fun X hX hrat hn => paperList_surj e hr2 X hX hrat hn⟩

end List

/-! ## The paper's list: the effective index -/

section Index

/-- The index map of the paper's list: canonical coordinates `(N, rows)` go to the index
`encode (N, rows)` of the same table when the exact test accepts, and to `none` otherwise. -/
noncomputable def paperIdx (r : ℚ) (Dm N : ℕ) (rows : List (List (ℕ × ℕ))) : Option ℕ :=
  bif memTest r Dm N rows then some (Encodable.encode (N, rows)) else none

theorem paperIdx_primrec (r : ℚ) (Dm : ℕ) : Primrec₂ (paperIdx r Dm) := by
  have hm : Primrec fun x : ℕ × List (List (ℕ × ℕ)) => memTest r Dm x.1 x.2 := memTest_primrec r Dm
  have hs : Primrec fun x : ℕ × List (List (ℕ × ℕ)) => (some (Encodable.encode x) : Option ℕ) :=
    Primrec.option_some.comp Primrec.encode
  exact (Primrec.cond hm hs (Primrec.const none)).of_eq fun _ => rfl

theorem memTest_correct {ι : Type} [Fintype ι] [DecidableEq ι] {Dm : ℕ} (e : ι ≃ Fin Dm) {r : ℚ}
    (hr : 0 < r) {N : ℕ} (hN : 0 < N) (rows : List (List (ℕ × ℕ))) :
    memTest r Dm N rows = true ↔ ‖ratTable e N rows‖ < 2 * (r : ℝ) := by
  rw [memTest_iff hr hN, strictMembershipByMinors_proof ι Dm e r N rows hr]

/-- **The effective index.** `EffectiveIndex` holds for the paper's list. -/
theorem paperListEffective_proof : PaperListEffective := by
  intro q R d Dm e S hr hD
  refine ⟨paperIdx S.r Dm, (paperIdx_primrec S.r Dm).to_comp,
    fun N rows hN => ⟨fun j hj => ?_, fun hsmall => ?_⟩⟩
  · cases ht : memTest S.r Dm N rows
    · simp [paperIdx, ht] at hj
    · simp only [paperIdx, ht, Bool.cond_true, Option.some.injEq] at hj
      subst hj
      have hlt : ‖ratTable e N rows‖ < 2 * (S.r : ℝ) := (memTest_correct e hr hN rows).mp ht
      rw [hD, paperList_encode, ite_eq_left ⟨hN, hlt⟩]
  · have ht : memTest S.r Dm N rows = true := (memTest_correct e hr hN rows).mpr hsmall
    exact ⟨_, by rw [paperIdx, ht]; rfl⟩

end Index

/-! ## Theorem A's inseparability step without `EffectiveIndex` -/

/-- **C3a.** The inseparability step of Theorem A for any volume procedure, conditional only on
Theorem 2.1 for the paper's list and on the interpreter facts. -/
theorem inseparabilityVia'_proof : InseparabilityVia' := by
  intro q R d Dm ι _ _ Vol S e hD hS hI fam colIdx hcol hfam V hV hVr
  have hr : 0 < S.r := hS.2.2.2.1.1
  exact inseparabilityVia_proof q R d Dm ι Vol S e hS hI
    (paperListEffective_proof q R d Dm e S hr hD) fam colIdx hcol hfam V hV hVr

/-- **C3a, headline.** The inseparability step of Theorem A on open three-dimensional cubes,
conditional only on Theorem 2.1 for the paper's list and on the interpreter facts. -/
theorem inseparabilityThmA'_proof : InseparabilityThmA' := by
  intro q R Dm S e hD hS hI fam colIdx hcol hfam V hV hVr
  exact inseparabilityVia'_proof q R 3 Dm (fun L => Cfg q 3 L) (fun L h => volumeHam q R 3 L h) S e
    hD hS hI fam colIdx hcol hfam V hV hVr

/-! ## Non-vacuity of the new hypothesis set -/

namespace Witness

noncomputable section

/-- The witness seed data of `RobustGap.Witness` with the paper's list `D = paperList we (1/16)`. -/
def wS' : SeedData 1 1 3 where
  lam := 1
  A := 2
  C := 8
  r := 1 / 16
  T := wT
  D := paperList we (1 / 16)
  seed := wSeed
  halts := wHalts

theorem wcol_sub' (p j : ℕ) (V : WT) : wS'.col p j + V - wT p = V - wS'.D j := by
  simp only [SeedData.col, wS', Rat.cast_one, one_smul]
  abel

theorem wSeedsTheorem' : SeedsTheorem wVol wS' := by
  obtain ⟨hmem, hsurj⟩ :=
    paperListClauses_proof 1 1 3 1 we (1 / 16) (by norm_num) (by norm_num)
  unfold SeedsTheorem
  refine ⟨by norm_num [wS'], by norm_num [wS'], by norm_num [wS'],
    ⟨by norm_num [wS'], by norm_num [wS'], 1, 4, by norm_num [wS']⟩, ?_, hmem, hsurj, ?_⟩
  · intro p hp
    refine ⟨wscal_herm _, ?_⟩
    simp only [wS', Rat.cast_one, one_smul, wT, norm_wscal]
    have : (1 : ℝ) ≤ p := by exact_mod_cast hp
    rw [abs_of_pos (by positivity), div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  · intro p j V hp _ _ hVD
    have hA : ‖wS'.col p j + V - wT p‖ < tol 2 8 p := by rw [wcol_sub']; exact hVD
    constructor
    · intro hh
      have hg : wGood (wS'.col p j + V) := ⟨p, hp, hh, hA⟩
      have : (fun L => wVol L (wS'.col p j + V)) = gapM := funext fun L => by simp [wVol, hg]
      rw [this]; exact gapM_gapped
    · intro hh
      have hg : ¬ wGood (wS'.col p j + V) := by
        rintro ⟨p', hp', hh', hA'⟩
        have hne : p ≠ p' := fun h => hh (h ▸ hh')
        have htri : ‖wT p - wT p'‖ < tol 2 8 p + tol 2 8 p' := by
          calc ‖wT p - wT p'‖ = ‖(wS'.col p j + V - wT p') - (wS'.col p j + V - wT p)‖ := by
                congr 1; abel
            _ ≤ ‖wS'.col p j + V - wT p'‖ + ‖wS'.col p j + V - wT p‖ := norm_sub_le _ _
            _ < tol 2 8 p' + tol 2 8 p := add_lt_add hA' hA
            _ = tol 2 8 p + tol 2 8 p' := add_comm _ _
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact absurd (wT_sep hp hlt) (not_le.mpr htri)
        · have h := wT_sep hp' hgt
          rw [norm_sub_rev, add_comm] at h
          exact absurd h (not_le.mpr htri)
      have : (fun L => wVol L (wS'.col p j + V)) = glessM := funext fun L => by simp [wVol, hg]
      rw [this]; exact glessM_gapless

end

end Witness

open Witness in
/-- **Non-vacuity.** The hypotheses of `InseparabilityVia'` (the paper's list, Theorem 2.1 for it
with an explicit volume procedure, the interpreter facts, the family and pairing) hold at once. -/
theorem seedsInterfaceSatisfiable'_proof : SeedsInterfaceSatisfiable' := by
  unfold SeedsInterfaceSatisfiable'
  exact ⟨1, 1, 1, wVol, wS', we, fun n => wS'.col n.unpair.1 n.unpair.2, Nat.pair, rfl,
    wSeedsTheorem', ⟨wSeed_prime, wRuns⟩, Primrec₂.natPair.to_comp, fun p j _ => by simp⟩

end RobustGap
