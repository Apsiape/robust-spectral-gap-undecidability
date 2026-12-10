import RobustGap.Analysis

/-!
# C1: Proposition 11.1 (uniform-label obstruction)

The proof follows the paper with one simplification of the search: instead of approximating `h(n)`
until strict membership in one covering ball is certified, we read the entries at one fixed
precision `k₀`. Equal dyadic readings force `‖h(n) - h(m)‖ < r`, hence equal labels; a bounded
family has finitely many readings, so the label is a hard-coded function on a finite list. As in
the paper, the finite list need not be effectively discoverable from the hypotheses.
-/

open scoped Matrix.Norms.L2Operator

namespace RobustGap

instance : Fintype SpecLabel :=
  ⟨{.gapped, .gapless, .neither}, by intro x; cases x <;> simp⟩

section Core

variable {ι : Type} [Fintype ι] [DecidableEq ι] {D : ℕ}

omit [Fintype ι] [DecidableEq ι] in
/-- Two dyadic readings at precision `k` that agree force the entries to be `4/2^k` close. -/
theorem entry_close_of_key_eq (e : ι ≃ Fin D) (h : ℕ → Matrix ι ι ℂ)
    (a : ℕ → ℕ → (Fin D → Fin D → ℤ × ℤ))
    (hap : ∀ (n k : ℕ) (i j : Fin D),
      |(h n (e.symm i) (e.symm j)).re - ((a n k i j).1 : ℝ) / 2 ^ k| ≤ 1 / 2 ^ k ∧
      |(h n (e.symm i) (e.symm j)).im - ((a n k i j).2 : ℝ) / 2 ^ k| ≤ 1 / 2 ^ k)
    (k n m : ℕ) (hkey : a n k = a m k) (x y : ι) :
    ‖(h n - h m) x y‖ ≤ 4 / 2 ^ k := by
  have hx : e.symm (e x) = x := e.symm_apply_apply x
  have hy : e.symm (e y) = y := e.symm_apply_apply y
  obtain ⟨hn1, hn2⟩ := hap n k (e x) (e y)
  obtain ⟨hm1, hm2⟩ := hap m k (e x) (e y)
  rw [hx, hy] at hn1 hn2 hm1 hm2
  rw [hkey] at hn1 hn2
  have hre : |((h n - h m) x y).re| ≤ 2 / 2 ^ k := by
    rw [Matrix.sub_apply, Complex.sub_re]
    calc |(h n x y).re - (h m x y).re|
        = |((h n x y).re - ((a m k (e x) (e y)).1 : ℝ) / 2 ^ k) -
            ((h m x y).re - ((a m k (e x) (e y)).1 : ℝ) / 2 ^ k)| := by ring_nf
      _ ≤ |(h n x y).re - ((a m k (e x) (e y)).1 : ℝ) / 2 ^ k| +
            |(h m x y).re - ((a m k (e x) (e y)).1 : ℝ) / 2 ^ k| := abs_sub _ _
      _ ≤ 1 / 2 ^ k + 1 / 2 ^ k := add_le_add hn1 hm1
      _ = 2 / 2 ^ k := by ring
  have him : |((h n - h m) x y).im| ≤ 2 / 2 ^ k := by
    rw [Matrix.sub_apply, Complex.sub_im]
    calc |(h n x y).im - (h m x y).im|
        = |((h n x y).im - ((a m k (e x) (e y)).2 : ℝ) / 2 ^ k) -
            ((h m x y).im - ((a m k (e x) (e y)).2 : ℝ) / 2 ^ k)| := by ring_nf
      _ ≤ |(h n x y).im - ((a m k (e x) (e y)).2 : ℝ) / 2 ^ k| +
            |(h m x y).im - ((a m k (e x) (e y)).2 : ℝ) / 2 ^ k| := abs_sub _ _
      _ ≤ 1 / 2 ^ k + 1 / 2 ^ k := add_le_add hn2 hm2
      _ = 2 / 2 ^ k := by ring
  calc ‖(h n - h m) x y‖ ≤ |((h n - h m) x y).re| + |((h n - h m) x y).im| :=
        Complex.norm_le_abs_re_add_abs_im _
    _ ≤ 2 / 2 ^ k + 2 / 2 ^ k := add_le_add hre him
    _ = 4 / 2 ^ k := by ring

/-- A dyadic reading of a bounded entry is bounded. -/
theorem key_bound (B : ℝ) (z : ℂ) (hz : ‖z‖ ≤ B) (k : ℕ) (t : ℤ)
    (ht : |z.re - (t : ℝ) / 2 ^ k| ≤ 1 / 2 ^ k ∨ |z.im - (t : ℝ) / 2 ^ k| ≤ 1 / 2 ^ k) :
    |t| ≤ ⌈(2 : ℝ) ^ k * (B + 1)⌉ := by
  have h2k : (0 : ℝ) < 2 ^ k := by positivity
  have hre : |z.re| ≤ B := (Complex.abs_re_le_norm z).trans hz
  have him : |z.im| ≤ B := (Complex.abs_im_le_norm z).trans hz
  have hinv : 1 / (2 : ℝ) ^ k ≤ 1 := by
    rw [div_le_one h2k]; exact one_le_pow₀ (by norm_num)
  have hq : |(t : ℝ) / 2 ^ k| ≤ B + 1 := by
    rcases ht with ht | ht
    · have := abs_sub_abs_le_abs_sub ((t : ℝ) / 2 ^ k) z.re
      rw [abs_sub_comm] at this; linarith
    · have := abs_sub_abs_le_abs_sub ((t : ℝ) / 2 ^ k) z.im
      rw [abs_sub_comm] at this; linarith
  have : ((|t| : ℤ) : ℝ) ≤ 2 ^ k * (B + 1) := by
    rw [abs_div, abs_of_pos h2k, div_le_iff₀ h2k] at hq
    rw [Int.cast_abs]; linarith
  have hc := Int.le_ceil ((2 : ℝ) ^ k * (B + 1))
  exact_mod_cast this.trans hc

/-- The core of Proposition 11.1: a predicate that is constant at some positive scale along a
computable bounded family is decidable. -/
theorem computablePred_of_locallyConstant (e : ι ≃ Fin D) (h : ℕ → Matrix ι ι ℂ)
    (hc : ComputableFamily e h) (hb : ∃ B : ℝ, ∀ n, ‖h n‖ ≤ B) (P : ℕ → Prop) (ρ : ℝ)
    (hρ : 0 < ρ) (hP : ∀ n m, ‖h n - h m‖ < ρ → (P n ↔ P m)) : ComputablePred P := by
  classical
  obtain ⟨a, ha, hap⟩ := hc
  obtain ⟨B, hB⟩ := hb
  set K : ℝ := (Fintype.card ι : ℝ) * (Fintype.card ι : ℝ) * 4 with hK
  have hK0 : 0 ≤ K := by positivity
  obtain ⟨k0, hk0⟩ : ∃ k0 : ℕ, K / 2 ^ k0 < ρ := by
    obtain ⟨k0, hk⟩ := pow_unbounded_of_one_lt (K / ρ) (by norm_num : (1 : ℝ) < 2)
    refine ⟨k0, ?_⟩
    rw [div_lt_iff₀ (by positivity)]
    rw [div_lt_iff₀ hρ] at hk
    linarith [mul_comm ρ ((2 : ℝ) ^ k0)]
  let key : ℕ → (Fin D → Fin D → ℤ × ℤ) := fun n => a n k0
  have hclose : ∀ n m, key n = key m → ‖h n - h m‖ < ρ := by
    intro n m hnm
    have hent := entry_close_of_key_eq e h a hap k0 n m hnm
    refine lt_of_le_of_lt (norm_le_of_entries _ _ hent) ?_
    have : (Fintype.card ι : ℝ) * (Fintype.card ι : ℝ) * (4 / 2 ^ k0) = K / 2 ^ k0 := by
      rw [hK]; ring
    rw [this]; exact hk0
  set M : ℤ := ⌈(2 : ℝ) ^ k0 * (B + 1)⌉
  have hS : (Set.univ.pi fun (_ : Fin D) => Set.univ.pi fun (_ : Fin D) =>
      (Set.Icc (-M) M ×ˢ Set.Icc (-M) M)).Finite :=
    Set.Finite.pi (fun _ => Set.Finite.pi (fun _ => (Set.finite_Icc _ _).prod (Set.finite_Icc _ _)))
  have hfin : (Set.range key).Finite := by
    refine hS.subset ?_
    rintro _ ⟨n, rfl⟩
    simp only [Set.mem_pi, Set.mem_univ, true_implies, Set.mem_prod, Set.mem_Icc]
    intro i j
    have hent : ‖h n (e.symm i) (e.symm j)‖ ≤ B := (entry_norm_le _ _ _).trans (hB n)
    have h1 := key_bound B _ hent k0 _ (Or.inl (hap n k0 i j).1)
    have h2 := key_bound B _ hent k0 _ (Or.inr (hap n k0 i j).2)
    exact ⟨abs_le.mp h1, abs_le.mp h2⟩
  let T : List (Fin D → Fin D → ℤ × ℤ) :=
    (hfin.toFinset.filter (fun g => ∃ m, key m = g ∧ P m)).toList
  have hiff : ∀ n, P n ↔ key n ∈ T := by
    intro n
    simp only [T, Finset.mem_toList, Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_range]
    constructor
    · intro hn; exact ⟨⟨n, rfl⟩, n, rfl, hn⟩
    · rintro ⟨_, m, hm, hPm⟩
      exact (hP m n (hclose m n hm)).mp hPm
  rw [ComputablePred.computable_iff]
  have hkey : Computable key := ha.comp Computable.id (Computable.const k0)
  have hlt : Primrec fun p : ℕ × ℕ => decide (p.1 < p.2) :=
    (primrecRel_iff_primrec_decide).mp Primrec.nat_lt
  refine ⟨fun n => decide (List.idxOf (key n) T < T.length), ?_, ?_⟩
  · exact hlt.to_comp.comp (((Primrec.list_idxOf₁ T).to_comp.comp hkey).pair (Computable.const _))
  · funext n
    simp [hiff n, List.idxOf_lt_length_iff]

end Core

/-- **Proposition 11.1**, main statement. -/
theorem propUniform_proof : PropUniform := by
  intro ι _ _ D e W h Λ _ label hW hc hb hr c
  obtain ⟨r, hr0, hrl⟩ := hr
  refine computablePred_of_locallyConstant e h hc hb _ r hr0 (fun n m hnm => ?_)
  have hV : label (h n + (h m - h n)) = label (h n) :=
    hrl n (h m - h n) (W.sub_mem (hW m).1 (hW n).1) ((hW m).2.sub (hW n).2)
      (by rw [norm_sub_rev]; exact hnm)
  rw [add_sub_cancel] at hV
  rw [hV]

/-- Gapped and gapless are exclusive on open cubes. -/
theorem not_gaplessOnCubes {q R d : ℕ} {h : Table q R d} (hg : GappedOnCubes q R d h) :
    ¬ GaplessOnCubes q R d h :=
  promises_disjoint _ hg

/-- **Proposition 11.1(a).** -/
theorem propUniform_a_proof : PropUniform_a := by
  intro q R d Dm e h hH hc hb hsep r hr
  by_contra hcon
  push Not at hcon
  have hpred : ComputablePred fun n => specLabel q R d (h n) = .gapped :=
    propUniform_proof (BoxCfg q R d) Dm e ⊤ h SpecLabel (specLabel q R d)
      (fun n => ⟨Submodule.mem_top, hH n⟩) hc hb
      ⟨r, hr, fun n V _ hV hVr => hcon n V hV hVr⟩ .gapped
  obtain ⟨f, hf, hfp⟩ := ComputablePred.computable_iff.mp hpred
  apply hsep
  refine ⟨f, hf, fun n hn => ?_, fun n hn => ?_⟩
  · have hn' : GappedOnCubes q R d (h n) := by simpa [gappedSet] using hn
    have : specLabel q R d (h n) = .gapped := by simp [specLabel, hn']
    have := congrFun hfp n
    simp_all
  · have hn' : GaplessOnCubes q R d (h n) := by simpa [gaplessSet] using hn
    have hng : ¬ GappedOnCubes q R d (h n) := fun hg => not_gaplessOnCubes hg hn'
    have hlab : specLabel q R d (h n) ≠ .gapped := by simp [specLabel, hng, hn']
    have := congrFun hfp n
    by_contra hfn
    have hfn' : f n = true := by simpa using hfn
    have : specLabel q R d (h n) = .gapped := by simp_all
    exact hlab this

/-- **Proposition 11.1(b).** -/
theorem propUniform_b_proof : PropUniform_b := by
  intro q R d Dm e h r hH hc hb hA O hne hO hopen
  rintro ⟨G₀, hG₀⟩
  obtain ⟨V₀, hV₀⟩ := hne
  obtain ⟨ρ, hρ, hball⟩ := hopen V₀ hV₀
  have hloc : ∀ n m, ‖h n - h m‖ < ρ → (n ∈ gappedSet h V₀ ↔ m ∈ gappedSet h V₀) := by
    intro n m hnm
    have hV' : V₀ + (h m - h n) ∈ O := by
      refine hball _ ((hO V₀ hV₀).1.add ((hH m).sub (hH n))) ?_
      rw [add_sub_cancel_left, norm_sub_rev]; exact hnm
    have hEq : gappedSet h (V₀ + (h m - h n)) = gappedSet h V₀ := by
      rw [hG₀ _ hV', hG₀ _ hV₀]
    have hsum : h n + (V₀ + (h m - h n)) = h m + V₀ := by abel
    calc n ∈ gappedSet h V₀ ↔ n ∈ gappedSet h (V₀ + (h m - h n)) := by rw [hEq]
      _ ↔ m ∈ gappedSet h V₀ := by
        show GappedOnCubes q R d (h n + (V₀ + (h m - h n))) ↔ GappedOnCubes q R d (h m + V₀)
        rw [hsum]
  have hpred := computablePred_of_locallyConstant e h hc hb _ ρ hρ hloc
  obtain ⟨f, hf, hfp⟩ := ComputablePred.computable_iff.mp hpred
  apply hA V₀ (hO V₀ hV₀).1 (hO V₀ hV₀).2
  refine ⟨f, hf, fun n hn => ?_, fun n hn => ?_⟩
  · have := congrFun hfp n
    exact (this ▸ hn : f n = true)
  · have hng : n ∉ gappedSet h V₀ := fun hg => not_gaplessOnCubes hg hn
    have := congrFun hfp n
    cases hfn : f n
    · rfl
    · exfalso; apply hng
      have h' : f n = true := hfn
      exact this ▸ h'

end RobustGap
