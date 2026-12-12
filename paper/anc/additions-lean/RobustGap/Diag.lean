import RobustGap.Analysis
import RobustGap.Comp

/-!
# The diagonal algorithm of Section 9.2 and its three ingredients

* `diagBit`: the algorithm with a free code argument `d` (input `(d, k, i)`), and its
  computability (`computable_diagBit`);
* `exists_net_point`: every Hermitian `V` with `‖V‖ < 1` has a grid point at scale `N` whose
  rational table is entrywise `2/N`-close to `V` (the covering net);
* `growth`: `α β^U < 2^{U²}` for `U = α + β + 1` (the net count against `k log 2`).
-/

open scoped Matrix.Norms.L2Operator

namespace RobustGap

section Algorithm

variable (seed : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) (idx : ℕ → List (List (ℕ × ℕ)) → Option ℕ)
  (Sep : ℕ → Bool) (colIdx : ℕ → ℕ → ℕ) (K C A Dm : ℕ)

/-- The seeds `p_ℓ = p(d, U, v, ⌊ℓ/U⌋, ℓ mod U)`, `ℓ = 1, …, k`, with `U = ⌊√k⌋`, `v = k - U²`. -/
def seedList (d k : ℕ) : List ℕ :=
  (List.range k).map fun ℓ =>
    seed d (Nat.sqrt k) (k - Nat.sqrt k * Nat.sqrt k) ((ℓ + 1) / Nat.sqrt k) ((ℓ + 1) % Nat.sqrt k)

/-- The net scale `N = K C (1 + max_ℓ p_ℓ)^A` (`A = d_seed`, `C = C_seed`): mesh
`2 Dm²/N < min_ℓ δ_{p_ℓ}`. -/
def meshScale (ps : List ℕ) : ℕ := K * C * (1 + listMax ps) ^ A

/-- The canonical coordinates of the grid at scale `N` (coordinates in `[0, 2N]`). -/
def gridRows (N : ℕ) : List (List (List (ℕ × ℕ))) :=
  allLists (allLists (pairsUpTo (2 * N)) Dm) Dm

/-- The retained net points, as indices `j` of the list `(D_j)`. -/
def netIdx (N : ℕ) : List ℕ := ((gridRows Dm N).map (idx N)).reduceOption

/-- For each net point `D_j`, the predicted vector `(S(p_ℓ, j))_{ℓ=1}^k`. -/
def predicted (ps J : List ℕ) : List (List Bool) :=
  J.map fun j => ps.map fun p => Sep (colIdx p j)

/-- The position of `s` in `vecs` (with the `BEq` instance coming from `DecidableEq`). -/
def idxOfD (s : List Bool) (vecs : List (List Bool)) : ℕ := @List.idxOf _ instBEqOfDecidableEq s vecs

/-- The lexicographically first binary string of length `k` missing from `vecs`, if any. -/
def missing (k : ℕ) (vecs : List (List Bool)) : Option (List Bool) :=
  ((allLists [false, true] k).filter fun s => decide (vecs.length ≤ idxOfD s vecs)).head?

/-- The algorithm of Section 9.2 on input `(d, k, i)`: its output bit is `b_i` for the missing
string `b`; the interpreted program halts exactly when this bit is one. -/
def diagBit (d k i : ℕ) : Bool :=
  ((missing k (predicted Sep colIdx (seedList seed d k)
      (netIdx idx Dm (meshScale K C A (seedList seed d k))))).map fun b => b.getD (i - 1) false).getD
    false

theorem primrec_pow : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) := Primrec₂.unpaired'.1 Nat.Primrec.pow

theorem primrec_seedList
    (hseed : Primrec fun t : ℕ × ℕ × ℕ × ℕ × ℕ => seed t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2) :
    Primrec₂ (seedList seed) := by
  have hk : Primrec fun r : (ℕ × ℕ) × ℕ => r.1.2 := Primrec.snd.comp Primrec.fst
  have hU : Primrec fun r : (ℕ × ℕ) × ℕ => Nat.sqrt r.1.2 := Primrec.nat_sqrt.comp hk
  have hv : Primrec fun r : (ℕ × ℕ) × ℕ => r.1.2 - Nat.sqrt r.1.2 * Nat.sqrt r.1.2 :=
    Primrec.nat_sub.comp hk (Primrec.nat_mul.comp hU hU)
  have hl : Primrec fun r : (ℕ × ℕ) × ℕ => r.2 + 1 := Primrec.succ.comp Primrec.snd
  have hw : Primrec fun r : (ℕ × ℕ) × ℕ => (r.2 + 1) / Nat.sqrt r.1.2 := Primrec.nat_div.comp hl hU
  have hz : Primrec fun r : (ℕ × ℕ) × ℕ => (r.2 + 1) % Nat.sqrt r.1.2 := Primrec.nat_mod.comp hl hU
  have hbody : Primrec₂ fun (q : ℕ × ℕ) (ℓ : ℕ) =>
      seed q.1 (Nat.sqrt q.2) (q.2 - Nat.sqrt q.2 * Nat.sqrt q.2) ((ℓ + 1) / Nat.sqrt q.2)
        ((ℓ + 1) % Nat.sqrt q.2) :=
    hseed.comp ((Primrec.fst.comp Primrec.fst).pair (hU.pair (hv.pair (hw.pair hz))))
  exact Primrec.list_map (Primrec.list_range.comp Primrec.snd) hbody

theorem primrec_meshScale : Primrec (meshScale K C A) :=
  Primrec.nat_mul.comp (Primrec.const (K * C))
    (primrec_pow.comp (Primrec.nat_add.comp (Primrec.const 1) primrec_listMax) (Primrec.const A))

theorem primrec_gridRows : Primrec (gridRows Dm) :=
  primrec_allLists.comp
    (primrec_allLists.comp (primrec_pairsUpTo.comp (Primrec.nat_mul.comp (Primrec.const 2)
      Primrec.id)) (Primrec.const Dm)) (Primrec.const Dm)

theorem primrec_reduceOption {β : Type} [Primcodable β] :
    Primrec (List.reduceOption : List (Option β) → List β) :=
  Primrec.listFilterMap (f := id) (g := fun _ o => id o) Primrec.id
    (by exact Primrec.snd)

theorem computable_netIdx (hidx : Computable₂ idx) : Computable (netIdx idx Dm) :=
  primrec_reduceOption.to_comp.comp (computable_list_map (primrec_gridRows Dm).to_comp hidx)

theorem computable_predicted (hSep : Computable Sep) (hcol : Computable₂ colIdx) :
    Computable₂ (predicted Sep colIdx) := by
  refine computable_list_map (f := fun q : List ℕ × List ℕ => q.2)
    (g := fun q j => q.1.map fun p => Sep (colIdx p j)) Computable.snd ?_
  exact computable_list_map (f := fun r : (List ℕ × List ℕ) × ℕ => r.1.1)
    (g := fun r p => Sep (colIdx p r.2)) (Computable.fst.comp Computable.fst)
    (hSep.comp (hcol.comp Computable.snd (Computable.snd.comp Computable.fst)))

theorem primrec_missing : Primrec₂ missing := by
  have hle : Primrec fun q : ℕ × ℕ => decide (q.1 ≤ q.2) :=
    primrecRel_iff_primrec_decide.mp Primrec.nat_le
  have hdec : Primrec fun p : List Bool × List (List Bool) => decide (p.2.length ≤ idxOfD p.1 p.2) :=
    hle.comp ((Primrec.list_length.comp Primrec.snd).pair
      (Primrec.list_idxOf.comp Primrec.fst Primrec.snd))
  have hR : PrimrecRel fun (s : List Bool) (vecs : List (List Bool)) => vecs.length ≤ idxOfD s vecs :=
    primrecRel_iff_primrec_decide.mpr hdec
  have hF := PrimrecRel.listFilter hR
  exact Primrec.list_head?.comp
    (hF.comp (primrec_allLists.comp (Primrec.const [false, true]) Primrec.fst) Primrec.snd)

theorem computable_diagBit
    (hseed : Primrec fun t : ℕ × ℕ × ℕ × ℕ × ℕ => seed t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2)
    (hidx : Computable₂ idx) (hSep : Computable Sep) (hcol : Computable₂ colIdx) :
    Computable fun x : ℕ × ℕ × ℕ => diagBit seed idx Sep colIdx K C A Dm x.1 x.2.1 x.2.2 := by
  have hps : Computable fun x : ℕ × ℕ × ℕ => seedList seed x.1 x.2.1 :=
    ((primrec_seedList seed hseed).comp Primrec.fst (Primrec.fst.comp Primrec.snd)).to_comp
  have hN : Computable fun x : ℕ × ℕ × ℕ => meshScale K C A (seedList seed x.1 x.2.1) :=
    (primrec_meshScale K C A).to_comp.comp hps
  have hJ : Computable fun x : ℕ × ℕ × ℕ =>
      netIdx idx Dm (meshScale K C A (seedList seed x.1 x.2.1)) :=
    (computable_netIdx idx Dm hidx).comp hN
  have hvecs : Computable fun x : ℕ × ℕ × ℕ => predicted Sep colIdx (seedList seed x.1 x.2.1)
      (netIdx idx Dm (meshScale K C A (seedList seed x.1 x.2.1))) :=
    (computable_predicted Sep colIdx hSep hcol).comp hps hJ
  have hmiss := primrec_missing.to_comp.comp (Computable.fst.comp Computable.snd) hvecs
  have hget : Computable₂ fun (x : ℕ × ℕ × ℕ) (b : List Bool) => b.getD (x.2.2 - 1) false :=
    (Primrec.list_getD false).to_comp.comp Computable.snd
      ((Primrec.nat_sub.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
        (Primrec.const 1)).to_comp)
  exact Computable.option_getD (Computable.option_map hmiss hget) (Computable.const false)

end Algorithm

section Missing

theorem nodup_bools : ([false, true] : List Bool).Nodup := by decide

theorem mem_allLists_bool {k : ℕ} {s : List Bool} : s ∈ allLists [false, true] k ↔ s.length = k := by
  rw [mem_allLists]
  constructor
  · exact fun h => h.1
  · intro h; exact ⟨h, fun a _ => by cases a <;> simp⟩

/-- If fewer than `2^k` strings are predicted, a string is missing (Section 9.2). -/
theorem missing_isSome (k : ℕ) (vecs : List (List Bool)) (hlen : vecs.length < 2 ^ k) :
    ∃ b, missing k vecs = some b ∧ b.length = k ∧ b ∉ vecs := by
  classical
  unfold missing
  cases hb : ((allLists [false, true] k).filter fun s => decide (vecs.length ≤ idxOfD s vecs)).head?
    with
  | none =>
    exfalso
    rw [List.head?_eq_none_iff, List.filter_eq_nil_iff] at hb
    have hsub : (allLists [false, true] k).toFinset ⊆ vecs.toFinset := by
      intro s hs
      rw [List.mem_toFinset] at hs ⊢
      have := hb s hs
      simp only [decide_eq_true_eq, not_le] at this
      exact (@List.idxOf_lt_length_iff _ instBEqOfDecidableEq _ _ _).mp this
    have h1 := Finset.card_le_card hsub
    rw [List.toFinset_card_of_nodup (nodup_allLists nodup_bools k), length_allLists] at h1
    have h2 := List.toFinset_card_le vecs
    simp at h1
    omega
  | some b =>
    refine ⟨b, rfl, ?_⟩
    have hmem := List.mem_of_mem_head? hb
    rw [List.mem_filter] at hmem
    refine ⟨mem_allLists_bool.mp hmem.1, ?_⟩
    have := hmem.2
    simp only [decide_eq_true_eq] at this
    intro hbv
    have := (@List.idxOf_lt_length_iff _ instBEqOfDecidableEq _ _ _).mpr hbv
    simp only [idxOfD] at *
    omega

end Missing

section Net

variable {ι : Type} [Fintype ι] [DecidableEq ι] {Dm : ℕ}

/-- The canonical coordinate of a real number `t` with `|t| < 1` at scale `N`. -/
noncomputable def coordOf (N : ℕ) (t : ℝ) : ℕ := (⌊(N : ℝ) * t⌋ + N).toNat

theorem coordOf_spec {N : ℕ} (hN : 0 < N) {t : ℝ} (ht : |t| < 1) :
    coordOf N t ≤ 2 * N ∧ |((((coordOf N t : ℕ) : ℝ) - N) / N) - t| < 1 / N := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hlo : -(N : ℝ) < N * t := by
    have := neg_abs_le t
    nlinarith [abs_lt.mp ht]
  have hhi : (N : ℝ) * t < N := by nlinarith [abs_lt.mp ht]
  have hf1 : -(N : ℤ) ≤ ⌊(N : ℝ) * t⌋ := by
    rw [Int.le_floor]; push_cast; linarith
  have hf2 : ⌊(N : ℝ) * t⌋ < N := by
    rw [Int.floor_lt]; push_cast; linarith
  have hnn : 0 ≤ ⌊(N : ℝ) * t⌋ + N := by linarith
  have hcast : ((coordOf N t : ℕ) : ℤ) = ⌊(N : ℝ) * t⌋ + N := by
    unfold coordOf; exact Int.toNat_of_nonneg hnn
  refine ⟨?_, ?_⟩
  · have : ((coordOf N t : ℕ) : ℤ) ≤ 2 * N := by rw [hcast]; linarith
    exact_mod_cast this
  · have hreal : ((coordOf N t : ℕ) : ℝ) - N = (⌊(N : ℝ) * t⌋ : ℝ) := by
      have : ((coordOf N t : ℕ) : ℝ) = ((⌊(N : ℝ) * t⌋ + N : ℤ) : ℝ) := by
        rw [← hcast]; push_cast; rfl
      rw [this]; push_cast; ring
    rw [hreal]
    have h1 := Int.floor_le ((N : ℝ) * t)
    have h2 := Int.lt_floor_add_one ((N : ℝ) * t)
    have hNr' : (N : ℝ) ≠ 0 := ne_of_gt hNr
    have hdiff : ((N : ℝ) * t - (⌊(N : ℝ) * t⌋ : ℝ)) / N = t - (⌊(N : ℝ) * t⌋ : ℝ) / N := by
      rw [sub_div, mul_div_cancel_left₀ t hNr']
    rw [abs_sub_comm, ← hdiff, abs_of_nonneg (div_nonneg (by linarith) hNr.le),
      div_lt_div_iff₀ hNr hNr]
    nlinarith

/-- The canonical grid coordinates of `V` at scale `N`. -/
noncomputable def netRows (e : ι ≃ Fin Dm) (V : Matrix ι ι ℂ) (N : ℕ) : List (List (ℕ × ℕ)) :=
  List.ofFn fun i : Fin Dm => List.ofFn fun j : Fin Dm =>
    (coordOf N (V (e.symm i) (e.symm j)).re, coordOf N (V (e.symm i) (e.symm j)).im)

omit [Fintype ι] [DecidableEq ι] in
theorem netRows_getD (e : ι ≃ Fin Dm) (V : Matrix ι ι ℂ) (N : ℕ) (i j : Fin Dm) :
    ((netRows e V N).getD i []).getD j (N, N) =
      (coordOf N (V (e.symm i) (e.symm j)).re, coordOf N (V (e.symm i) (e.symm j)).im) := by
  simp [netRows, List.getD_eq_getElem?_getD]

theorem netRows_mem (e : ι ≃ Fin Dm) (V : Matrix ι ι ℂ) (hV1 : ‖V‖ < 1) (N : ℕ) (hN : 0 < N) :
    netRows e V N ∈ allLists (allLists (pairsUpTo (2 * N)) Dm) Dm := by
  rw [mem_allLists]
  refine ⟨by simp [netRows], fun row hrow => ?_⟩
  simp only [netRows, List.mem_ofFn] at hrow
  obtain ⟨i, rfl⟩ := hrow
  rw [mem_allLists]
  refine ⟨by simp, fun p hp => ?_⟩
  simp only [List.mem_ofFn] at hp
  obtain ⟨j, rfl⟩ := hp
  have hent : ‖V (e.symm i) (e.symm j)‖ < 1 := lt_of_le_of_lt (entry_norm_le _ _ _) hV1
  rw [mem_pairsUpTo]
  exact ⟨(coordOf_spec hN (lt_of_le_of_lt (Complex.abs_re_le_norm _) hent)).1,
    (coordOf_spec hN (lt_of_le_of_lt (Complex.abs_im_le_norm _) hent)).1⟩

theorem coordVal_close {N : ℕ} (hN : 0 < N) (z : ℂ) (hz : ‖z‖ < 1) :
    ‖coordVal N (coordOf N z.re, coordOf N z.im) - z‖ < 2 / N := by
  have h1 := (coordOf_spec hN (lt_of_le_of_lt (Complex.abs_re_le_norm z) hz)).2
  have h2 := (coordOf_spec hN (lt_of_le_of_lt (Complex.abs_im_le_norm z) hz)).2
  refine lt_of_le_of_lt (Complex.norm_le_abs_re_add_abs_im _) ?_
  simp only [coordVal, Complex.sub_re, Complex.sub_im]
  calc _ < 1 / (N : ℝ) + 1 / N := add_lt_add h1 h2
    _ = 2 / N := by ring

/-- The covering net: the grid point of a Hermitian `V` with `‖V‖ < 1` is entrywise `2/N`-close. -/
theorem netRows_close (e : ι ≃ Fin Dm) (V : Matrix ι ι ℂ) (hV : V.IsHermitian) (hV1 : ‖V‖ < 1)
    (N : ℕ) (hN : 0 < N) (x y : ι) :
    ‖(ratTable e N (netRows e V N) - V) x y‖ ≤ 2 / N := by
  have hent : ∀ a b : ι, ‖V a b‖ < 1 := fun a b => lt_of_le_of_lt (entry_norm_le _ _ _) hV1
  simp only [Matrix.sub_apply, ratTable, Matrix.of_apply, ratEntry]
  rcases lt_trichotomy (e x) (e y) with hlt | heq | hgt
  · rw [ite_eq_left hlt, netRows_getD, e.symm_apply_apply, e.symm_apply_apply]
    exact (coordVal_close hN _ (hent x y)).le
  · have hxy : x = y := e.injective heq
    subst hxy
    rw [ite_eq_right (lt_irrefl _), ite_eq_left rfl, netRows_getD, e.symm_apply_apply]
    have him : (V x x).im = 0 := by
      have := hV.apply x x
      rw [← Complex.conj_eq_iff_im]; exact this
    have hc := (coordOf_spec hN (lt_of_le_of_lt (Complex.abs_re_le_norm _) (hent x x))).2
    have : ((((((coordOf N (V x x).re : ℕ) : ℝ) - N) / N : ℝ) : ℂ) - V x x) =
        (((((coordOf N (V x x).re : ℕ) : ℝ) - N) / N - (V x x).re : ℝ) : ℂ) := by
      apply Complex.ext <;> simp [him]
    rw [this, Complex.norm_real, Real.norm_eq_abs]
    have hNr : (0 : ℝ) < N := by exact_mod_cast hN
    have : 1 / (N : ℝ) ≤ 2 / N := by gcongr; norm_num
    linarith
  · rw [ite_eq_right (lt_asymm hgt), ite_eq_right (ne_of_gt hgt), netRows_getD, e.symm_apply_apply,
      e.symm_apply_apply]
    have hconj : V x y = star (V y x) := (hV.apply x y).symm
    rw [hconj, ← star_sub, norm_star]
    exact (coordVal_close hN _ (hent y x)).le

/-- The operator-norm form of the covering net (`card ι = Dm`). -/
theorem netRows_norm (e : ι ≃ Fin Dm) (V : Matrix ι ι ℂ) (hV : V.IsHermitian) (hV1 : ‖V‖ < 1)
    (N : ℕ) (hN : 0 < N) :
    ‖ratTable e N (netRows e V N) - V‖ ≤ (Dm : ℝ) * Dm * (2 / N) := by
  have hcard : Fintype.card ι = Dm := by simpa using Fintype.card_congr e
  have := norm_le_of_entries _ _ (netRows_close e V hV hV1 N hN)
  rwa [hcard] at this

end Net

section Growth

/-- The net count loses against `2^k`: `α β^U < 2^{U·U}` for `U = α + β + 1`. -/
theorem growth (α β : ℕ) :
    α * β ^ (α + β + 1) < 2 ^ ((α + β + 1) * (α + β + 1)) := by
  set U := α + β + 1 with hU
  have hβ : β ^ U ≤ 2 ^ (β * U) := by
    rw [pow_mul]; exact Nat.pow_le_pow_left (Nat.lt_two_pow_self).le U
  have hα : α < 2 ^ α := Nat.lt_two_pow_self
  have hexp : α + β * U ≤ U * U := by
    have : 1 ≤ U := by omega
    nlinarith
  calc α * β ^ U ≤ α * 2 ^ (β * U) := Nat.mul_le_mul_left _ hβ
    _ < 2 ^ α * 2 ^ (β * U) := Nat.mul_lt_mul_of_pos_right hα (by positivity)
    _ = 2 ^ (α + β * U) := by rw [pow_add]
    _ ≤ 2 ^ (U * U) := Nat.pow_le_pow_right (by norm_num) hexp

end Growth

end RobustGap
