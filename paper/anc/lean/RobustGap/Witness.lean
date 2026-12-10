import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.NormNum.Prime
import RobustGap.Analysis

/-!
# Non-vacuity: the hypotheses of the conditional C2 theorem are jointly satisfiable

`seedsInterfaceSatisfiable_proof` exhibits data meeting `SeedsTheorem`, `InterpreterSpec`,
`EffectiveIndex` and the family/pairing hypotheses of `InseparabilityVia` at once:

* one-letter, side-one tables (`q = R = 1`, `d = 3`), so tables are `1 × 1` Hermitian matrices;
* `λ = 1`, `A = 2` (the paper's `d_seed`), `C = 8` (the paper's `C_seed`), `r = 1/16`, seed
  tables `T_p = 1/(p+1)`;
* `(D_j)` enumerates every rational table of norm `< 1/8` through canonical coordinates
  (`j = ⟨N, a⟩ ↦ (a - N)/N`), and `EffectiveIndex` is met by a primitive recursive index map;
* the seed `p(e,U,v,w,z) = 3^e 5^U 7^v 11^w 13^z`, read back by prime factorization, and the
  interpreter `run e = eval (ofNat Code e)` (Mathlib's universal partial recursive evaluator);
* the volume procedure `wVol` returns, for every `L`, a gapped diagonal matrix
  `diag(0, 1, …, 1)` when the table lies within `δ_p` of a halting seed table, and the gapless
  diagonal matrix `diag(i/(L+1))` otherwise. The seed tables are `δ`-separated, so the two cases
  never overlap.

The paper's own volume map cannot serve here: a witness with `Vol = volumeHam` would be the
undecidable-gap construction itself (Theorem 2.1). The volume procedure is therefore a parameter
of `InseparabilityVia`, and this witness shows that its hypotheses are consistent.
-/

open scoped Matrix.Norms.L2Operator
open Matrix

namespace RobustGap

namespace Witness

noncomputable section

/-! ## Scalar tables -/

/-- The tables of the witness: `1 × 1` matrices. -/
abbrev WT := Table 1 1 3

/-- The unique basis label. -/
def u0 : BoxCfg 1 1 3 := default

theorem bc_eq (x : BoxCfg 1 1 3) : x = u0 := Subsingleton.elim _ _

/-- The scalar table `x`. -/
def wscal (x : ℝ) : WT := Matrix.of fun _ _ => (x : ℂ)

theorem norm_eq_entry (A : WT) : ‖A‖ = ‖A u0 u0‖ := by
  refine le_antisymm ?_ (entry_norm_le A u0 u0)
  have h := norm_le_of_entries A ‖A u0 u0‖ (fun i j => by rw [bc_eq i, bc_eq j])
  simpa [Fintype.card_unique] using h

theorem norm_wscal (x : ℝ) : ‖wscal x‖ = |x| := by
  rw [norm_eq_entry]; simp [wscal]

theorem wscal_sub (x y : ℝ) : wscal x - wscal y = wscal (x - y) := by
  ext i j; simp [wscal]

theorem wscal_herm (x : ℝ) : (wscal x).IsHermitian :=
  Matrix.IsHermitian.ext fun i j => by simp [wscal]

/-! ## Diagonal volume matrices -/

/-- The diagonal matrix with real diagonal `f`. -/
def diagR {n : ℕ} (f : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℂ := Matrix.diagonal fun i => (f i : ℂ)

theorem eigs_diagR {n : ℕ} (f : Fin n → ℝ) : eigs (diagR f) = (List.ofFn f : Multiset ℝ) := by
  rw [eigs, diagR, charpoly_diagonal]
  have hprod : (∏ i, (Polynomial.X - Polynomial.C ((f i : ℂ)))) =
      ((Finset.univ.val.map fun i => (f i : ℂ)).map fun a => Polynomial.X - Polynomial.C a).prod := by
    rw [Finset.prod_eq_multiset_prod, Multiset.map_map]; rfl
  rw [hprod, Polynomial.roots_multiset_prod_X_sub_C, Multiset.map_map]
  simp [RCLike.re_to_complex]

theorem sortedEigs_diagR {n : ℕ} (f : Fin n → ℝ) (hf : Monotone f) :
    sortedEigs (diagR f) = List.ofFn f := by
  rw [sortedEigs, eigs_diagR, Multiset.coe_sort]
  exact List.mergeSort_eq_self (· ≤ ·) (List.pairwise_ofFn.mpr fun i j hij => hf hij.le)

theorem eigAt_diagR {n : ℕ} (f : Fin n → ℝ) (hf : Monotone f) (k : ℕ) (hk : k < n) :
    eigAt (diagR f) k = f ⟨k, hk⟩ := by
  rw [eigAt, sortedEigs_diagR f hf]
  simp [List.getD_eq_getElem?_getD, hk]

/-- `diag(0, 1, …, 1)`. -/
def gapF (L : ℕ) (i : Fin (L + 2)) : ℝ := if (i : ℕ) = 0 then 0 else 1

theorem gapF_mono (L : ℕ) : Monotone (gapF L) := by
  intro i j hij
  have hij' : (i : ℕ) ≤ j := hij
  unfold gapF
  by_cases hi : (i : ℕ) = 0
  · simp only [hi, ↓reduceIte]; split_ifs <;> norm_num
  · have hj : (j : ℕ) ≠ 0 := by omega
    simp [hi, hj]

def gapM (L : ℕ) : Matrix (Fin (L + 2)) (Fin (L + 2)) ℂ := diagR (gapF L)

theorem gapM_gapped : Gapped gapM := by
  refine ⟨1, one_pos, 0, fun L _ => ?_⟩
  have h0 : eigAt (gapM L) 0 = 0 := by
    rw [gapM, eigAt_diagR _ (gapF_mono L) 0 (by omega)]; simp [gapF]
  have h1 : eigAt (gapM L) 1 = 1 := by
    rw [gapM, eigAt_diagR _ (gapF_mono L) 1 (by omega)]; simp [gapF]
  refine ⟨?_, by rw [h0, h1]; norm_num⟩
  rw [h0, gapM, eigs_diagR, Multiset.coe_count, List.ofFn_succ, List.count_cons]
  have hrest : List.count (0 : ℝ) (List.ofFn fun i : Fin (L + 1) => gapF L i.succ) = 0 := by
    rw [List.count_eq_zero]
    intro hmem
    obtain ⟨i, hi⟩ := List.mem_ofFn.mp hmem
    simp [gapF] at hi
  rw [hrest]
  simp [gapF]

/-- `diag(i/(L+1))`. -/
def glessF (L : ℕ) (i : Fin (L + 2)) : ℝ := ((i : ℕ) : ℝ) / ((L : ℝ) + 1)

theorem glessF_mono (L : ℕ) : Monotone (glessF L) := by
  intro i j hij
  unfold glessF
  have : ((i : ℕ) : ℝ) ≤ ((j : ℕ) : ℝ) := by exact_mod_cast hij
  exact div_le_div_of_nonneg_right this (by positivity)

def glessM (L : ℕ) : Matrix (Fin (L + 2)) (Fin (L + 2)) ℂ := diagR (glessF L)

theorem glessM_gapless : Gapless glessM := by
  refine ⟨1, one_pos, fun ϑ hϑ => ?_⟩
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hϑ
  refine ⟨n, fun L hL x hx => ?_⟩
  have h0 : eigAt (glessM L) 0 = 0 := by
    rw [glessM, eigAt_diagR _ (glessF_mono L) 0 (by omega)]; simp [glessF]
  rw [h0] at hx
  obtain ⟨hx0, hx1⟩ := hx
  have hLpos : (0 : ℝ) < (L : ℝ) + 1 := by positivity
  obtain ⟨i, hi⟩ : ∃ i, i = ⌊x * ((L : ℝ) + 1)⌋₊ := ⟨_, rfl⟩
  have hiL : i < L + 2 := by
    have : i ≤ L + 1 := by
      rw [hi]; exact Nat.floor_le_of_le (by push_cast; nlinarith)
    omega
  have hmem : glessF L ⟨i, hiL⟩ ∈ specSet (glessM L) := by
    show glessF L ⟨i, hiL⟩ ∈ eigs (glessM L)
    rw [glessM, eigs_diagR, Multiset.mem_coe]
    exact List.mem_ofFn.mpr ⟨⟨i, hiL⟩, rfl⟩
  refine (Metric.infDist_le_dist_of_mem hmem).trans ?_
  have hfl1 : (i : ℝ) ≤ x * ((L : ℝ) + 1) := by rw [hi]; exact Nat.floor_le (mul_nonneg hx0 hLpos.le)
  have hfl2 : x * ((L : ℝ) + 1) < (i : ℝ) + 1 := by rw [hi]; exact Nat.lt_floor_add_one _
  have hLn : 1 / ((L : ℝ) + 1) ≤ 1 / ((n : ℝ) + 1) := by
    have : (n : ℝ) ≤ L := by exact_mod_cast hL
    exact one_div_le_one_div_of_le (by positivity) (by linarith)
  rw [Real.dist_eq, glessF, abs_le]
  have hlow : (i : ℝ) / ((L : ℝ) + 1) ≤ x := by rw [div_le_iff₀ hLpos]; linarith
  have hup : x < ((i : ℝ) + 1) / ((L : ℝ) + 1) := by rw [lt_div_iff₀ hLpos]; linarith
  have hsplit : ((i : ℝ) + 1) / ((L : ℝ) + 1) = (i : ℝ) / ((L : ℝ) + 1) + 1 / ((L : ℝ) + 1) := by
    ring
  constructor <;> linarith

/-! ## The seed encoding and the interpreter -/

/-- The five primes of the seed. -/
def wP : Fin 5 → ℕ := ![3, 5, 7, 11, 13]

/-- `p(e,U,v,w,z) = 3^e 5^U 7^v 11^w 13^z`. -/
def wSeed (e U v w z : ℕ) : ℕ := 1 * wP 0 ^ e * wP 1 ^ U * wP 2 ^ v * wP 3 ^ w * wP 4 ^ z

/-- The interpreter: Mathlib's universal evaluator of partial recursive codes. -/
def wRun (e : ℕ) : ℕ →. ℕ := Nat.Partrec.Code.eval (Denumerable.ofNat Nat.Partrec.Code e)

/-- The interpreter at seed `p`: read `e, U, v, w, z` from the exponents of `p` and run code `e`
on `(e, U² + v, wU + z)`. -/
def wHalts (p : ℕ) : Prop :=
  (wRun (p.factorization 3) (Nat.pair (p.factorization 3)
    (Nat.pair (p.factorization 5 ^ 2 + p.factorization 7)
      (p.factorization 11 * p.factorization 5 + p.factorization 13)))).Dom

theorem wSeed_factorization (e U v w z : ℕ) :
    (wSeed e U v w z).factorization 3 = e ∧ (wSeed e U v w z).factorization 5 = U ∧
      (wSeed e U v w z).factorization 7 = v ∧ (wSeed e U v w z).factorization 11 = w ∧
      (wSeed e U v w z).factorization 13 = z := by
  have p3 : Nat.Prime 3 := by norm_num
  have p5 : Nat.Prime 5 := by norm_num
  have p7 : Nat.Prime 7 := by norm_num
  have p11 : Nat.Prime 11 := by norm_num
  have p13 : Nat.Prime 13 := by norm_num
  simp [wSeed, wP, Nat.factorization_mul, Nat.factorization_pow, p3.factorization,
    p5.factorization, p7.factorization, p11.factorization, p13.factorization]

theorem wSeed_prime : IsPrimeExponentSeed wSeed := by
  refine ⟨1, wP, one_pos, ?_, ?_, fun e U v w z => rfl⟩
  · intro i; fin_cases i <;> norm_num [wP]
  · intro i j h; fin_cases i <;> fin_cases j <;> simp_all [wP]

theorem wRuns : InterpreterRuns wHalts wSeed := by
  refine ⟨wRun, fun f hf => ?_, fun e U v w z _ => ?_⟩
  · obtain ⟨c, hc⟩ := Nat.Partrec.Code.exists_code.mp hf
    refine ⟨Encodable.encode c, fun x => ?_⟩
    simp only [wRun, Denumerable.ofNat_encode, hc]
  · obtain ⟨h3, h5, h7, h11, h13⟩ := wSeed_factorization e U v w z
    simp only [wHalts, h3, h5, h7, h11, h13]

/-! ## The list `(D_j)` and its effective index -/

/-- Canonical coordinates `(N, a)` with `8 |a - N| < N`. -/
abbrev wOK (N a : ℕ) : Prop := 8 * (a - N) < N ∧ 8 * (N - a) < N

/-- The value `(a - N)/N` of canonical coordinates. -/
def wcoord (N a : ℕ) : ℝ := ((a : ℝ) - N) / N

theorem wOK_pos {N a : ℕ} (h : wOK N a) : 0 < N := by omega

theorem wOK_iff {N a : ℕ} (hN : 0 < N) : wOK N a ↔ |wcoord N a| < 1 / 8 := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  unfold wcoord
  rw [abs_div, abs_of_pos hNr, div_lt_iff₀ hNr, abs_lt]
  constructor
  · rintro ⟨h1, h2⟩
    rcases le_total a N with hle | hle
    · have h2' : (8 * ((N - a : ℕ) : ℝ)) < N := by exact_mod_cast h2
      rw [Nat.cast_sub hle] at h2'
      have : (a : ℝ) ≤ N := by exact_mod_cast hle
      constructor <;> linarith
    · have h1' : (8 * ((a - N : ℕ) : ℝ)) < N := by exact_mod_cast h1
      rw [Nat.cast_sub hle] at h1'
      have : (N : ℝ) ≤ a := by exact_mod_cast hle
      constructor <;> linarith
  · rintro ⟨h1, h2⟩
    rcases le_total a N with hle | hle
    · refine ⟨by rw [Nat.sub_eq_zero_of_le hle]; omega, ?_⟩
      have : (8 * ((N - a : ℕ) : ℝ)) < N := by rw [Nat.cast_sub hle]; linarith
      exact_mod_cast this
    · refine ⟨?_, by rw [Nat.sub_eq_zero_of_le hle]; omega⟩
      have : (8 * ((a - N : ℕ) : ℝ)) < N := by rw [Nat.cast_sub hle]; linarith
      exact_mod_cast this

/-- `D_j` for `j = ⟨N, a⟩`: the scalar table `(a - N)/N` when `8|a - N| < N`, else `0`. -/
def wD (j : ℕ) : WT := if wOK j.unpair.1 j.unpair.2 then wscal (wcoord j.unpair.1 j.unpair.2) else 0

theorem wD_cases (j : ℕ) :
    (wOK j.unpair.1 j.unpair.2 ∧ wD j = wscal (wcoord j.unpair.1 j.unpair.2)) ∨ wD j = 0 := by
  unfold wD
  by_cases h : wOK j.unpair.1 j.unpair.2
  · exact Or.inl ⟨h, by simp [h]⟩
  · exact Or.inr (by simp [h])

theorem wD_herm (j : ℕ) : (wD j).IsHermitian := by
  rcases wD_cases j with ⟨-, h⟩ | h <;> rw [h]
  · exact wscal_herm _
  · exact Matrix.isHermitian_zero

theorem wD_rat (j : ℕ) : IsRationalTable (wD j) := by
  rcases wD_cases j with ⟨-, h⟩ | h <;> rw [h] <;> intro x y
  · refine ⟨((j.unpair.2 : ℚ) - j.unpair.1) / j.unpair.1, 0, ?_⟩
    simp [wscal, wcoord]
  · exact ⟨0, 0, by simp⟩

theorem wD_norm (j : ℕ) : ‖wD j‖ < 1 / 8 := by
  rcases wD_cases j with ⟨hok, h⟩ | h <;> rw [h]
  · rw [norm_wscal]; exact (wOK_iff (wOK_pos hok)).mp hok
  · simp

theorem wD_surj (X : WT) (hX : X.IsHermitian) (hrat : IsRationalTable X) (hn : ‖X‖ < 1 / 8) :
    ∃ j, wD j = X := by
  obtain ⟨a', b', hab⟩ := hrat u0 u0
  have him : (X u0 u0).im = 0 := by
    have := hX.apply u0 u0
    rw [← Complex.conj_eq_iff_im]; exact this
  have hre : (X u0 u0).re = (a' : ℝ) := by rw [hab]; simp
  have hXeq : X = wscal (a' : ℝ) := by
    ext x y
    rw [bc_eq x, bc_eq y]
    apply Complex.ext
    · simp [wscal, hre]
    · simp [wscal, him]
  have hnorm' : |(a' : ℝ)| < 1 / 8 := by rw [hXeq, norm_wscal] at hn; exact hn
  obtain ⟨m, hm⟩ : ∃ m, m = a'.num := ⟨_, rfl⟩
  obtain ⟨n, hnd⟩ : ∃ n, n = a'.den := ⟨_, rfl⟩
  have hn0 : 0 < n := by rw [hnd]; exact a'.den_pos
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn0
  have hqa : (a' : ℝ) = (m : ℝ) / n := by
    have := congrArg (fun t : ℚ => (t : ℝ)) (Rat.num_div_den a')
    push_cast at this
    rw [hm, hnd]; exact this.symm
  rw [hqa, abs_div, abs_of_pos hnr, div_lt_iff₀ hnr, abs_lt] at hnorm'
  have hm1 : (8 * m : ℝ) < n := by linarith
  have hm2 : (-(8 * m) : ℝ) < n := by linarith
  have hm1' : 8 * m < (n : ℤ) := by exact_mod_cast hm1
  have hm2' : -(8 * m) < (n : ℤ) := by exact_mod_cast hm2
  have hmn : 0 ≤ m + n := by omega
  have hok : wOK n (m + n).toNat := by unfold wOK; omega
  have hcast : (((m + n).toNat : ℕ) : ℝ) = (m : ℝ) + n := by
    have h := congrArg (Int.cast : ℤ → ℝ) (Int.toNat_of_nonneg hmn)
    push_cast at h
    exact h
  refine ⟨Nat.pair n (m + n).toNat, ?_⟩
  rw [hXeq]
  unfold wD
  simp only [Nat.unpair_pair]
  rw [ite_eq_left hok]
  congr 1
  rw [wcoord, hqa, hcast]
  ring

/-- The base enumeration of the one-label box. -/
def we : BoxCfg 1 1 3 ≃ Fin 1 := Equiv.ofUnique _ _

/-- The canonical first coordinate read by `ratTable` from `rows`. -/
def wa (N : ℕ) (rows : List (List (ℕ × ℕ))) : ℕ := ((rows.getD 0 []).getD 0 (N, N)).1

theorem ratTable_we (N : ℕ) (rows : List (List (ℕ × ℕ))) :
    ratTable we N rows = wscal (wcoord N (wa N rows)) := by
  ext x y
  have hx : we x = 0 := Subsingleton.elim _ _
  have hy : we y = 0 := Subsingleton.elim _ _
  simp only [ratTable, Matrix.of_apply, ratEntry, hx, hy, wscal, wcoord, wa]
  simp

/-- The index map: canonical coordinates `(N, rows)` to `⟨N, a⟩` when `8|a - N| < N`. -/
def wIdx (N : ℕ) (rows : List (List (ℕ × ℕ))) : Option ℕ :=
  if wOK N (wa N rows) then some (Nat.pair N (wa N rows)) else none

theorem wIdx_computable : Computable₂ wIdx := by
  have hlt : Primrec fun q : ℕ × ℕ => decide (q.1 < q.2) :=
    primrecRel_iff_primrec_decide.mp Primrec.nat_lt
  have h1 : Primrec₂ fun (_ : ℕ) (rows : List (List (ℕ × ℕ))) => rows.getD 0 [] :=
    (Primrec.list_getD []).comp Primrec.snd (Primrec.const 0)
  have h2 : Primrec₂ fun (N : ℕ) (rows : List (List (ℕ × ℕ))) =>
      ((rows.getD 0 [])[0]?).getD (N, N) :=
    Primrec.option_getD.comp (Primrec.list_getElem?.comp h1 (Primrec.const 0))
      (Primrec.pair Primrec.fst Primrec.fst)
  have hwa : Primrec₂ wa :=
    (Primrec.fst.comp h2).of_eq fun p => by simp [wa, List.getD_eq_getElem?_getD]
  have hc : PrimrecPred fun p : ℕ × List (List (ℕ × ℕ)) => wOK p.1 (wa p.1 p.2) := by
    refine ⟨inferInstance, ?_⟩
    have h := Primrec.and.comp
      (hlt.comp ((Primrec.nat_mul.comp (Primrec.const 8) (Primrec.nat_sub.comp hwa Primrec.fst)).pair
        Primrec.fst))
      (hlt.comp ((Primrec.nat_mul.comp (Primrec.const 8) (Primrec.nat_sub.comp Primrec.fst hwa)).pair
        Primrec.fst))
    exact h.of_eq fun p => by simp [wOK]
  exact (Primrec.ite hc (Primrec.option_some.comp (Primrec₂.natPair.comp Primrec.fst hwa))
    (Primrec.const none)).to_comp

/-! ## The seed data and the volume procedure -/

/-- The seed tables `T_p = 1/(p+1)`. -/
def wT (p : ℕ) : WT := wscal (1 / ((p : ℝ) + 1))

/-- The witness seed data. -/
def wS : SeedData 1 1 3 where
  lam := 1
  A := 2
  C := 8
  r := 1 / 16
  T := wT
  D := wD
  seed := wSeed
  halts := wHalts

/-- Tables within `δ_p` of a halting seed table. -/
def wGood (A : WT) : Prop := ∃ p, 1 ≤ p ∧ wHalts p ∧ ‖A - wT p‖ < tol 2 8 p

open Classical in
/-- The witness volume procedure. -/
def wVol (L : ℕ) (A : WT) : Matrix (Fin (L + 2)) (Fin (L + 2)) ℂ :=
  if wGood A then gapM L else glessM L

theorem wT_sep {p p' : ℕ} (hp : 1 ≤ p) (hpp : p < p') :
    tol 2 8 p + tol 2 8 p' ≤ ‖wT p - wT p'‖ := by
  rw [wT, wT, wscal_sub, norm_wscal]
  unfold tol
  have ha : (1 : ℝ) ≤ p := by exact_mod_cast hp
  have hb : (p : ℝ) + 1 ≤ p' := by exact_mod_cast hpp
  push_cast
  have h1 : 1 / (8 * (1 + (p' : ℝ)) ^ 2) ≤ 1 / (8 * (1 + (p : ℝ)) ^ 2) := by
    apply one_div_le_one_div_of_le (by positivity); nlinarith
  have h2 : 1 / ((p' : ℝ) + 1) ≤ 1 / ((p : ℝ) + 2) :=
    one_div_le_one_div_of_le (by positivity) (by linarith)
  have hp1 : ((p : ℝ) + 1) ≠ 0 := by positivity
  have hp2 : ((p : ℝ) + 2) ≠ 0 := by positivity
  have h3 : 1 / ((p : ℝ) + 1) - 1 / ((p : ℝ) + 2) = 1 / (((p : ℝ) + 1) * ((p : ℝ) + 2)) := by
    field_simp
    ring
  have h4 : 2 * (1 / (8 * (1 + (p : ℝ)) ^ 2)) ≤ 1 / (((p : ℝ) + 1) * ((p : ℝ) + 2)) := by
    rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have hpos : 0 ≤ 1 / ((p : ℝ) + 1) - 1 / ((p' : ℝ) + 1) := by
    have := one_div_le_one_div_of_le (by positivity : (0 : ℝ) < p + 1)
      (by linarith : (p : ℝ) + 1 ≤ p' + 1)
    linarith
  rw [abs_of_nonneg hpos]
  linarith

theorem wcol_sub (p j : ℕ) (V : WT) : wS.col p j + V - wT p = V - wD j := by
  simp only [SeedData.col, wS, Rat.cast_one, one_smul]
  abel

theorem wSeedsTheorem : SeedsTheorem wVol wS := by
  unfold SeedsTheorem
  refine ⟨by norm_num [wS], by norm_num [wS], by norm_num [wS],
    ⟨by norm_num [wS], by norm_num [wS], 1, 4, by norm_num [wS]⟩, ?_, ?_, ?_, ?_⟩
  · intro p hp
    refine ⟨wscal_herm _, ?_⟩
    simp only [wS, Rat.cast_one, one_smul, wT, norm_wscal]
    have : (1 : ℝ) ≤ p := by exact_mod_cast hp
    rw [abs_of_pos (by positivity), div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  · intro j
    refine ⟨wD_herm j, wD_rat j, ?_⟩
    have h := wD_norm j
    show ‖wD j‖ < 2 * ((1 / 16 : ℚ) : ℝ)
    norm_num
    linarith
  · intro X hX hrat hnorm
    have hn : ‖X‖ < 1 / 8 := by
      have h : ‖X‖ < 2 * ((1 / 16 : ℚ) : ℝ) := hnorm
      norm_num at h
      linarith
    exact wD_surj X hX hrat hn
  · intro p j V hp _ _ hVD
    have hA : ‖wS.col p j + V - wT p‖ < tol 2 8 p := by rw [wcol_sub]; exact hVD
    constructor
    · intro hh
      have hg : wGood (wS.col p j + V) := ⟨p, hp, hh, hA⟩
      have : (fun L => wVol L (wS.col p j + V)) = gapM := funext fun L => by simp [wVol, hg]
      rw [this]; exact gapM_gapped
    · intro hh
      have hg : ¬ wGood (wS.col p j + V) := by
        rintro ⟨p', hp', hh', hA'⟩
        have hne : p ≠ p' := fun h => hh (h ▸ hh')
        have htri : ‖wT p - wT p'‖ < tol 2 8 p + tol 2 8 p' := by
          calc ‖wT p - wT p'‖ = ‖(wS.col p j + V - wT p') - (wS.col p j + V - wT p)‖ := by
                congr 1; abel
            _ ≤ ‖wS.col p j + V - wT p'‖ + ‖wS.col p j + V - wT p‖ := norm_sub_le _ _
            _ < tol 2 8 p' + tol 2 8 p := add_lt_add hA' hA
            _ = tol 2 8 p + tol 2 8 p' := add_comm _ _
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact absurd (wT_sep hp hlt) (not_le.mpr htri)
        · have h := wT_sep hp' hgt
          rw [norm_sub_rev, add_comm] at h
          exact absurd h (not_le.mpr htri)
      have : (fun L => wVol L (wS.col p j + V)) = glessM := funext fun L => by simp [wVol, hg]
      rw [this]; exact glessM_gapless

theorem wEffective : EffectiveIndex we wS := by
  refine ⟨wIdx, wIdx_computable, fun N rows hN => ⟨fun j hj => ?_, fun hsmall => ?_⟩⟩
  · by_cases h : wOK N (wa N rows)
    · rw [wIdx, ite_eq_left h, Option.some.injEq] at hj
      subst hj
      show wD (Nat.pair N (wa N rows)) = ratTable we N rows
      rw [ratTable_we]
      unfold wD
      simp only [Nat.unpair_pair]
      rw [ite_eq_left h]
    · rw [wIdx, ite_eq_right h] at hj
      exact absurd hj (by simp)
  · have hok : wOK N (wa N rows) := by
      rw [wOK_iff hN]
      have h : ‖ratTable we N rows‖ < 2 * ((1 / 16 : ℚ) : ℝ) := hsmall
      rw [ratTable_we, norm_wscal] at h
      norm_num at h
      linarith
    exact ⟨_, by rw [wIdx, ite_eq_left hok]⟩

/-- The full family: `h(⟨p, j⟩) = λT_p - D_j`. -/
def wfam (n : ℕ) : WT := wS.col n.unpair.1 n.unpair.2

end

end Witness

open Witness in
/-- **Non-vacuity.** The hypotheses of the conditional theorem `InseparabilityVia` are jointly
satisfiable. -/
theorem seedsInterfaceSatisfiable_proof : SeedsInterfaceSatisfiable := by
  unfold SeedsInterfaceSatisfiable
  exact ⟨1, 1, 1, wVol, wS, we, wfam, Nat.pair, wSeedsTheorem, ⟨wSeed_prime, wRuns⟩, wEffective,
    Primrec₂.natPair.to_comp, fun p j _ => by simp [wfam]⟩

end RobustGap
