import Additions.Stations

open LocalField RobustGap Classical
open scoped Matrix.Norms.L2Operator
namespace Additions
noncomputable section

/-- Zero-based diagonal of the clean bidiagonal. At K=1 both endpoints coincide. -/
def couplingAt (K i : ℕ) : ℝ :=
  bond * (if i = 0 then 1/16 else 1) * (if i+1 = K then 1/16 else 1)

/-- Consecutive leading determinants of B*B - t²I. Before the first row
the previous determinant is zero and the empty determinant is one. -/
def minors (K : ℕ) (t : ℝ) : ℕ → ℝ × ℝ
  | 0 => (0,1)
  | i+1 =>
    let p := minors K t i
    let u := (couplingAt K i)^2
    (p.2, (u + (if i+1 < K then 1 else 0) - t^2) * p.2 - u * p.1)

/-- The spectral interface for the clean row. There is no effective data field.
The final equivalence is the leading-minor criterion for the shifted Gram matrix. -/
structure CleanSpectrum (δ : ℕ → ℝ) : Prop where
  empty : δ 0 = 0
  lower : ∀ K, 0 < K → endFactor * bond^K / 2 ≤ δ K
  upper : ∀ K, 0 < K → δ K ≤ endFactor * bond^K
  criterion : ∀ K, 0 < K → ∀ t : ℝ, 0 ≤ t →
    (t < δ K ↔ ∀ i < K, 0 < (minors K t (i+1)).2)

def diagCode (K i : ℕ) : RatCode :=
  ((RatCode.frac 7 249).mul (if i = 0 then RatCode.frac 1 15 else RatCode.nat 1)).mul
    (if i+1 = K then RatCode.frac 1 15 else RatCode.nat 1)

def minorStep (K : ℕ) (t : RatCode) (i : ℕ) (p : RatCode × RatCode) :=
  let u := (diagCode K i).mul (diagCode K i)
  let d := (u.add (if i+1 < K then RatCode.nat 1 else RatCode.nat 0)).sub (t.mul t)
  (p.2, (d.mul p.2).sub (u.mul p.1))

def minorCode (K : ℕ) (t : RatCode) : ℕ → RatCode × RatCode :=
  Nat.rec (RatCode.nat 0,RatCode.nat 1) (minorStep K t)

theorem diagCode_exact (K i : ℕ) : (diagCode K i).val = couplingAt K i := by
  unfold diagCode couplingAt
  split_ifs <;> norm_num [bond]

theorem minorCode_exact (K : ℕ) (t : RatCode) (n : ℕ) :
    ((minorCode K t n).1.val,(minorCode K t n).2.val) = minors K t.val n := by
  induction n with
  | zero => simp [minorCode,minors]
  | succ i ih =>
    rw [minors, ← ih]
    change ((minorStep K t i (minorCode K t i)).1.val,
      (minorStep K t i (minorCode K t i)).2.val) = _
    unfold minorStep
    split_ifs <;> simp [diagCode_exact, pow_two]

theorem primrec_diagCode : Primrec₂ diagCode :=
  RatCode.primrec_mul.comp
    (RatCode.primrec_mul.comp (Primrec.const _)
      (Primrec.ite (Primrec.eq.comp Primrec.snd (Primrec.const 0)) (Primrec.const _)
        (Primrec.const _)))
    (Primrec.ite (Primrec.eq.comp (Primrec.succ.comp Primrec.snd) Primrec.fst)
      (Primrec.const _) (Primrec.const _))

theorem primrec_minorCode :
    Primrec₂ fun (x : ℕ × RatCode) (i : ℕ) => minorCode x.1 x.2 i := by
  let Y := (ℕ × RatCode) × (ℕ × RatCode × RatCode)
  have hK : Primrec (fun x : Y => x.1.1) := Primrec.fst.comp Primrec.fst
  have ht : Primrec (fun x : Y => x.1.2) := Primrec.snd.comp Primrec.fst
  have hi : Primrec (fun x : Y => x.2.1) := Primrec.fst.comp Primrec.snd
  have hp : Primrec (fun x : Y => x.2.2) := Primrec.snd.comp Primrec.snd
  have hq := primrec_diagCode.comp hK hi
  have hu := RatCode.primrec_mul.comp hq hq
  have hd := RatCode.primrec_sub.comp (RatCode.primrec_add.comp hu
    (Primrec.ite (Primrec.nat_lt.comp (Primrec.succ.comp hi) hK)
      (Primrec.const (RatCode.nat 1)) (Primrec.const (RatCode.nat 0))))
    (RatCode.primrec_mul.comp ht ht)
  have hs : Primrec₂ fun (x : ℕ × RatCode) (s : ℕ × RatCode × RatCode) =>
      minorStep x.1 x.2 s.1 s.2 :=
    (Primrec.snd.comp hp).pair (RatCode.primrec_sub.comp
      (RatCode.primrec_mul.comp hd (Primrec.snd.comp hp))
      (RatCode.primrec_mul.comp hu (Primrec.fst.comp hp)))
  exact Primrec.nat_rec (Primrec.const _) hs

def below (K : ℕ) (t : RatCode) :=
  (t.lt (RatCode.nat 0) = true) ∨ (0 < K ∧
    ∀ i ∈ List.range K, (RatCode.nat 0).lt (minorCode K t (i+1)).2 = true)

theorem primrec_below : PrimrecRel below := by
  have h : PrimrecRel fun i (x : ℕ × RatCode) =>
      (RatCode.nat 0).lt (minorCode x.1 x.2 (i+1)).2 = true :=
    Primrec.eq.comp (RatCode.primrec_lt.comp (Primrec.const _)
      (Primrec.snd.comp (primrec_minorCode.comp Primrec.snd (Primrec.succ.comp Primrec.fst))))
      (Primrec.const true)
  exact PrimrecPred.or
    (Primrec.eq.comp (RatCode.primrec_lt.comp Primrec.snd (Primrec.const _)) (Primrec.const true))
    (PrimrecPred.and (Primrec.nat_lt.comp (Primrec.const 0) Primrec.fst)
      (h.forall_mem_list.comp (Primrec.list_range.comp Primrec.fst) Primrec.id))

theorem clean_bounds (δ : ℕ → ℝ) (H : CleanSpectrum δ) (K : ℕ) :
    0 ≤ δ K ∧ δ K ≤ endFactor*bond^K ∧ δ K ≤ 1 := by
  by_cases hk : K = 0
  · norm_num [hk,H.empty,endFactor]
  have hK := Nat.pos_of_ne_zero hk
  have hlo := H.lower K hK
  have hhi := H.upper K hK
  have hb : 0 ≤ bond := by norm_num [bond]
  have hf : 0 ≤ endFactor := by norm_num [endFactor]
  refine ⟨le_trans (by positivity) hlo,hhi,hhi.trans ?_⟩
  exact le_trans (mul_le_of_le_one_left (pow_nonneg hb _) (by norm_num [endFactor] : endFactor ≤ 1))
    (pow_le_one₀ hb (by norm_num [bond]))

theorem below_exact (δ : ℕ → ℝ) (H : CleanSpectrum δ) (K : ℕ) (t : RatCode) :
    below K t ↔ t.val < δ K := by
  unfold below
  simp only [RatCode.lt_true, RatCode.val_nat, Nat.cast_zero, List.mem_range]
  by_cases ht : t.val < 0
  · exact iff_of_true (Or.inl ht) (ht.trans_le (clean_bounds δ H K).1)
  rw [or_iff_right ht]
  by_cases hK : 0 < K
  · rw [and_iff_right hK, H.criterion K hK _ (le_of_not_gt ht)]
    simp only [← minorCode_exact]
  · simp [Nat.eq_zero_of_not_pos hK, H.empty, ht]

def splitOracle (n : ℕ) : Bool :=
  if below n.unpair.1 (priceCode (RatCode.nat 1) n.unpair.2) then false else true

theorem splitOracle_computable : Computable splitOracle :=
  (Primrec.ite (primrec_below.comp (Primrec.fst.comp Primrec.unpair)
    ((primrec_priceCode _).comp (Primrec.snd.comp Primrec.unpair)))
    (Primrec.const false) (Primrec.const true)).to_comp

theorem computable_splittings (δ : ℕ → ℝ) (H : CleanSpectrum δ) :
    ∃ w : ℕ → ℕ → RatCode, Computable₂ w ∧ ∀ K k, |(w K k).val - δ K| ≤ 1/2^k := by
  let one := RatCode.nat 1
  have hone : one.val = 1 := by simp [one]
  refine ⟨fun K k => approxRoot one splitOracle K (k+1),
    (computable_approxRoot _ _ splitOracle_computable).comp Computable.fst
      (Primrec.succ.to_comp.comp Computable.snd), fun K k => ?_⟩
  have ho (q : ℕ) : splitOracle (queryIndex K q) =
      if priceAt one.val q < δ K then false else true := by
    simp only [splitOracle,unpair_queryIndex,below_exact δ H, priceCode_val, one]
  have hb := clean_bounds δ H K
  have he := approxRoot_error one splitOracle K (δ K)
    (by rw [hone]; constructor <;> linarith)
    (fun q h => by rw [ho, ite_eq_right (not_lt.mpr h.le)])
    (fun q h => by rw [ho, ite_eq_left h]) (k+1)
  exact he.trans_eq (by rw [hone,pow_succ]; ring)

theorem splittingOfSpectrum (δ : ℕ → ℝ) (H : CleanSpectrum δ) : Splitting δ :=
  ⟨H.lower, fun K => (clean_bounds δ H K).2.1, fun K => (clean_bounds δ H K).1,
    computable_splittings δ H⟩

theorem spectral_radius_readout {d : ℕ} (A F : Table d 3 3) (P : Stencil A F)
    (B c : ℕ) (hB : 1 < B) (x ordinary : ℝ) (δ : ℕ → ℝ) (H : CleanSpectrum δ)
    (fixedSum : HasSum (fun K => (countAt B c K : ℝ) * δ K) ordinary)
    (sparseSum : HasSum (fun j => (optionalCount B c j : ℝ) * δ (lengthAt j)) (x-ordinary))
    (root : ∀ V : Field d 3, HermitianField V → InBall V radius →
      ∃ Q, PriceRoot A F V Q ∧ (Q 0).re = x) :
    ComputableFamily P.basis (orderedCube A F) ∧
    (∀ n, (orderedCube A F n).IsHermitian) ∧
    (⨆ n, ‖orderedCube A F n‖) ≤ 452000 ∧
    ∀ V : Field d 3, HermitianField V → InBall V (452000/2^64) →
      ¬ HasDecidableSeparator (GappedSet (orderedCube A F) V) (GaplessSet (orderedCube A F) V) :=
  radius_three_dimensional A F P B c x
    ⟨hB,δ,ordinary,splittingOfSpectrum δ H,fixedSum,sparseSum⟩ root

end
end Additions
