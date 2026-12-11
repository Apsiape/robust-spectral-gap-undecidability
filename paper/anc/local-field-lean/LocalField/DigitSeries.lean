import LocalField.Decoder

open scoped BigOperators

namespace LocalField

noncomputable section

/-- Energy through the already decoded optional stations, with the ordinary sum included. -/
def prefixEnergy (H : ℕ → Prop) (ordinary : ℝ) (δ : ℕ → ℝ) (n : ℕ) : ℝ :=
  ordinary + ∑ i ∈ Finset.range n, if bits H i then δ i else 0

def optionalApprox (a : ℕ → ℕ → RatCode) (k : ℕ) (l : List Bool) : RatCode :=
  RatCode.fold RatCode.add (RatCode.nat 0)
    (fun i => bif l[i]?.getD false then a i k else RatCode.nat 0) l.length

theorem computable_optionalApprox (a : ℕ → ℕ → RatCode) (ha : Computable₂ a) :
    Computable₂ (optionalApprox a) := by
  have hb : Computable₂ fun (kl : ℕ × List Bool) (i : ℕ) =>
      bif kl.2[i]?.getD false then a i kl.1 else RatCode.nat 0 := by
    have hget := Computable.list_getElem?.comp
      (Computable.snd.comp (Computable.fst : Computable (Prod.fst :
        (ℕ × List Bool) × ℕ → ℕ × List Bool))) Computable.snd
    have hdefault : Primrec (fun x : Option Bool => x.getD false) := by
      exact Primrec.option_getD.comp Primrec.id (Primrec.const false)
    exact Computable.cond (hdefault.to_comp.comp hget)
      (ha.comp Computable.snd (Computable.fst.comp Computable.fst)) (Computable.const _)
  exact RatCode.computable_fold _ _ RatCode.primrec_add.to_comp _ hb _
    (Computable.list_length.comp Computable.snd)

theorem bitPrefix_length (H : ℕ → Prop) (n : ℕ) : (bitPrefix H n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [bitPrefix, ih]

theorem get_bitPrefix (H : ℕ → Prop) {i n : ℕ} (hi : i < n) :
    (bitPrefix H n)[i]? = some (bits H i) := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [bitPrefix, List.getElem?_append]
    by_cases h : i < n
    · simpa [bitPrefix_length, h] using ih h
    · have hn : i = n := by omega
      subst i
      simp [bitPrefix_length]

theorem optionalApprox_error (H : ℕ → Prop) (δ : ℕ → ℝ)
    (a : ℕ → ℕ → RatCode) (ha : ∀ i k, |(a i k).val - δ i| ≤ 1/2^k)
    (n k : ℕ) :
    |(optionalApprox a k (bitPrefix H n)).val -
      ∑ i ∈ Finset.range n, if bits H i then δ i else 0| ≤ (n : ℝ) / 2^k := by
  unfold optionalApprox
  rw [RatCode.val_sum, bitPrefix_length, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ i ∈ Finset.range n, (1 : ℝ)/2^k := by
      refine Finset.sum_le_sum fun i hi => ?_
      rw [get_bitPrefix H (Finset.mem_range.mp hi)]
      cases bits H i with
      | false => simp
      | true => simpa using ha i k
    _ = _ := by simp [div_eq_mul_inv]

def calibrationDepth (p n : ℕ) : ℕ := p + (n+2)

def seriesCut (a : ℕ → RatCode) (w : ℕ → ℕ → RatCode)
    (p : ℕ → ℕ) (l : List Bool) : RatCode :=
  let n := l.length
  let k := calibrationDepth (p n) n
  ((a k).add (optionalApprox w k l)).add ((w n k).mul (RatCode.frac 1 1))

theorem computable_seriesCut (a : ℕ → RatCode) (w : ℕ → ℕ → RatCode) (p : ℕ → ℕ)
    (ha : Computable a) (hw : Computable₂ w) (hp : Computable p) :
    Computable (seriesCut a w p) := by
  let hn : Computable (List.length : List Bool → ℕ) := Computable.list_length
  have hk : Computable (fun l : List Bool => calibrationDepth (p l.length) l.length) :=
    Primrec.nat_add.to_comp.comp (hp.comp hn)
      (Primrec.nat_add.to_comp.comp hn (Computable.const 2))
  exact RatCode.primrec_add.to_comp.comp
    (RatCode.primrec_add.to_comp.comp (ha.comp hk)
      ((computable_optionalApprox w hw).comp hk Computable.id))
    (RatCode.primrec_mul.to_comp.comp (hw.comp hn hk) (Computable.const _))

theorem seriesCut_error (H : ℕ → Prop) (ordinary : ℝ) (δ : ℕ → ℝ)
    (a : ℕ → RatCode) (w : ℕ → ℕ → RatCode) (p : ℕ → ℕ)
    (ha : ∀ k, |(a k).val - ordinary| ≤ 1/2^k)
    (hw : ∀ i k, |(w i k).val - δ i| ≤ 1/2^k) (n : ℕ) :
    |(seriesCut a w p (bitPrefix H n)).val - (prefixEnergy H ordinary δ n + δ n/2)| ≤
      1/2^p n := by
  let k := calibrationDepth (p n) n
  have ha' := ha k
  have hw' := hw n k
  have hs := optionalApprox_error H δ w hw n k
  have hcast : ((n+2 : ℕ) : ℝ) ≤ 2^(n+2) := by
    exact_mod_cast (Nat.lt_two_pow_self (n := n+2)).le
  have hh := abs_le.mp ha'
  have hh' := abs_le.mp hw'
  have hhs := abs_le.mp hs
  have hsum :
      |(seriesCut a w p (bitPrefix H n)).val - (prefixEnergy H ordinary δ n + δ n/2)| ≤
        ((n : ℝ)+2)/2^k := by
    unfold prefixEnergy
    simp only [seriesCut, bitPrefix_length, RatCode.val_add, RatCode.val_mul, RatCode.val_frac,
      Nat.cast_one, show (1 : ℝ)+1 = 2 by norm_num, mul_one_div]
    change |(a k).val + (optionalApprox w k (bitPrefix H n)).val + (w n k).val/2 -
      (ordinary + (∑ i ∈ Finset.range n, if bits H i then δ i else 0) + δ n/2)| ≤ _
    have hE : (0 : ℝ) ≤ 1/2^k := by positivity
    have hnE : (n : ℝ)/2^k + 2*(1/2^k) = ((n : ℝ)+2)/2^k := by ring
    rw [← hnE, abs_le]
    constructor <;> linarith
  refine hsum.trans ?_
  dsimp [k, calibrationDepth]
  rw [pow_add]
  have hn : (0 : ℝ) < 2^(n+2) := by positivity
  have hp : (0 : ℝ) < 2^p n := by positivity
  apply (div_le_iff₀ (mul_pos hp hn)).mpr
  rw [← mul_assoc, one_div, inv_mul_cancel₀ hp.ne', one_mul]
  exact_mod_cast hcast

/-- The paper's decoding margins follow from its clean-series prefix bounds and a
computable dyadic lower bound on the current exchange weight. -/
def cutsFromSeries (H : ℕ → Prop) (x ordinary : ℝ) (δ : ℕ → ℝ)
    (a : ℕ → RatCode) (w : ℕ → ℕ → RatCode) (p : ℕ → ℕ)
    (ha : Computable a) (hw : Computable₂ w) (hp : Computable p)
    (ha' : ∀ k, |(a k).val - ordinary| ≤ 1/2^k)
    (hw' : ∀ i k, |(w i k).val - δ i| ≤ 1/2^k)
    (hδ : ∀ n, 16/2^p n ≤ δ n)
    (hzero : ∀ n, ¬H n → x ≤ prefixEnergy H ordinary δ n + δ n/4)
    (hone : ∀ n, H n → prefixEnergy H ordinary δ n + δ n ≤ x) :
    ReadoutCuts H x where
  cut := seriesCut a w p
  precision := p
  computable_cut := computable_seriesCut a w p ha hw hp
  computable_precision := hp
  zero_separated := by
    intro n h
    have he := (abs_le.mp (seriesCut_error H ordinary δ a w p ha' hw' n)).1
    have hδ' := hδ n
    have hx := hzero n h
    have hpos : (0 : ℝ) < 1/2^p n := by positivity
    simp only [div_eq_mul_inv] at *
    linarith
  one_separated := by
    intro n h
    have he := (abs_le.mp (seriesCut_error H ordinary δ a w p ha' hw' n)).2
    have hδ' := hδ n
    have hx := hone n h
    have hpos : (0 : ℝ) < 1/2^p n := by positivity
    simp only [div_eq_mul_inv] at *
    linarith

end

end LocalField

