import LocalField.Queries

open scoped BigOperators

set_option maxHeartbeats 800000

namespace LocalField

namespace RatCode

section Fold

variable {α : Type} [Primcodable α]

def fold (op : RatCode → RatCode → RatCode) (init : RatCode) (f : ℕ → RatCode) :
    ℕ → RatCode
  | 0 => init
  | n + 1 => op (fold op init f n) (f n)

theorem computable_fold (op : RatCode → RatCode → RatCode) (init : RatCode)
    (hop : Computable₂ op) (f : α → ℕ → RatCode) (hf : Computable₂ f)
    (N : α → ℕ) (hN : Computable N) :
    Computable fun a => fold op init (f a) (N a) := by
  have hstep : Computable₂ fun (a : α) (nj : ℕ × RatCode) => op nj.2 (f a nj.1) :=
    hop.comp (Computable.snd.comp Computable.snd)
      (hf.comp Computable.fst (Computable.fst.comp Computable.snd))
  refine (Computable.nat_rec hN (Computable.const init) hstep).of_eq fun a => ?_
  induction N a with
  | zero => rfl
  | succ n ih => simp only [fold, ih]

end Fold

theorem val_sum (f : ℕ → RatCode) (n : ℕ) :
    (fold add (nat 0) f n).val = ∑ j ∈ Finset.range n, (f j).val := by
  induction n with
  | zero => simp [fold]
  | succ n ih => simp [fold, ih, Finset.sum_range_succ]

theorem val_product (f : ℕ → RatCode) (n : ℕ) :
    (fold mul (nat 1) f n).val = ∏ j ∈ Finset.range n, (f j).val := by
  induction n with
  | zero => simp [fold]
  | succ n ih => simp [fold, ih, Finset.prod_range_succ]

def inv (x : RatCode) : RatCode :=
  bif decide (x.1.2 < x.1.1) then frac (x.2+1) (x.1.1-x.1.2-1)
  else bif decide (x.1.1 < x.1.2) then (frac (x.2+1) (x.1.2-x.1.1-1)).neg else nat 0

@[simp] theorem val_inv (x : RatCode) : x.inv.val = x.val⁻¹ := by
  simp only [inv, Bool.cond_decide]
  split
  · rename_i h
    have hden : (x.1.1 - x.1.2 - 1) + 1 = x.1.1 - x.1.2 := by omega
    rw [val_frac, val, inv_div, Nat.cast_add, Nat.cast_one]
    have hd : ((x.1.1 - x.1.2 - 1 : ℕ) : ℝ) + 1 = (x.1.1 : ℝ) - x.1.2 := by
      rw [← Nat.cast_sub h.le]; exact_mod_cast hden
    rw [hd]
  · rename_i h
    split
    · rename_i h'
      have hden : (x.1.2 - x.1.1 - 1) + 1 = x.1.2 - x.1.1 := by omega
      rw [val_neg, val_frac, val, inv_div, Nat.cast_add, Nat.cast_one]
      have hd : ((x.1.2 - x.1.1 - 1 : ℕ) : ℝ) + 1 = (x.1.2 : ℝ) - x.1.1 := by
        rw [← Nat.cast_sub h'.le]; exact_mod_cast hden
      rw [hd, ← div_neg, neg_sub]
    · have he : x.1.1 = x.1.2 := by omega
      simp [val, nat, he]

theorem primrec_inv : Primrec inv := by
  let a : Primrec (fun x : RatCode => x.1.1) := Primrec.fst.comp Primrec.fst
  let b : Primrec (fun x : RatCode => x.1.2) := Primrec.snd.comp Primrec.fst
  let d : Primrec (fun x : RatCode => x.2+1) := Primrec.succ.comp Primrec.snd
  have hlt : Primrec fun x : ℕ × ℕ => decide (x.1 < x.2) :=
    (primrecRel_iff_primrec_decide).mp Primrec.nat_lt
  let dec := fun {f g : RatCode → ℕ} (hf : Primrec f) (hg : Primrec g) =>
    Primrec.nat_sub.comp (Primrec.nat_sub.comp hf hg) (Primrec.const 1)
  exact Primrec.cond (hlt.comp (b.pair a)) (primrec_frac.comp d (dec a b))
    (Primrec.cond (hlt.comp (a.pair b)) (primrec_neg.comp (primrec_frac.comp d (dec b a)))
      (Primrec.const (nat 0)))

end RatCode

/-- Rational nodes 1+i/(2(n+1)), for i=0,…,n. -/
def nodeIndex (n i : ℕ) : ℕ := Nat.pair i n

def nodeCode (n i : ℕ) : RatCode :=
  (RatCode.nat 1).add (RatCode.frac i (100*(n+1)-1))

theorem nodeCode_val {n i : ℕ} (hi : i ≤ n) :
    (nodeCode n i).val = scaleAt (nodeIndex n i) := by
  unfold nodeCode scaleAt nodeIndex
  rw [unitFrac_pair _ _ (by omega)]
  have h : ((100*(n+1)-1 : ℕ) : ℝ) + 1 = 100*((n : ℝ)+1) := by
    exact_mod_cast (show 100*(n+1)-1+1 = 100*(n+1) by omega)
  rw [RatCode.val_add, RatCode.val_nat, Nat.cast_one, RatCode.val_frac, h]
  rw [div_div, mul_comm (100 : ℝ)]

theorem primrec_nodeIndex : Primrec₂ nodeIndex :=
  Primrec₂.natPair.comp Primrec.snd Primrec.fst

theorem primrec_nodeCode : Primrec₂ nodeCode :=
  RatCode.primrec_add.comp (Primrec.const (RatCode.nat 1))
    (RatCode.primrec_frac.comp Primrec.snd
      (Primrec.nat_sub.comp
        (Primrec.nat_mul.comp (Primrec.const 100) (Primrec.succ.comp Primrec.fst))
        (Primrec.const 1)))

def lagrangeFactor (n i j : ℕ) : RatCode :=
  bif decide (i = j) then RatCode.nat 1
  else (nodeCode n j).mul ((nodeCode n j).sub (nodeCode n i)).inv

def lagrangeWeight (n i : ℕ) : RatCode :=
  RatCode.fold RatCode.mul (RatCode.nat 1) (lagrangeFactor n i) (n+1)

theorem computable_lagrangeWeight : Computable₂ lagrangeWeight := by
  have h : Computable₂ fun (ni : ℕ × ℕ) (j : ℕ) => lagrangeFactor ni.1 ni.2 j := by
    have hi : Computable (fun x : (ℕ × ℕ) × ℕ => nodeCode x.1.1 x.1.2) := primrec_nodeCode.to_comp.comp
      (Computable.fst.comp Computable.fst) (Computable.snd.comp Computable.fst)
    have hj : Computable (fun x : (ℕ × ℕ) × ℕ => nodeCode x.1.1 x.2) := primrec_nodeCode.to_comp.comp (Computable.fst.comp Computable.fst) Computable.snd
    exact Computable.cond
      ((primrecRel_iff_primrec_decide.mp (Primrec.eq : PrimrecRel ((· = ·) : ℕ → ℕ → Prop))).to_comp.comp
        (Computable.snd.comp Computable.fst) Computable.snd)
      (Computable.const (RatCode.nat 1))
      (RatCode.primrec_mul.to_comp.comp hj
        (RatCode.primrec_inv.to_comp.comp (RatCode.primrec_sub.to_comp.comp hj hi)))
  exact RatCode.computable_fold _ _ RatCode.primrec_mul.to_comp _ h _
    (Primrec.succ.to_comp.comp Computable.fst)

/-- The Lagrange evaluation at zero, with coefficients represented exactly. -/
noncomputable def lagrangeEval (Q : ℂ → ℂ) (n : ℕ) : ℝ :=
  ∑ i ∈ Finset.range (n+1), (lagrangeWeight n i).val * (Q (scaleAt (nodeIndex n i) : ℝ)).re

/-- Quantitative Cauchy contour estimate on the radius-three circle. -/
def LagrangeRemainder (Q : ℂ → ℂ) (cap : ℝ) : Prop :=
  ∀ n, |lagrangeEval Q n - (Q 0).re| ≤ cap * (101/199 : ℝ) ^ (n+1)

def weightMassAux (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => weightMassAux n i + ((lagrangeWeight n i).1.1 + (lagrangeWeight n i).1.2)

def weightMass (n : ℕ) : ℕ := weightMassAux n (n+1)

theorem computable_weightMass : Computable weightMass := by
  have h : Computable (fun x : ℕ × (ℕ × ℕ) => lagrangeWeight x.1 x.2.1) :=
    computable_lagrangeWeight.comp Computable.fst (Computable.fst.comp Computable.snd)
  have hs : Computable₂ fun n (i : ℕ × ℕ) =>
      i.2 + ((lagrangeWeight n i.1).1.1 + (lagrangeWeight n i.1).1.2) :=
    Primrec.nat_add.to_comp.comp (Computable.snd.comp Computable.snd)
      (Primrec.nat_add.to_comp.comp (Computable.fst.comp (Computable.fst.comp h))
        (Computable.snd.comp (Computable.fst.comp h)))
  refine (Computable.nat_rec Primrec.succ.to_comp (Computable.const 0) hs).of_eq fun n => ?_
  change (Nat.rec 0 (fun i acc => acc + ((lagrangeWeight n i).1.1 + (lagrangeWeight n i).1.2))
      (n+1)) = weightMassAux n (n+1)
  generalize n+1 = k
  induction k with
  | zero => rfl
  | succ k ih => simp only [weightMassAux, ih]

theorem weightMass_eq (n : ℕ) :
    weightMass n = ∑ i ∈ Finset.range (n+1),
      ((lagrangeWeight n i).1.1 + (lagrangeWeight n i).1.2) := by
  unfold weightMass
  generalize n+1 = k
  induction k with
  | zero => simp [weightMassAux]
  | succ k ih => simp [weightMassAux, ih, Finset.sum_range_succ]

theorem val_abs_le (x : RatCode) : |x.val| ≤ (x.1.1 : ℝ) + x.1.2 := by
  have hd : (0 : ℝ) < (x.2 : ℝ) + 1 := by positivity
  have h₁ : 0 ≤ (x.1.1 : ℝ) := by positivity
  have h₂ : 0 ≤ (x.1.2 : ℝ) := by positivity
  have h₃ : 0 ≤ (x.2 : ℝ) := by positivity
  unfold RatCode.val
  rw [abs_div, abs_of_pos hd, div_le_iff₀ hd]
  calc
    _ ≤ |(x.1.1 : ℝ)| + |(x.1.2 : ℝ)| := abs_sub _ _
    _ ≤ _ := by rw [abs_of_nonneg h₁, abs_of_nonneg h₂]; nlinarith

theorem weightMass_bounds (n : ℕ) :
    ∑ i ∈ Finset.range (n+1), |(lagrangeWeight n i).val| ≤ (weightMass n : ℝ) := by
  rw [weightMass_eq, Nat.cast_sum]
  exact Finset.sum_le_sum (fun i _ => by simpa only [Nat.cast_add] using val_abs_le (lagrangeWeight n i))

def depth (n k : ℕ) : ℕ := k + 2 + weightMass n

def readFinite (cap : RatCode) (S : ℕ → Bool) (n k : ℕ) : RatCode :=
  RatCode.fold RatCode.add (RatCode.nat 0)
    (fun i => (lagrangeWeight n i).mul (approxRoot cap S (nodeIndex n i) (depth n k))) (n+1)

theorem computable_readFinite (cap : RatCode) (S : ℕ → Bool) (hS : Computable S) :
    Computable₂ (readFinite cap S) := by
  let n : Computable (fun x : (ℕ × ℕ) × ℕ => x.1.1) :=
    Computable.fst.comp Computable.fst
  let k : Computable (fun x : (ℕ × ℕ) × ℕ => x.1.2) :=
    Computable.snd.comp Computable.fst
  have hd := Primrec.nat_add.to_comp.comp (Primrec.nat_add.to_comp.comp k (Computable.const 2))
    (computable_weightMass.comp n)
  have hstep : Computable₂ fun (p : ℕ × ℕ) i =>
      (lagrangeWeight p.1 i).mul (approxRoot cap S (nodeIndex p.1 i) (depth p.1 p.2)) :=
    RatCode.primrec_mul.to_comp.comp (computable_lagrangeWeight.comp n Computable.snd)
      ((computable_approxRoot cap S hS).comp (primrec_nodeIndex.to_comp.comp n Computable.snd) hd)
  exact RatCode.computable_fold _ _ RatCode.primrec_add.to_comp _ hstep _
    (Primrec.succ.to_comp.comp Computable.fst)

theorem finite_error (cap : RatCode) (hc : cap.val ≤ 1) (Q : ℂ → ℂ)
    (S : ℕ → Bool)
    (hbound : ∀ u, -cap.val ≤ (Q (scaleAt u : ℝ)).re ∧ (Q (scaleAt u : ℝ)).re ≤ cap.val)
    (high : ∀ u q, (Q (scaleAt u : ℝ)).re < priceAt cap.val q → S (queryIndex u q) = true)
    (low : ∀ u q, priceAt cap.val q < (Q (scaleAt u : ℝ)).re → S (queryIndex u q) = false)
    (n k : ℕ) : |(readFinite cap S n k).val - lagrangeEval Q n| ≤ 1 / 2 ^ (k+1) := by
  have hpow : (weightMass n : ℝ) ≤ 2 ^ weightMass n := by
    exact_mod_cast (Nat.lt_two_pow_self (n := weightMass n)).le
  have hcap : 0 ≤ cap.val := by linarith [(hbound 0).1, (hbound 0).2]
  unfold readFinite lagrangeEval
  rw [RatCode.val_sum, ← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ i ∈ Finset.range (n+1), |((lagrangeWeight n i).mul
          (approxRoot cap S (nodeIndex n i) (depth n k))).val -
          (lagrangeWeight n i).val * (Q (scaleAt (nodeIndex n i) : ℝ)).re| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ Finset.range (n+1), |(lagrangeWeight n i).val| *
          (2 * cap.val / 2 ^ depth n k) := by
      refine Finset.sum_le_sum (fun i _ => ?_)
      rw [RatCode.val_mul, ← mul_sub, abs_mul]
      exact mul_le_mul_of_nonneg_left
        (approxRoot_error cap S _ _ (hbound _) (high _) (low _) _) (abs_nonneg _)
    _ = (∑ i ∈ Finset.range (n+1), |(lagrangeWeight n i).val|) *
          (2 * cap.val / 2 ^ depth n k) := by rw [Finset.sum_mul]
    _ ≤ (weightMass n : ℝ) * (2 * cap.val / 2 ^ depth n k) := by

      exact mul_le_mul_of_nonneg_right (weightMass_bounds n) (by positivity)
    _ ≤ 1 / 2 ^ (k+1) := by
      unfold depth
      rw [pow_add]
      have hk : (0 : ℝ) < 2 ^ k := by positivity
      have hm : (0 : ℝ) < 2 ^ weightMass n := by positivity
      calc
        _ ≤ (2 ^ weightMass n : ℝ) * (2 / (2 ^ (k+2) * 2 ^ weightMass n)) :=
          mul_le_mul hpow (div_le_div_of_nonneg_right (by linarith) (by positivity))
            (by positivity) (by positivity)
        _ = _ := by rw [show k+2 = (k+1)+1 by omega, pow_succ]; field_simp

theorem computable_of_separator (cap : RatCode) (hc : cap.val ≤ 1) (Q : ℂ → ℂ)
    (hQ : LagrangeRemainder Q cap.val) (S : ℕ → Bool) (hS : Computable S)
    (hbound : ∀ u, -cap.val ≤ (Q (scaleAt u : ℝ)).re ∧ (Q (scaleAt u : ℝ)).re ≤ cap.val)
    (high : ∀ u q, (Q (scaleAt u : ℝ)).re < priceAt cap.val q → S (queryIndex u q) = true)
    (low : ∀ u q, priceAt cap.val q < (Q (scaleAt u : ℝ)).re → S (queryIndex u q) = false) :
    ComputableReal (Q 0).re := by
  refine ⟨fun k => readFinite cap S (2*(k+1)-1) k,
    (computable_readFinite cap S hS).comp
      (Primrec.nat_sub.to_comp.comp
        (Primrec.nat_mul.to_comp.comp (Computable.const 2) Primrec.succ.to_comp)
        (Computable.const 1)) Computable.id, fun k => ?_⟩
  let n := 2*(k+1)-1
  have hn : n+1 = 2*(k+1) := by dsimp [n]; omega
  have h1 := finite_error cap hc Q S hbound high low n k
  have h2 := hQ n
  rw [hn, pow_mul] at h2
  have h3 : ((101/199 : ℝ)^2)^(k+1) ≤ (1/2 : ℝ)^(k+1) :=
    pow_le_pow_left₀ (by norm_num) (by norm_num) _
  have h4 : cap.val * ((101/199 : ℝ)^2)^(k+1) ≤ 1 / 2 ^ (k+1) := by
    calc
      _ ≤ 1 * ((101/199 : ℝ)^2)^(k+1) := mul_le_mul_of_nonneg_right hc (by positivity)
      _ ≤ 1 / 2 ^ (k+1) := by simpa [one_div, inv_pow] using h3
  change |(readFinite cap S n k).val - (Q 0).re| ≤ _
  calc
    _ ≤ |(readFinite cap S n k).val - lagrangeEval Q n| +
        |lagrangeEval Q n - (Q 0).re| := abs_sub_le _ _ _
    _ ≤ 1 / 2 ^ (k+1) + 1 / 2 ^ (k+1) := add_le_add h1 (h2.trans h4)
    _ = _ := by rw [pow_succ]; ring

end LocalField

