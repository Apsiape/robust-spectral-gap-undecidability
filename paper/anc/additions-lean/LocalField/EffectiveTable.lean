import LocalField.Material
import LocalField.Readout

open RobustGap

namespace LocalField

/-- Encode the difference of two naturals in Mathlib's integer encoding. -/
def intDifference (a b : ℕ) : ℤ :=
  Denumerable.ofNat ℤ (bif decide (b ≤ a) then 2*(a-b) else 2*(b-a-1)+1)

theorem intDifference_eq (a b : ℕ) : intDifference a b = (a : ℤ) - b := by
  have h₁ (c : ℕ) : Denumerable.ofNat ℤ (2*c) = (c : ℤ) := by
    have h := Denumerable.ofNat_encode (c : ℤ)
    exact h
  have h₂ (c : ℕ) : Denumerable.ofNat ℤ (2*c+1) = Int.negSucc c := by
    have h := Denumerable.ofNat_encode (Int.negSucc c)
    exact h
  rw [intDifference, Bool.cond_decide]
  split
  · rename_i h
    rw [h₁, Int.natCast_sub h]
  · rename_i h
    rw [h₂]
    omega

theorem primrec_intDifference : Primrec₂ intDifference := by
  have hl : Primrec fun ab : ℕ × ℕ => decide (ab.2 ≤ ab.1) :=
    (primrecRel_iff_primrec_decide.mp Primrec.nat_le).comp Primrec.snd Primrec.fst
  let hsub₁ := Primrec.nat_sub.comp Primrec.fst Primrec.snd
  let hsub₂ := Primrec.nat_sub.comp (Primrec.nat_sub.comp Primrec.snd Primrec.fst) (Primrec.const 1)
  exact (Primrec.ofNat ℤ).comp (Primrec.cond hl
    (Primrec.nat_mul.comp (Primrec.const 2) hsub₁)
    (Primrec.succ.comp (Primrec.nat_mul.comp (Primrec.const 2) hsub₂)))

def rounded (x : RatCode) (k : ℕ) : ℤ :=
  intDifference (x.1.1 * denominator k / (x.2+1)) (x.1.2 * denominator k / (x.2+1))

theorem primrec_rounded : Primrec₂ rounded := by
  let a : Primrec (fun x : RatCode × ℕ => x.1.1.1) :=
    Primrec.fst.comp (Primrec.fst.comp Primrec.fst)
  let b : Primrec (fun x : RatCode × ℕ => x.1.1.2) :=
    Primrec.snd.comp (Primrec.fst.comp Primrec.fst)
  let c : Primrec (fun x : RatCode × ℕ => x.1.2+1) :=
    Primrec.succ.comp (Primrec.snd.comp Primrec.fst)
  let d := primrec_denominator.comp (Primrec.snd : Primrec (Prod.snd : RatCode × ℕ → ℕ))
  exact primrec_intDifference.comp (Primrec.nat_div.comp (Primrec.nat_mul.comp a d) c)
    (Primrec.nat_div.comp (Primrec.nat_mul.comp b d) c)

private theorem div_bracket (a b : ℕ) (hb : 0 < b) :
    ((a/b : ℕ) : ℝ) ≤ (a : ℝ)/b ∧ (a : ℝ)/b < (↑(a/b : ℕ) : ℝ)+1 := by
  have hd : (0 : ℝ) < b := by exact_mod_cast hb
  constructor
  · rw [le_div_iff₀ hd]
    exact_mod_cast Nat.div_mul_le_self a b
  · rw [div_lt_iff₀ hd, ← Nat.cast_one, ← Nat.cast_add]
    exact_mod_cast (Nat.div_lt_iff_lt_mul hb).mp (Nat.lt_succ_self (a/b))

theorem rounded_error (x : RatCode) (k : ℕ) :
    |x.val - (rounded x k : ℝ) / 2^k| ≤ 1 / 2^k := by
  let d := denominator k
  let b := x.2 + 1
  have hd : (d : ℝ) = (2 : ℝ)^k := by simp [d, denominator]
  have hdp : 0 < (d : ℝ) := by rw [hd]; positivity
  have hcast : (b : ℝ) = (x.2 : ℝ) + 1 := by simp [b]
  obtain ⟨hl₁, hu₁⟩ := div_bracket (x.1.1*d) b (by simp [b])
  obtain ⟨hl₂, hu₂⟩ := div_bracket (x.1.2*d) b (by simp [b])
  rw [← hd, rounded, intDifference_eq, Int.cast_sub, RatCode.val, ← hcast]
  change |((x.1.1 : ℝ) - x.1.2) / (b : ℝ) -
    (((x.1.1*d/b : ℕ) : ℝ) - ((x.1.2*d/b : ℕ) : ℝ)) / (d : ℝ)| ≤ _
  let p : ℝ := ↑(x.1.1*d/b : ℕ)
  let m : ℝ := ↑(x.1.2*d/b : ℕ)
  change |((x.1.1 : ℝ) - x.1.2) / (b : ℝ) - (p-m) / (d : ℝ)| ≤ _
  have he : (((x.1.1 : ℝ) - x.1.2) / (b : ℝ) - (p-m) / (d : ℝ)) * (d : ℝ) =
      ((x.1.1 : ℝ)*d)/(b : ℝ) - ((x.1.2 : ℝ)*d)/(b : ℝ) - (p-m) := by
    rw [sub_mul, div_mul_cancel₀ _ hdp.ne']
    ring
  push_cast at hl₁ hu₁ hl₂ hu₂
  rw [abs_le]
  constructor
  · apply (mul_le_mul_iff_left₀ hdp).mp
    rw [he, neg_mul, div_mul_cancel₀ _ hdp.ne']
    dsimp only [p, m]
    linarith
  · apply (mul_le_mul_iff_left₀ hdp).mp
    rw [he, div_mul_cancel₀ _ hdp.ne']
    dsimp only [p, m]
    linarith

def unitCode (c : ℕ) : RatCode := RatCode.frac (min c.unpair.1 (c.unpair.2+1)) c.unpair.2

def scaleCode (c : ℕ) : RatCode := (RatCode.nat 1).add ((unitCode c).mul (RatCode.frac 1 99))

def priceCode (cap : RatCode) (c : ℕ) : RatCode :=
  cap.mul (((RatCode.nat 2).mul (unitCode c)).sub (RatCode.nat 1))

@[simp] theorem unitCode_val (c : ℕ) : (unitCode c).val = unitFrac c := by
  simp [unitCode, unitFrac]

@[simp] theorem scaleCode_val (c : ℕ) : (scaleCode c).val = scaleAt c := by
  norm_num [scaleCode, scaleAt]; ring

@[simp] theorem priceCode_val (cap : RatCode) (c : ℕ) :
    (priceCode cap c).val = priceAt cap.val c := by
  simp [priceCode, priceAt]

theorem primrec_unitCode : Primrec unitCode :=
  RatCode.primrec_frac.comp (Primrec.nat_min.comp (Primrec.fst.comp Primrec.unpair)
    (Primrec.succ.comp (Primrec.snd.comp Primrec.unpair))) (Primrec.snd.comp Primrec.unpair)

theorem primrec_scaleCode : Primrec scaleCode :=
  RatCode.primrec_add.comp (Primrec.const _) (RatCode.primrec_mul.comp primrec_unitCode (Primrec.const _))

theorem primrec_priceCode (cap : RatCode) : Primrec (priceCode cap) :=
  RatCode.primrec_mul.comp (Primrec.const _)
    (RatCode.primrec_sub.comp (RatCode.primrec_mul.comp (Primrec.const _) primrec_unitCode)
      (Primrec.const _))

/-- Fixing the rational entries of a stencil gives a uniform approximation procedure for
the entire family, including rational scales arbitrarily close to either endpoint. -/
theorem computable_material {d R D : ℕ} (M : Material d R) (e : BoxCfg d R 3 ≃ Fin D)
    (scaleConstant : RatCode) (hScale : M.lambda = scaleConstant.val)
    (A F : Fin D → Fin D → RatCode × RatCode)
    (hA : ∀ i j, (M.reference + M.transmission) (e.symm i) (e.symm j) =
      ⟨(A i j).1.val, (A i j).2.val⟩)
    (hF : ∀ i j, M.framePrice (e.symm i) (e.symm j) = ⟨(F i j).1.val, (F i j).2.val⟩) :
    ComputableFamily e M.family := by
  let u := fun n : ℕ => scaleCode n.unpair.1
  let q := fun n : ℕ => priceCode M.priceCap n.unpair.2
  let output := fun n i j =>
    let c := scaleConstant.mul (u n).inv
    (c.mul ((A i j).1.add ((q n).mul (F i j).1)),
     c.mul ((A i j).2.add ((q n).mul (F i j).2)))
  have hu : Primrec u := primrec_scaleCode.comp (Primrec.fst.comp Primrec.unpair)
  have hq : Primrec q := (primrec_priceCode M.priceCap).comp (Primrec.snd.comp Primrec.unpair)
  have hc : Primrec (fun n => scaleConstant.mul (u n).inv) :=
    RatCode.primrec_mul.comp (Primrec.const scaleConstant) (RatCode.primrec_inv.comp hu)
  have hp (x y : RatCode) : Primrec (fun n => (scaleConstant.mul (u n).inv).mul
      (x.add ((q n).mul y))) :=
    RatCode.primrec_mul.comp hc (RatCode.primrec_add.comp (Primrec.const x)
      (RatCode.primrec_mul.comp hq (Primrec.const y)))
  refine ⟨fun n k i j => (rounded (output n i j).1 k, rounded (output n i j).2 k), ?_, ?_⟩
  · apply Primrec₂.to_comp
    let h := fun (i j : Fin D) (nk : ℕ × ℕ) =>
      (rounded (output nk.1 i j).1 nk.2, rounded (output nk.1 i j).2 nk.2)
    have hp' (i j : Fin D) : Primrec (h i j) :=
      (primrec_rounded.comp ((hp (A i j).1 (F i j).1).comp Primrec.fst) Primrec.snd).pair
      (primrec_rounded.comp ((hp (A i j).2 (F i j).2).comp Primrec.fst) Primrec.snd)
    have hh (i : Fin D) : Primrec (fun nk j => h i j nk) :=
      Primrec.fin_curry.mpr (Primrec₂.swap (Primrec.fin_curry₁.mpr (hp' i)))
    exact Primrec.fin_curry.mpr (Primrec₂.swap (Primrec.fin_curry₁.mpr hh))
  · intro n k i j

    have he : M.family n (e.symm i) (e.symm j) =
        (M.lambda / scaleAt n.unpair.1) • ((M.reference + M.transmission) (e.symm i) (e.symm j) +
          priceAt M.priceCap.val n.unpair.2 • M.framePrice (e.symm i) (e.symm j)) := rfl
    rw [he, hA, hF, hScale]
    exact ⟨by simpa only [output, u, q, div_eq_mul_inv, Complex.smul_re, Complex.add_re, RatCode.val_mul,
          RatCode.val_add, RatCode.val_inv, priceCode_val, scaleCode_val, smul_eq_mul] using
      rounded_error (output n i j).1 k,
      by simpa only [output, u, q, div_eq_mul_inv, Complex.smul_im, Complex.add_im, RatCode.val_mul,
          RatCode.val_add, RatCode.val_inv, priceCode_val, scaleCode_val, smul_eq_mul] using
        rounded_error (output n i j).2 k⟩

end LocalField

