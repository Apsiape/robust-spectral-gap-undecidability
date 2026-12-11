import LocalField.Decoder

open scoped BigOperators

namespace LocalField

noncomputable section

/-- Geometric coding for the non-vacuity instance. -/
def witnessWeight (n : ℕ) : ℝ := (1/16 : ℝ) ^ (n+2)

def witnessDigit (H : ℕ → Prop) (n : ℕ) : ℝ :=
  if bits H n then witnessWeight n else 0

def witnessValue (H : ℕ → Prop) : ℝ := ∑' n, witnessDigit H n

theorem witnessDigit_bounds (H : ℕ → Prop) (n : ℕ) :
    0 ≤ witnessDigit H n ∧ witnessDigit H n ≤ witnessWeight n := by
  unfold witnessDigit
  have h : 0 ≤ witnessWeight n := by unfold witnessWeight; positivity
  split <;> simp_all

theorem witnessWeight_sum : HasSum witnessWeight (1/240 : ℝ) := by
  have hh := hasSum_geometric_of_norm_lt_one (ξ := (1/16 : ℝ)) (by norm_num)
  have hm := hh.mul_right ((1/16 : ℝ)^2)
  convert hm using 1
  · ext n
    simp [witnessWeight, pow_add]
  · norm_num

theorem witnessDigit_summable (H : ℕ → Prop) : Summable (witnessDigit H) :=
  .of_nonneg_of_le (fun n => (witnessDigit_bounds H n).1)
    (fun n => (witnessDigit_bounds H n).2) witnessWeight_sum.summable

theorem witnessValue_bounds (H : ℕ → Prop) : 0 ≤ witnessValue H ∧ witnessValue H ≤ 1/240 := by
  constructor
  · exact tsum_nonneg (fun n => (witnessDigit_bounds H n).1)
  · rw [← witnessWeight_sum.tsum_eq]
    exact (witnessDigit_summable H).tsum_le_tsum
      (fun n => (witnessDigit_bounds H n).2) witnessWeight_sum.summable

theorem witnessTail (H : ℕ → Prop) (n : ℕ) :
    0 ≤ ∑' i, witnessDigit H (n+1+i) ∧
      ∑' i, witnessDigit H (n+1+i) ≤ witnessWeight n / 15 := by
  have hh := hasSum_geometric_of_norm_lt_one (ξ := (1/16 : ℝ)) (by norm_num)
  have hw : HasSum (fun i => witnessWeight (n+1+i)) (witnessWeight n / 15) := by
    have hm := hh.mul_left (witnessWeight n * (1/16))
    convert hm using 1
    · ext i
      change (1/16 : ℝ) ^ (n+1+i+2) = (((1/16 : ℝ)^(n+2)) * (1/16)) * (1/16)^i
      rw [show n+1+i+2 = (n+2)+1+i by omega, pow_add, pow_succ]
    · ring
  constructor
  · exact tsum_nonneg (fun i => (witnessDigit_bounds H _).1)
  · rw [← hw.tsum_eq]
    exact (Summable.of_nonneg_of_le (fun i => (witnessDigit_bounds H _).1)
      (fun i => (witnessDigit_bounds H _).2) hw.summable).tsum_le_tsum
      (fun i => (witnessDigit_bounds H _).2) hw.summable

end

def witnessWeightCode (n : ℕ) : RatCode :=
  RatCode.frac 1 (denominator (4*(n+2))-1)

theorem witnessWeightCode_val (n : ℕ) : (witnessWeightCode n).val = witnessWeight n := by
  have h : 1 ≤ denominator (4*(n+2)) := Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ (by decide))
  have hden : ((denominator (4*(n+2))-1 : ℕ) : ℝ) + 1 = (2 : ℝ)^(4*(n+2)) := by
    exact_mod_cast Nat.sub_add_cancel h
  rw [witnessWeightCode, RatCode.val_frac, Nat.cast_one, hden, pow_mul]
  norm_num [witnessWeight, one_div]
  rw [← inv_pow, one_div]

theorem primrec_witnessWeightCode : Primrec witnessWeightCode :=
  RatCode.primrec_frac.comp (Primrec.const 1)
    (Primrec.nat_sub.comp (primrec_denominator.comp (Primrec.nat_mul.comp (Primrec.const 4)
      (Primrec.nat_add.comp Primrec.id (Primrec.const 2)))) (Primrec.const 1))

def addWitnessDigit (s : ℕ × RatCode) (b : Bool) : ℕ × RatCode :=
  (s.1+1, bif b then s.2.add (witnessWeightCode s.1) else s.2)

def witnessPrefix (l : List Bool) : ℕ × RatCode := l.foldl addWitnessDigit (0, RatCode.nat 0)

theorem computable_witnessPrefix : Computable witnessPrefix := by
  have h : Primrec₂ fun (_ : List Bool) (s : (ℕ × RatCode) × Bool) =>
      addWitnessDigit s.1 s.2 := by
    let i : Primrec (fun x : List Bool × ((ℕ × RatCode) × Bool) => x.2.1.1) :=
      Primrec.fst.comp (Primrec.fst.comp Primrec.snd)
    let c : Primrec (fun x : List Bool × ((ℕ × RatCode) × Bool) => x.2.1.2) :=
      Primrec.snd.comp (Primrec.fst.comp Primrec.snd)
    exact (Primrec.succ.comp i).pair
      (Primrec.cond (Primrec.snd.comp Primrec.snd)
        (RatCode.primrec_add.comp c (primrec_witnessWeightCode.comp i)) c)
  exact (Primrec.list_foldl Primrec.id (Primrec.const _) h).to_comp

theorem witnessPrefix_correct (H : ℕ → Prop) (n : ℕ) :
    (witnessPrefix (bitPrefix H n)).1 = n ∧
      (witnessPrefix (bitPrefix H n)).2.val = ∑ i ∈ Finset.range n, witnessDigit H i := by
  induction n with
  | zero => simp [witnessPrefix, bitPrefix]
  | succ n ih =>
    rw [bitPrefix, witnessPrefix, List.foldl_append, List.foldl_cons, List.foldl_nil]
    change (addWitnessDigit (witnessPrefix (bitPrefix H n)) (bits H n)).1 = n+1 ∧
      (addWitnessDigit (witnessPrefix (bitPrefix H n)) (bits H n)).2.val =
        ∑ i ∈ Finset.range (n+1), witnessDigit H i
    simp only [addWitnessDigit, ih.1, true_and, Finset.sum_range_succ]
    cases h : bits H n <;> simp [h, witnessDigit, ih.2, witnessWeightCode_val]

def witnessCut (l : List Bool) : RatCode :=
  let s := witnessPrefix l
  s.2.add ((witnessWeightCode s.1).mul (RatCode.frac 1 1))

def witnessPrecision (n : ℕ) : ℕ := 4*(n+2)+4

theorem computable_witnessCut : Computable witnessCut :=
  RatCode.primrec_add.to_comp.comp (Computable.snd.comp computable_witnessPrefix)
    (RatCode.primrec_mul.to_comp.comp
      (primrec_witnessWeightCode.to_comp.comp (Computable.fst.comp computable_witnessPrefix))
      (Computable.const _))

theorem computable_witnessPrecision : Computable witnessPrecision :=
  (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 4)
    (Primrec.nat_add.comp Primrec.id (Primrec.const 2))) (Primrec.const 4)).to_comp

theorem witnessCut_correct (H : ℕ → Prop) (n : ℕ) :
    (witnessCut (bitPrefix H n)).val =
      (∑ i ∈ Finset.range n, witnessDigit H i) + witnessWeight n / 2 := by
  obtain ⟨h1, h2⟩ := witnessPrefix_correct H n
  norm_num [witnessCut, h1, h2, witnessWeightCode_val, div_eq_mul_inv]

theorem witnessValue_split (H : ℕ → Prop) (n : ℕ) :
    witnessValue H = (∑ i ∈ Finset.range n, witnessDigit H i) + witnessDigit H n +
      ∑' i, witnessDigit H (n+1+i) := by
  rw [witnessValue, ← (witnessDigit_summable H).sum_add_tsum_nat_add (n+1),
    Finset.sum_range_succ]
  simp only [Nat.add_comm _ (n+1)]

theorem witnessPrecision_error (n : ℕ) :
    (2 : ℝ) / 2 ^ witnessPrecision n = witnessWeight n / 8 := by
  rw [witnessPrecision, witnessWeight, pow_add, pow_mul]
  norm_num [one_div, inv_pow]
  rw [div_pow, one_pow]
  field_simp
  norm_num

noncomputable def witnessCuts (H : ℕ → Prop) : ReadoutCuts H (witnessValue H) where
  cut := witnessCut
  precision := witnessPrecision
  computable_cut := computable_witnessCut
  computable_precision := computable_witnessPrecision
  zero_separated := by
    classical
    intro n hn
    have ht := (witnessTail H n).2
    have hp : 0 ≤ witnessWeight n := by unfold witnessWeight; positivity
    rw [witnessCut_correct, witnessValue_split H n, witnessPrecision_error]
    have hz : witnessDigit H n = 0 := by simp [witnessDigit, bits, hn]
    rw [hz, add_zero]
    linarith
  one_separated := by
    classical
    intro n hn
    have ht := (witnessTail H n).1
    have hp : 0 ≤ witnessWeight n := by unfold witnessWeight; positivity
    rw [witnessCut_correct, witnessValue_split H n, witnessPrecision_error]
    have ho : witnessDigit H n = witnessWeight n := by simp [witnessDigit, bits, hn]
    rw [ho]
    linarith

end LocalField

