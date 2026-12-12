import Additions.Ordinary
import LocalField.DigitSeries
import LocalField.TapeUniversality

open LocalField
namespace Additions

noncomputable section

def lengthAt (j : ℕ) : ℕ := 2^512 * 2^j

theorem length_pos (j : ℕ) : 0 < lengthAt j := by unfold lengthAt; positivity

set_option exponentiation.threshold 1024 in
theorem length_double (j : ℕ) : lengthAt (j+1) = 2 * lengthAt j := by
  unfold lengthAt
  rw [pow_succ]
  ring

theorem length_growth (i j : ℕ) : 2 * lengthAt j + i ≤ lengthAt (i + (j+1)) := by
  induction i with
  | zero => simp [length_double]
  | succ i ih =>
    rw [Nat.succ_add, length_double]
    have := length_pos (i + (j+1))
    omega

theorem computable_length : Computable lengthAt :=
  Primrec.nat_mul.to_comp.comp (Computable.const (2^512)) primrec_denominator.to_comp

/-- A two-copy halting station contributes two equal weights. The second test
is made after subtracting the first copy, so its threshold on that branch is 3δ/2. -/
def copyBit (b : ℕ → ℕ) (i : ℕ) : Prop := i%2 < b (i/2)
def weight (δ : ℕ → ℝ) (i : ℕ) : ℝ := δ (lengthAt (i/2))
def accuracy (i : ℕ) : ℕ := 13 + 6 * lengthAt (i/2)

theorem accuracy_computable : Computable accuracy :=
  Primrec.nat_add.to_comp.comp (Computable.const 13)
    (Primrec.nat_mul.to_comp.comp (Computable.const 6)
      (computable_length.comp (Primrec.nat_div.to_comp.comp Computable.id (Computable.const 2))))

theorem weight_floor (δ : ℕ → ℝ) (hδ : Splitting δ) (i : ℕ) :
    16/2^accuracy i ≤ weight δ i := by
  apply le_trans _ (hδ.lower _ (length_pos (i/2)))
  unfold accuracy
  generalize lengthAt (i/2) = K
  -- Keep the exponent symbolic throughout.
  have h : ((1/2 : ℝ)^6)^K ≤ bond^K :=
    pow_le_pow_left₀ (by norm_num) bondFloor.le _
  unfold endFactor
  rw [pow_add, pow_mul]
  rw [one_div, inv_pow, inv_pow] at h
  rw [div_eq_mul_inv, mul_inv]
  linarith

/-- Equation (11), separated by computable ordinary and sparse optional terms.
No computability or prefix oracle is required of b. -/
structure CleanSeries (x : ℝ) where
  δ : ℕ → ℝ
  a : ℕ → ℕ
  b : ℕ → ℕ
  ordinary : ℝ
  splitting : Splitting δ
  computable_count : Computable a
  count_bound : ∀ K, a K ≤ 2 * 2^(K/3)
  multiplicity : ∀ j, b j ≤ 2
  program : ∀ j, 0 < b j ↔ physicalBlankHalts j
  ordinary_sum : HasSum (fun K => (a K : ℝ) * δ K) ordinary
  optional_sum : HasSum (fun j => (b j : ℝ) * δ (lengthAt j)) (x - ordinary)

variable {x : ℝ}

def partialValue (C : CleanSeries x) (n : ℕ) : ℝ :=
  C.ordinary + ∑ j ∈ Finset.range n, (C.b j : ℝ) * C.δ (lengthAt j)

theorem optional_tail (C : CleanSeries x) (j : ℕ) :
    0 ≤ x - partialValue C (j+1) ∧
    x - partialValue C (j+1) < C.δ (lengthAt j) / 4 := by
  let K := lengthAt j
  have hb : 0 < bond := by norm_num [bond]
  have hb' : bond < 1 := by norm_num [bond]
  have hp : 0 < endFactor := by norm_num [endFactor]
  have ht := geometric_tail _ _ bond (2 * endFactor * bond^(2*K)) (j+1)
    C.optional_sum hb.le hb' (by
      intro i
      refine ⟨mul_nonneg (by positivity) (C.splitting.nonneg _), ?_⟩
      have hm : (C.b (i+(j+1)) : ℝ) ≤ 2 := by exact_mod_cast C.multiplicity _
      calc
        _ ≤ 2 * (endFactor * bond^lengthAt (i+(j+1))) :=
          mul_le_mul hm (C.splitting.upper _) (C.splitting.nonneg _) (by norm_num)
        _ ≤ 2 * (endFactor * bond^(2*K+i)) := by
          have hpow := pow_le_pow_of_le_one hb.le hb'.le (length_growth i j)
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow hp.le) (by norm_num)
        _ = _ := by rw [pow_add]; ring)
  unfold partialValue
  rw [← sub_sub]
  refine ⟨ht.1, ht.2.trans_lt ?_⟩
  have hK : bond^K ≤ bond := by
    simpa only [pow_one] using pow_le_pow_of_le_one hb.le hb'.le
      (show 1 ≤ K from length_pos j)
  have hsmall : 2 * bond^K / (1-bond) < 1/8 :=
    lt_of_le_of_lt (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hK (by norm_num))
      (by linarith)) tailMargin
  calc
    _ = endFactor * bond^K * (2 * bond^K / (1-bond)) := by
      rw [two_mul K, pow_add, div_eq_mul_inv]; ring
    _ < endFactor * bond^K * (1/8) := mul_lt_mul_of_pos_left hsmall (by positivity)
    _ ≤ C.δ (lengthAt j) / 4 := by
      have h : endFactor * bond^K / 2 ≤ C.δ (lengthAt j) := C.splitting.lower _ (length_pos j)
      linarith

theorem prefix_pair (C : CleanSeries x) (j : ℕ) :
    prefixEnergy (copyBit C.b) C.ordinary (weight C.δ) (2*j) = partialValue C j := by
  classical
  unfold prefixEnergy partialValue
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Nat.mul_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      ← add_assoc, ← add_assoc, ih]
    have h := C.multiplicity j
    have h0 : 2*j / 2 = j := by omega
    have h1 : (2*j+1) / 2 = j := by omega
    have h2 : 2*j % 2 = 0 := by omega
    have h3 : (2*j+1) % 2 = 1 := by omega
    rcases (show C.b j = 0 ∨ C.b j = 1 ∨ C.b j = 2 by omega) with he | he | he <;>
      simp [bits, copyBit, weight, h0, h1, h2, h3, he] <;> ring

theorem prefix_step (C : CleanSeries x) (j : ℕ) :
    prefixEnergy (copyBit C.b) C.ordinary (weight C.δ) (2*j+1) =
      partialValue C j + if 0 < C.b j then C.δ (lengthAt j) else 0 := by
  rw [← prefix_pair C]
  simp only [prefixEnergy, Finset.sum_range_succ, ← add_assoc]
  simp [bits, copyBit, weight, show (2*j)/2 = j by omega, show (2*j)%2 = 0 by omega]

theorem copy_cuts (C : CleanSeries x) (n : ℕ) :
    (¬copyBit C.b n → x ≤ prefixEnergy (copyBit C.b) C.ordinary (weight C.δ) n + weight C.δ n/4) ∧
    (copyBit C.b n → prefixEnergy (copyBit C.b) C.ordinary (weight C.δ) n + weight C.δ n ≤ x) := by
  let j := n/2
  have hj : n/2 = j := rfl
  have ht := optional_tail C j
  rw [show partialValue C (j+1) = partialValue C j + (C.b j : ℝ)*C.δ (lengthAt j) by
    simp only [partialValue, Finset.sum_range_succ, add_assoc]] at ht
  have hd := C.splitting.nonneg (lengthAt j)
  have hm := C.multiplicity j
  rw [show copyBit C.b n = (n%2 < C.b (n/2)) from rfl,
    show weight C.δ n = C.δ (lengthAt (n/2)) from rfl]
  rw [hj]
  rcases (show n = 2*j ∨ n = 2*j+1 by omega) with he | he
  · rw [he, prefix_pair C, show 2*j%2 = 0 by omega]
    rcases (show C.b j = 0 ∨ C.b j = 1 ∨ C.b j = 2 by omega) with h | h | h <;>
      rw [h] at ht ⊢ <;> norm_num at ht ⊢ <;> linarith
  · rw [he, prefix_step C, show (2*j+1)%2 = 1 by omega]
    rcases (show C.b j = 0 ∨ C.b j = 1 ∨ C.b j = 2 by omega) with h | h | h <;>
      rw [h] at ht ⊢ <;> norm_num at ht ⊢ <;> linarith

theorem decode_copies (C : CleanSeries x) (hx : ComputableReal x) :
    ComputablePred (copyBit C.b) := by
  obtain ⟨a, ha, he⟩ := ordinary_computable C.a C.δ C.ordinary C.computable_count
    C.count_bound C.splitting C.ordinary_sum
  obtain ⟨w, hw, hw'⟩ := C.splitting.effective
  have hweight : Computable₂ fun i k => w (lengthAt (i/2)) k :=
    hw.comp (computable_length.comp
      (Primrec.nat_div.to_comp.comp Computable.fst (Computable.const 2))) Computable.snd
  exact decodedBits _ _ (cutsFromSeries _ _ _ _ a _ accuracy ha hweight accuracy_computable
    he (fun _ _ => hw' _ _) (weight_floor C.δ C.splitting)
    (fun n => (copy_cuts C n).1) (fun n => (copy_cuts C n).2)) hx

theorem clean_zero_noncomputable (C : CleanSeries x) : ¬ ComputableReal x := by
  intro hx
  have hc := decode_copies C hx
  apply physicalBlankHalts_undecidable
  rw [ComputablePred.computable_iff] at hc ⊢
  obtain ⟨f, hf, he⟩ := hc
  refine ⟨fun j => f (2*j), hf.comp (Primrec.nat_mul.to_comp.comp (Computable.const 2)
    Computable.id), ?_⟩
  funext j
  rw [← C.program]
  simpa only [copyBit, show 2*j%2 = 0 by omega, show 2*j/2 = j by omega]
    using congrFun he (2*j)

end
end Additions
