import ChainGap.Physical

namespace ChainGap

abbrev HeadPair := Fin 2 × Fin 2

def readHeadPair (offset label : ℕ) : HeadPair :=
  (⟨label / 2 ^ offset % 2, Nat.mod_lt _ (by decide)⟩,
    ⟨label / 2 ^ (offset + 3) % 2, Nat.mod_lt _ (by decide)⟩)

def writeHeadPair (offset label : ℕ) (target : HeadPair) : ℕ :=
  let old := readHeadPair offset label
  label ^^^ ((target.1.val ^^^ old.1.val) <<< offset) ^^^
    ((target.2.val ^^^ old.2.val) <<< (offset + 3))

def headPairAmplitude (row col : HeadPair) : ℚ :=
  sign ((row.1.val * col.1.val + row.2.val * col.2.val) % 2 = 0) / 4

theorem headPairAmplitude_symmetric (row col : HeadPair) :
    headPairAmplitude row col = headPairAmplitude col row := by
  unfold headPairAmplitude
  rw [Nat.mul_comm row.1.val, Nat.mul_comm row.2.val]

private theorem testBit_shifted_fin2 {z offset i : ℕ} (hz : z < 2) :
    (z <<< offset).testBit i = (decide (i = offset) && z.testBit 0) := by
  rw [Nat.testBit_shiftLeft]
  by_cases h : i = offset
  · subst i
    simp
  · have hno : decide (i = offset) = false := decide_eq_false h
    rw [hno, Bool.false_and]
    by_cases ho : offset ≤ i
    · have hl : z < 2 ^ (i - offset) :=
        hz.trans_le (Nat.le_self_pow (by omega : i - offset ≠ 0) 2)
      simp only [ho, decide_true, Bool.true_and]
      exact Nat.testBit_lt_two_pow hl
    · simp only [ho, decide_false, Bool.false_and]

private theorem old_low (offset label : ℕ) :
    (readHeadPair offset label).1.val.testBit 0 = label.testBit offset := by
  simp only [readHeadPair, Nat.testBit_eq_decide_div_mod_eq, pow_zero, Nat.div_one, Nat.mod_mod]

private theorem old_high (offset label : ℕ) :
    (readHeadPair offset label).2.val.testBit 0 = label.testBit (offset + 3) := by
  simp only [readHeadPair, Nat.testBit_eq_decide_div_mod_eq, pow_zero, Nat.div_one, Nat.mod_mod]

theorem writeHeadPair_testBit (offset label i : ℕ) (target : HeadPair) :
    (writeHeadPair offset label target).testBit i =
      if i = offset then target.1.val.testBit 0 else
      if i = offset + 3 then target.2.val.testBit 0 else label.testBit i := by
  have a := Nat.xor_lt_two_pow (n := 1) target.1.isLt (readHeadPair offset label).1.isLt
  have b := Nat.xor_lt_two_pow (n := 1) target.2.isLt (readHeadPair offset label).2.isLt
  unfold writeHeadPair
  simp only [Nat.testBit_xor, testBit_shifted_fin2 a, testBit_shifted_fin2 b, old_low, old_high]
  by_cases h : i = offset
  · subst i
    have hn : offset ≠ offset + 3 := by omega
    simp only [decide_true, Bool.true_and, hn, ite_true, decide_false, Bool.false_and, Bool.xor_false]
    cases label.testBit offset <;> cases target.1.val.testBit 0 <;> decide
  · by_cases h' : i = offset + 3
    · subst i
      have hn : offset + 3 ≠ offset := by omega
      simp only [hn, decide_false, decide_true, Bool.false_and, Bool.true_and, Bool.xor_false,
        ite_false, ite_true]
      cases label.testBit (offset + 3) <;> cases target.2.val.testBit 0 <;> decide
    · simp only [h, h', decide_false, Bool.false_and, Bool.xor_false, ite_false]

private theorem fin2_eq_of_low_bit (a b : Fin 2) (h : a.val.testBit 0 = b.val.testBit 0) :
    a = b := by
  fin_cases a <;> fin_cases b <;> first | rfl | contradiction

theorem read_writeHeadPair (offset label : ℕ) (target : HeadPair) :
    readHeadPair offset (writeHeadPair offset label target) = target := by
  apply Prod.ext
  · apply fin2_eq_of_low_bit
    rw [old_low, writeHeadPair_testBit, ite_eq_left rfl]
  · apply fin2_eq_of_low_bit
    have hn : offset + 3 ≠ offset := by omega
    rw [old_high, writeHeadPair_testBit, ite_eq_right hn, ite_eq_left rfl]

theorem write_readHeadPair (offset label : ℕ) :
    writeHeadPair offset label (readHeadPair offset label) = label := by
  simp [writeHeadPair]

theorem write_writeHeadPair (offset label : ℕ) (first last : HeadPair) :
    writeHeadPair offset (writeHeadPair offset label first) last = writeHeadPair offset label last := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [writeHeadPair_testBit]
  by_cases h : i = offset <;> by_cases h' : i = offset + 3 <;> simp [h, h']

theorem writeHeadPair_lt (offset label bits : ℕ) (target : HeadPair)
    (hl : label < 2 ^ bits) (hi : offset + 3 < bits) :
    writeHeadPair offset label target < 2 ^ bits := by
  unfold writeHeadPair
  apply Nat.xor_lt_two_pow (Nat.xor_lt_two_pow hl ?_) ?_
  · have hx := Nat.xor_lt_two_pow (n := 1) target.1.isLt (readHeadPair offset label).1.isLt
    rw [Nat.shiftLeft_eq]
    exact (Nat.mul_lt_mul_of_pos_right hx (by positivity)).trans_le
      (by rw [show (2 : ℕ)^1 * 2^offset = 2^(1+offset) from (pow_add 2 1 offset).symm];
          exact Nat.pow_le_pow_right (by decide) (by omega))
  · have hx := Nat.xor_lt_two_pow (n := 1) target.2.isLt (readHeadPair offset label).2.isLt
    rw [Nat.shiftLeft_eq]
    exact (Nat.mul_lt_mul_of_pos_right hx (by positivity)).trans_le
      (by rw [show (2 : ℕ)^1 * 2^(offset+3) = 2^(1+(offset+3)) from (pow_add 2 1 _).symm];
          exact Nat.pow_le_pow_right (by decide) (by omega))

end ChainGap
