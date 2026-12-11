import LocalField.LoweringBlocks

namespace LocalField
namespace Lowering

-- The emitted scratch registers are named with a dollar prefix in the JSON.
abbrev A : Reg := 189
abbrev B : Reg := 191
abbrev C : Reg := 195
abbrev D : Reg := 197
abbrev E : Reg := 209
abbrev G : Reg := 225
abbrev H : Reg := 227

def quotCoreRows (pc : ℕ) : List RomOp :=
  (clone B D H).rows pc ++ (clear E).rows (pc + 9) ++
  [.dec D (pc + 12) (pc + 15), .dec A (pc + 13) (pc + 17),
    .inc E (pc + 14), .jump (pc + 11), .inc C (pc + 16), .jump pc] ++
  (move E A).rows (pc + 17)

def quotRows (pc : ℕ) : List RomOp := (clear C).rows pc ++ quotCoreRows (pc + 2)

@[simp] theorem quotRows_length (pc : ℕ) : (quotRows pc).length = 22 := by
  simp [quotRows, quotCoreRows, clear, clone, move, Block.size]

private structure QuotLayout (code : Array RomOp) (pc : ℕ) : Prop where
  copy : Fits code pc (clone B D H)
  clearE : Fits code (pc + 9) (clear E)
  takeD : code[pc + 11]? = some (.dec D (pc + 12) (pc + 15))
  takeA : code[pc + 12]? = some (.dec A (pc + 13) (pc + 17))
  incE : code[pc + 13]? = some (.inc E (pc + 14))
  backInner : code[pc + 14]? = some (.jump (pc + 11))
  incC : code[pc + 15]? = some (.inc C (pc + 16))
  backOuter : code[pc + 16]? = some (.jump pc)
  restore : Fits code (pc + 17) (move E A)

private theorem quotCore_layout {code : Array RomOp} {pc : ℕ}
    (h : RowsAt code pc (quotCoreRows pc)) : QuotLayout code pc := by
  unfold quotCoreRows at h
  simp only [RowsAt.append, Block.rows_length, clone, clear, move, Block.size] at h
  obtain ⟨⟨⟨copy, clr⟩, inner⟩, restore⟩ := h
  change code[pc + 11]? = _ ∧ code[pc + 11 + 1]? = _ ∧ _ at inner
  exact ⟨copy, clr, inner.1, inner.2.1, inner.2.2.1, inner.2.2.2.1,
    inner.2.2.2.2.1, inner.2.2.2.2.2.1, restore⟩

/-- Files at the division headers. The operations can overwrite A, C, D and E
and preserve all other operands, including B and the clone scratch H. -/
def quotFile (s : File) (a c d e : ℕ) : File :=
  fun p => if p = A then a else if p = C then c else if p = D then d else if p = E then e else s p

@[simp] theorem quotFile_A (s : File) (a c d e : ℕ) : quotFile s a c d e A = a := rfl
@[simp] theorem quotFile_C (s : File) (a c d e : ℕ) : quotFile s a c d e C = c := rfl
@[simp] theorem quotFile_D (s : File) (a c d e : ℕ) : quotFile s a c d e D = d := rfl
@[simp] theorem quotFile_E (s : File) (a c d e : ℕ) : quotFile s a c d e E = e := rfl

theorem quotFile_other (s : File) (a c d e : ℕ) {p : Reg}
    (hA : p ≠ A) (hC : p ≠ C) (hD : p ≠ D) (hE : p ≠ E) :
    quotFile s a c d e p = s p := by simp [quotFile, hA, hC, hD, hE]

@[simp] private theorem quotFile_B (s : File) (a c d e : ℕ) : quotFile s a c d e B = s B := rfl
@[simp] private theorem quotFile_H (s : File) (a c d e : ℕ) : quotFile s a c d e H = s H := rfl

@[simp] private theorem quotFile_reset (s : File) (a c d e a' c' d' e' : ℕ) :
    quotFile (quotFile s a c d e) a' c' d' e' = quotFile s a' c' d' e' := by
  funext p
  simp only [quotFile]
  split_ifs <;> rfl

private theorem quotFile_writeA (s : File) (a c d e a' : ℕ) :
    write (quotFile s a c d e) A a' = quotFile s a' c d e := by
  funext p
  simp [quotFile, write, Function.update_apply]; split_ifs <;> rfl

private theorem quotFile_writeC (s : File) (a c d e c' : ℕ) :
    write (quotFile s a c d e) C c' = quotFile s a c' d e := by
  funext p
  by_cases hp : p = A
  · subst p; rfl
  · simp [quotFile, write, Function.update_apply, hp]; split_ifs <;> rfl

private theorem quotFile_writeD (s : File) (a c d e d' : ℕ) :
    write (quotFile s a c d e) D d' = quotFile s a c d' e := by
  funext p
  by_cases hp : p = A
  · subst p; rfl
  · by_cases hc : p = C
    · subst p; rfl
    · simp [quotFile, write, Function.update_apply, hp, hc]; split_ifs <;> rfl

private theorem quotFile_writeE (s : File) (a c d e e' : ℕ) :
    write (quotFile s a c d e) E e' = quotFile s a c d e' := by
  funext p
  by_cases hp : p = A
  · subst p; rfl
  · by_cases hc : p = C
    · subst p; rfl
    · by_cases hd : p = D
      · subst p; rfl
      · simp [quotFile, write, Function.update_apply, hp, hc, hd]; split_ifs <;> rfl

private theorem trial {code : Array RomOp} {pc : ℕ} (h : QuotLayout code pc)
    (s : File) (c d a e : ℕ) :
    if d ≤ a then
      Advances code (pc + 11, quotFile s a c d e)
        (pc + 15, quotFile s (a - d) c 0 (e + d))
    else Advances code (pc + 11, quotFile s a c d e)
      (pc + 17, quotFile s 0 c (d - a - 1) (e + a)) := by
  induction d generalizing a e with
  | zero =>
    simpa using Relation.TransGen.single (step_dec_zero h.takeD (show quotFile s a c 0 e D = 0 by simp))
  | succ d ih =>
    have popD : Step code (pc + 11, quotFile s a c (d + 1) e) (pc + 12, quotFile s a c d e) := by
      simpa [quotFile_writeD] using
        (step_dec_pos h.takeD (s := quotFile s a c (d + 1) e) (by simp))
    cases a with
    | zero =>
      simpa using (Relation.TransGen.single popD).tail
        (step_dec_zero h.takeA (show quotFile s 0 c d e A = 0 by simp))
    | succ a =>
      have popA : Step code (pc + 12, quotFile s (a + 1) c d e) (pc + 13, quotFile s a c d e) := by
        simpa [quotFile_writeA] using
          (step_dec_pos h.takeA (s := quotFile s (a + 1) c d e) (by simp))
      have incE : Step code (pc + 13, quotFile s a c d e) (pc + 14, quotFile s a c d (e + 1)) := by
        simpa [quotFile_writeE] using step_inc h.incE (quotFile s a c d e)
      have path := ((Relation.TransGen.single popD).tail popA |>.tail incE).tail
        (step_jump h.backInner (quotFile s a c d (e + 1)))
      have rest := ih a (e + 1)
      by_cases hd : d ≤ a
      · have le : d + 1 ≤ a + 1 := by omega
        have sum : e + 1 + d = e + (d + 1) := by omega
        rw [ite_eq_left hd, sum] at rest
        rw [ite_eq_left le, show a + 1 - (d + 1) = a - d by omega]
        exact path.trans rest
      · have nle : ¬d + 1 ≤ a + 1 := by omega
        have sum : e + 1 + a = e + (a + 1) := by omega
        rw [ite_eq_right hd, sum] at rest
        rw [ite_eq_right nle, show d + 1 - (a + 1) - 1 = d - a - 1 by omega]
        exact path.trans rest

private theorem quotCore_prepare {code : Array RomOp} {pc : ℕ} (h : QuotLayout code pc)
    (s : File) (hh : s H = 0) :
    Advances code (pc, s) (pc + 11, quotFile s (s A) (s C) (s B) 0) := by
  have copy := run_clone h.copy (by decide) (by decide) (by decide) s hh
  have clr := run_clear h.clearE (write s D (s B))
  have e : write (write s D (s B)) E 0 = quotFile s (s A) (s C) (s B) 0 := by
    funext p
    simp only [quotFile, write, Function.update_apply]
    split_ifs <;> subst_vars <;> (first | rfl | contradiction)
  rw [e] at clr
  exact copy.trans clr

private theorem quotCore_run {code : Array RomOp} {pc : ℕ} (h : QuotLayout code pc)
    (s : File) (hh : s H = 0) (hb : 0 < s B) :
    let r := s A % s B
    Advances code (pc, s) (pc + 20, quotFile s r (s C + s A / s B) (s B - r - 1) 0) := by
  dsimp
  have prepared := quotCore_prepare h s hh
  have attempt := trial h s (s C) (s B) (s A) 0
  by_cases le : s B ≤ s A
  · simp only [ite_eq_left le, Nat.zero_add] at attempt
    let t := quotFile s (s A - s B) (s C + 1) 0 (s B)
    have incQ : Step code (pc + 15, quotFile s (s A - s B) (s C) 0 (s B)) (pc + 16, t) := by
      simpa [t, quotFile_writeC] using step_inc h.incC (quotFile s (s A - s B) (s C) 0 (s B))
    have path := ((prepared.trans attempt).tail incQ).tail (step_jump h.backOuter t)
    have hth : t H = 0 := by simp [t, hh]
    have htb : 0 < t B := by simpa [t] using hb
    have step := quotCore_run h t hth htb
    have quot : s C + 1 + (s A - s B) / s B = s C + s A / s B := by
      rw [Nat.div_eq_sub_div hb le]
      omega
    simp only [t, quotFile_A, quotFile_B, quotFile_C, quotFile_reset] at step
    rw [← Nat.mod_eq_sub_mod le, quot] at step
    exact path.trans step
  · have lt : s A < s B := Nat.lt_of_not_ge le
    simp only [ite_eq_right le, Nat.zero_add] at attempt
    have restore := run_move h.restore (by decide) (quotFile s 0 (s C) (s B - s A - 1) (s A))
    simp only [moveOut, quotFile_writeE, quotFile_writeA, quotFile_A, quotFile_E,
      Nat.zero_add] at restore
    rw [Nat.mod_eq_of_lt lt, Nat.div_eq_of_lt lt, Nat.add_zero]
    exact (prepared.trans attempt).trans restore
termination_by s A
decreasing_by simp; omega

theorem run_quot {code : Array RomOp} {pc : ℕ} (h : RowsAt code pc (quotRows pc))
    (s : File) (hh : s H = 0) (hb : 0 < s B) :
    let r := s A % s B
    Advances code (pc, s) (pc + 22, quotFile s r (s A / s B) (s B - r - 1) 0) := by
  obtain ⟨clr, core⟩ := RowsAt.append.mp h
  rw [Block.rows_length] at core
  have start := run_clear clr s
  have step := quotCore_run (quotCore_layout core) (write s C 0)
    (by simpa [write_other _ (show H ≠ C by decide)] using hh)
    (by simpa [write_other _ (show B ≠ C by decide)] using hb)
  have same : ∀ a c d e, quotFile (write s C 0) a c d e = quotFile s a c d e := by
    intro a c d e
    funext p
    simp only [quotFile, write, Function.update_apply]
    split_ifs <;> rfl
  simp only [same, write_same, write_other _ (show A ≠ C by decide),
    write_other _ (show B ≠ C by decide), Nat.zero_add] at step
  exact start.trans step

/-- A zero divisor keeps taking a complete trial of length zero, increasing
the quotient each time. Thus the emitted program cannot return or halt. -/
theorem quot_zero_no_eval {code : Array RomOp} {pc : ℕ}
    (h : RowsAt code pc (quotRows pc)) (s : File) (hh : s H = 0) (zero : s B = 0)
    (t : State) : t ∉ StateTransition.eval (next code) (pc, s) := by
  obtain ⟨clr, core⟩ := RowsAt.append.mp h
  rw [Block.rows_length] at core
  have layout := quotCore_layout core
  have start := run_clear clr s
  have outsideH : H ≠ C := by decide
  have outsideB : B ≠ C := by decide
  let loopPC := pc + (clear C).size
  let I (x : State) := x.1 = loopPC ∧ x.2 H = 0 ∧ x.2 B = 0
  have hstart : I (loopPC, write s C 0) := by simp [I, hh, zero, outsideH, outsideB]
  have iterateTrial : ∀ x, I x → ∃ y, I y ∧ Advances code x y := by
    rintro ⟨addr, r⟩ ⟨ha, hrH, hrB⟩
    change addr = loopPC at ha
    subst addr
    change r H = 0 at hrH
    change r B = 0 at hrB
    have prepared := quotCore_prepare layout r hrH
    have attempt := trial layout r (r C) 0 (r A) 0
    simp only [Nat.zero_le, ite_true, Nat.sub_zero, Nat.add_zero] at attempt
    rw [hrB] at prepared
    let out := quotFile r (r A) (r C + 1) 0 0
    have incQ : Step code (loopPC + 15, quotFile r (r A) (r C) 0 0) (loopPC + 16, out) := by
      simpa [out, quotFile_writeC] using step_inc layout.incC (quotFile r (r A) (r C) 0 0)
    exact ⟨(loopPC, out), by simp [I, out, hrH, hrB],
      ((prepared.trans attempt).tail incQ).tail (step_jump layout.backOuter out)⟩
  have diverges := no_eval_of_advances I iterateTrial (b := t) hstart
  rwa [← StateTransition.reaches_eval start.to_reflTransGen] at diverges


end Lowering
end LocalField

