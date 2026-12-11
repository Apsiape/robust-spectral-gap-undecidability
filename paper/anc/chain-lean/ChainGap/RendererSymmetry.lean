import ChainGap.WindowEncoding

/-! Symmetry of the pad and selector terms of the four-site renderer. -/
namespace ChainGap
open RobustGap

private theorem simulator_pos : 0 < simulatorDimension := by
  unfold simulatorDimension
  positivity

private theorem simulator_lt (a : ℕ) : simulator a < simulatorDimension :=
  Nat.mod_lt _ simulator_pos

private theorem letter_lt (a : ℕ) : letter a < 4 :=
  Nat.mod_lt _ (by decide)

private theorem decode_dataLabel (x m l : ℕ) (hx : x < simulatorDimension) (hl : l < 4) :
    simulator (dataLabel x m l) = x ∧ marking (dataLabel x m l) = m ∧
    letter (dataLabel x m l) = l := by
  have hdiv : (dataLabel x m l - 2) / simulatorDimension = 4*m+l := by
    rw [dataLabel, Nat.add_assoc, Nat.add_sub_cancel_left,
      Nat.add_mul_div_right _ _ simulator_pos, Nat.div_eq_of_lt hx, Nat.zero_add]
  refine ⟨?_, ?_, ?_⟩
  · rw [simulator, dataLabel, Nat.add_assoc, Nat.add_sub_cancel_left,
      Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hx]
  · rw [marking, Nat.mul_comm 4 _, ← Nat.div_div_eq_div_mul, hdiv]
    rw [Nat.mul_add_div (by decide), Nat.div_eq_of_lt hl, Nat.add_zero]
  · rw [letter, hdiv, Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hl]

private theorem encode_data (a : ℕ) (ha : 2 ≤ a) :
    dataLabel (simulator a) (marking a) (letter a) = a := by
  have h : 2 + (a-2) = a := by omega
  have hm : marking a = ((a - 2) / simulatorDimension) / 4 := by
    rw [marking, Nat.div_div_eq_div_mul, Nat.mul_comm]
  rw [dataLabel, hm, letter, simulator, Nat.add_comm (4 * _), Nat.mod_add_div, Nat.add_assoc,
    Nat.mul_comm ((a - 2) / simulatorDimension), Nat.mod_add_div, h]

private theorem change_reads (w : Word) (i : Fin 4) (l : ℕ) (hl : l < 4) :
    simulator (changedLetter w i l i) = simulator (w i) ∧
    marking (changedLetter w i l i) = marking (w i) ∧ letter (changedLetter w i l i) = l := by
  simpa only [changedLetter, Function.update_self] using
    decode_dataLabel (simulator (w i)) (marking (w i)) l (simulator_lt _) hl

private theorem change_other (w : Word) (i j : Fin 4) (l : ℕ) (h : j ≠ i) :
    changedLetter w i l j = w j := Function.update_of_ne h _ _

private theorem change_isData (w : Word) (i : Fin 4) (l : ℕ) : 2 ≤ changedLetter w i l i := by
  simp only [changedLetter, Function.update_self, dataLabel]
  omega

private theorem change_back (w : Word) (i : Fin 4) (l : ℕ) (hd : 2 ≤ w i) (hl : l < 4) :
    changedLetter (changedLetter w i l) i (letter (w i)) = w := by
  have ⟨hs, hm, _⟩ := change_reads w i l hl
  change Function.update (changedLetter w i l) i
    (dataLabel (simulator (changedLetter w i l i)) (marking (changedLetter w i l i)) (letter (w i))) = w
  rw [hs, hm, encode_data _ hd]
  unfold changedLetter
  rw [Function.update_idem, Function.update_eq_self]

private theorem diagonal_symm (F : Word → ℚ) (r c : Word) :
    deltaEntry r c (F c) = deltaEntry c r (F r) := by
  by_cases h : r = c
  · subst r; rfl
  · simp [deltaEntry, h, Ne.symm h]

private def lineWeight (k : ℕ) (closed : Bool) (a b : ℕ) : ℚ :=
  sign (b ≠ a) * if closed then zPrice k ^ (4 - b - (a - 2)) / (1 + zPrice k ^ 2)
    else 1 / 2

private theorem lineWeight_symm (k : ℕ) (closed : Bool) (a b : ℕ) (ha : 2 ≤ a) (hb : 2 ≤ b) :
    lineWeight k closed a b = lineWeight k closed b a := by
  have he : 4 - b - (a - 2) = 4 - a - (b - 2) := by omega
  unfold lineWeight
  rw [he]
  by_cases h : a = b <;> simp [sign, h, Ne.symm]

private theorem line_entry (k : ℕ) (closed : Bool) (r c : Word) (i : Fin 4) :
    lineEntry k closed r c i =
      if 2 ≤ letter (c i) ∧ 2 ≤ letter (r i) ∧
          r = changedLetter c i (letter (r i)) then lineWeight k closed (letter (c i)) (letter (r i))
        else 0 := by
  by_cases hc : letter (c i) < 2
  · simp [lineEntry, hc, show ¬ 2 ≤ letter (c i) by omega]
  simp only [lineEntry, hc, ite_false, show 2 ≤ letter (c i) by omega, true_and]
  change (∑ b : Fin 2, deltaEntry r (changedLetter c i (b.val + 2))
    (lineWeight k closed (letter (c i)) (b.val + 2))) = _
  by_cases h : 2 ≤ letter (r i) ∧ r = changedLetter c i (letter (r i))
  · rw [ite_eq_left h]
    let a : Fin 2 := ⟨letter (r i) - 2, by have := letter_lt (r i); omega⟩
    have ha : a.val + 2 = letter (r i) := by dsimp [a]; omega
    rw [Finset.sum_eq_single a]
    · rw [ha, deltaEntry, ite_eq_left h.2]
    · intro b _ hb
      apply ite_eq_right
      intro e
      have he := (change_reads c i (b.val+2) (by omega)).2.2
      have hr : letter (r i) = b.val + 2 := by rw [e, he]
      apply hb
      apply Fin.ext
      omega
    · simp
  · rw [ite_eq_right h]
    apply Finset.sum_eq_zero
    intro b _
    apply ite_eq_right
    intro e
    have he := (change_reads c i (b.val+2) (by omega)).2.2
    have hr : letter (r i) = b.val + 2 := by rw [e, he]
    apply h
    exact ⟨by omega, by simpa only [hr] using e⟩

private theorem headData (x : ℕ) (h : 2 ≤ letter x) : 2 ≤ x := by
  by_contra! hx
  have hzero : x - 2 = 0 := by omega
  simp [letter, hzero] at h

theorem lineEntry_symmetric (k : ℕ) (closed : Bool) (r c : Word) (i : Fin 4) :
    lineEntry k closed r c i = lineEntry k closed c r i := by
  have swap (r c : Word) :
      (2 ≤ letter (c i) ∧ 2 ≤ letter (r i) ∧ r = changedLetter c i (letter (r i))) →
      (2 ≤ letter (r i) ∧ 2 ≤ letter (c i) ∧ c = changedLetter r i (letter (c i))) := by
    rintro ⟨hc, hr, e⟩
    exact ⟨hr, hc, by
      conv_rhs => rw [e]
      exact (change_back c i _ (headData _ hc) (letter_lt _)).symm⟩
  rw [line_entry, line_entry]
  by_cases h : 2 ≤ letter (c i) ∧ 2 ≤ letter (r i) ∧ r = changedLetter c i (letter (r i))
  · rw [ite_eq_left h, ite_eq_left (swap r c h)]
    exact lineWeight_symm _ _ _ _ h.1 h.2.1
  · rw [ite_eq_right h, ite_eq_right (fun h' => h (swap c r h'))]

private theorem guardedLine_symm (p : Word → Prop) [DecidablePred p]
    (stable : ∀ w l, p w → l < 4 → p (changedLetter w i l))
    (k : ℕ) (closed : Bool) (r c : Word) :
    (if p c then lineEntry k closed r c i else 0) =
      (if p r then lineEntry k closed c r i else 0) := by
  have disabled (r c : Word) (hc : p c) (hr : ¬ p r) : lineEntry k closed r c i = 0 := by
    rw [line_entry, ite_eq_right]
    rintro ⟨_, _, h⟩
    exact hr (h ▸ stable c (letter (r i)) hc (letter_lt _))
  by_cases hc : p c <;> by_cases hr : p r
  · simpa only [hc, hr, ite_true] using lineEntry_symmetric k closed r c i
  · simpa only [hc, hr, ite_true, ite_false] using disabled r c hc hr
  · simpa only [hc, hr, ite_true, ite_false] using (disabled c r hr hc).symm
  · simp only [hc, hr, ite_false]

theorem padEntry_symmetric (r c : Word) : padEntry r c = padEntry c r := by
  exact diagonal_symm (fun w => (2 : ℚ) ^ 50 *
    ((if w 0 = 0 then -1 else if w 0 = 1 then 2 else 0) +
      (if w 3 = 1 then -1 else if w 3 = 0 then 2 else 0))) r c

theorem unitEntry_symmetric (k : ℕ) (r c : Word) (i : Fin 4) :
    unitEntry k r c i = unitEntry k c r i := by
  by_cases h : r = c
  · subst r; rfl
  have line (r c : Word) (h : r ≠ c) : unitEntry k r c i =
      (if 2 ≤ c i ∧ marking (c i) ≠ 0 then lineEntry k false r c i else 0) / 4 := by
    by_cases hd : c i < 2
    · simp [unitEntry, hd, show ¬2 ≤ c i by omega]
    · simp [unitEntry, hd, show 2 ≤ c i by omega, deltaEntry, h]
  rw [line r c h, line c r (Ne.symm h)]
  congr 1
  apply guardedLine_symm (fun w => 2 ≤ w i ∧ marking (w i) ≠ 0)
  intro w l hw hl
  exact ⟨change_isData w i l, by rw [(change_reads w i l hl).2.1]; exact hw.2⟩

private def changePair (w : Word) (i j : Fin 4) (x y : ℕ) : Word :=
  changedLetter (changedLetter w i x) j y

private theorem changePair_left (w : Word) (i j : Fin 4) (x y : ℕ)
    (hij : i ≠ j) (hx : x < 4) :
    2 ≤ changePair w i j x y i ∧ letter (changePair w i j x y i) = x := by
  rw [changePair, change_other _ _ _ _ hij]
  exact ⟨change_isData _ _ _, (change_reads w i x hx).2.2⟩

private theorem changePair_right (w : Word) (i j : Fin 4) (x y : ℕ)
    (hij : i ≠ j) (hy : y < 4) :
    2 ≤ changePair w i j x y j ∧ letter (changePair w i j x y j) = y ∧
      marking (changePair w i j x y j) = marking (w j) := by
  have ⟨_, hm, hl⟩ := change_reads (changedLetter w i x) j y hy
  rw [change_other _ _ _ _ hij.symm] at hm
  exact ⟨change_isData _ _ _, hl, hm⟩

private theorem change_comm (w : Word) (i j : Fin 4) (x y : ℕ) (hij : i ≠ j) :
    changedLetter (changedLetter w i x) j y = changedLetter (changedLetter w j y) i x := by
  have hj := change_other w i j x hij.symm
  have hi := change_other w j i y hij
  unfold changedLetter at *
  rw [hi, hj, Function.update_comm hij]

private theorem changePair_back (w : Word) (i j : Fin 4) (x y : ℕ) (hij : i ≠ j)
    (hi : 2 ≤ w i) (hj : 2 ≤ w j) (hx : x < 4) (hy : y < 4) :
    changePair (changePair w i j x y) i j (letter (w i)) (letter (w j)) = w := by
  unfold changePair
  rw [change_comm (changedLetter w i x) j i y (letter (w i)) hij.symm, change_back _ _ _ hi hx,
    change_back _ _ _ hj hy]

private theorem paired_delta (p q : Word → Prop) [DecidablePred p] [DecidablePred q]
    (f g : Word → Word) (forward : ∀ w, p w → q (f w) ∧ g (f w) = w)
    (backward : ∀ w, q w → p (g w) ∧ f (g w) = w)
    (a : ℚ) (r c : Word) :
    (if p c then deltaEntry r (f c) a else 0) = (if q r then deltaEntry c (g r) a else 0) := by
  have e : p c ∧ r = f c ↔ q r ∧ c = g r := by
    constructor
    · rintro ⟨h,rfl⟩
      exact ⟨(forward _ h).1, (forward _ h).2.symm⟩
    · rintro ⟨h,rfl⟩
      exact ⟨(backward _ h).1, (backward _ h).2.symm⟩
  simpa only [deltaEntry, ite_and] using if_congr e rfl rfl

private def unmarkedPair (i j : Fin 4) (w : Word) : Prop :=
  2 ≤ w i ∧ 2 ≤ w j ∧ marking (w j) = 0

private instance (i j : Fin 4) (w : Word) : Decidable (unmarkedPair i j w) := by
  unfold unmarkedPair
  infer_instance

private theorem guardedMove_symm (r c : Word) (h : r ≠ c) (i j : Fin 4) (hij : i ≠ j)
    (b : Fin 2) :
    (if unmarkedPair i j c then moveEntry r c i j b else 0) =
      (if unmarkedPair i j r then moveEntry c r i j b else 0) := by
  let head := b.val + 2
  let p := fun w => unmarkedPair i j w ∧ letter (w i) = head ∧ letter (w j) = 1
  let q := fun w => unmarkedPair i j w ∧ letter (w i) = 0 ∧ letter (w j) = head
  let f := fun w => changePair w i j 0 head
  let g := fun w => changePair w i j head 1
  let a : ℚ := -(1 / 2 ^ b.val)
  have hh : head < 4 := by dsimp [head]; omega
  have forward (w : Word) (hw : p w) : q (f w) ∧ g (f w) = w := by
    obtain ⟨⟨hi, hj, hm⟩, hl, hr⟩ := hw
    have ⟨hi', hl'⟩ := changePair_left w i j 0 head hij (by decide)
    have ⟨hj', hr', hm'⟩ := changePair_right w i j 0 head hij hh
    refine ⟨⟨⟨hi', hj', hm'.trans hm⟩, hl', hr'⟩, ?_⟩
    dsimp only [g, f]
    simpa only [hl, hr] using changePair_back w i j 0 head hij hi hj (by decide) hh
  have backward (w : Word) (hw : q w) : p (g w) ∧ f (g w) = w := by
    obtain ⟨⟨hi, hj, hm⟩, hl, hr⟩ := hw
    have ⟨hi', hl'⟩ := changePair_left w i j head 1 hij hh
    have ⟨hj', hr', hm'⟩ := changePair_right w i j head 1 hij (by decide)
    refine ⟨⟨⟨hi', hj', hm'.trans hm⟩, hl', hr'⟩, ?_⟩
    dsimp only [g, f]
    simpa only [hl, hr] using changePair_back w i j head 1 hij hi hj hh (by decide)
  have eq (r c : Word) (h : r ≠ c) :
      (if unmarkedPair i j c then moveEntry r c i j b else 0) =
        (if p c then deltaEntry r (f c) a else 0) +
        (if q c then deltaEntry r (g c) a else 0) := by
    by_cases hdata : unmarkedPair i j c
    · by_cases hl : letter (c i) = head ∧ letter (c j) = 1 <;>
        by_cases hr : letter (c i) = 0 ∧ letter (c j) = head
      · have hh' : head ≠ 0 := by dsimp [head]; omega
        exact (hh' (hl.1.symm.trans hr.1)).elim
      · simp only [hdata, ite_true, p, q, hl, true_and]
        simp [moveEntry, ← show head = b.val + 2 from rfl, hl, deltaEntry, h, f, a, changePair]
      · simp only [hdata, p, q, hr, true_and, ite_true]
        simp [moveEntry, ← show head = b.val + 2 from rfl, hr, deltaEntry, h, g, a, changePair]
      · simp [moveEntry, ← show head = b.val + 2 from rfl, p, q, hdata, hl, hr]
    · simp [p, q, hdata]
  rw [eq r c h, eq c r h.symm, paired_delta p q f g forward backward a r c,
    paired_delta q p g f backward forward a r c, add_comm]

theorem pairEntry_symmetric (k : ℕ) (r c : Word) (i : Fin 3) :
    pairEntry k r c i = pairEntry k c r i := by
  by_cases h : r = c
  · subst r; rfl
  let l : Fin 4 := i.castSucc
  let j : Fin 4 := i.succ
  have hlj : l ≠ j := by
    intro e
    have := congrArg Fin.val e
    simp [l, j] at this
  let marked := fun w : Word => 2 ≤ w l ∧ 2 ≤ w j ∧ marking (w j) ≠ 0
  have eq (r c : Word) (h : r ≠ c) : pairEntry k r c i =
      ((if marked c then lineEntry k true r c l else 0) +
        ∑ b : Fin 2, if unmarkedPair l j c then moveEntry r c l j b else 0) / 3 := by
    by_cases ha : c l < 2 <;> by_cases hb : c j < 2
    · simp [pairEntry, ← show l = i.castSucc from rfl, ← show j = i.succ from rfl, marked,
        unmarkedPair, ha, deltaEntry, h, show ¬2 ≤ c l by omega]
    · simp [pairEntry, ← show l = i.castSucc from rfl, ← show j = i.succ from rfl, marked,
        unmarkedPair, ha, deltaEntry, h, show ¬2 ≤ c l by omega]
    · simp [pairEntry, ← show l = i.castSucc from rfl, ← show j = i.succ from rfl, marked,
        unmarkedPair, hb, deltaEntry, h, show ¬2 ≤ c j by omega]
    · have hea : 2 ≤ c l := by omega
      have heb : 2 ≤ c j := by omega
      by_cases hm : marking (c j) = 0 <;>
        simp [pairEntry, ← show l = i.castSucc from rfl, ← show j = i.succ from rfl, marked,
          unmarkedPair, ha, hb, hea, heb, hm, deltaEntry, h]
  rw [eq r c h, eq c r (Ne.symm h)]
  congr 1
  apply congrArg₂ (· + ·)
  · apply guardedLine_symm
    intro w v hw hv
    have same := change_other w l j v hlj.symm
    exact ⟨change_isData w l v, same.symm ▸ hw.2.1, by rw [same]; exact hw.2.2⟩
  · exact Finset.sum_congr rfl fun b _ => guardedMove_symm r c h l j hlj b

/-- The pad, on-site selector, and two-site selector contributions are real symmetric.
Only the simulator rows enter the remaining symmetry check. -/
theorem rawEntry_symmetry_from_queries
    (k : ℕ) (r c : Word)
    (h : ∀ (u i : Fin 4) (colour : Fin 7), queryEntry r c i (u.val + 1) colour.val =
      queryEntry c r i (u.val + 1) colour.val) :
    rawEntry k r c = rawEntry k c r := by
  unfold rawEntry
  rw [padEntry_symmetric, Finset.sum_congr rfl (fun u (_ : u ∈ Finset.univ) =>
      Finset.sum_congr rfl (fun i (_ : i ∈ Finset.univ) =>
        Finset.sum_congr rfl (fun b (_ : b ∈ Finset.univ) => h u i b))),
    Finset.sum_congr rfl (fun i (_ : i ∈ Finset.univ) => unitEntry_symmetric k r c i),
    Finset.sum_congr rfl (fun i (_ : i ∈ Finset.univ) => pairEntry_symmetric k r c i)]

/-- It suffices to prove symmetry of the simulator entries on physical labels. -/
theorem rawTable_hermitian_from_queries (k : ℕ)
    (h : ∀ (r c : BoxCfg localDimension 4 1) (u i : Fin 4) (colour : Fin 7),
      queryEntry (atSites r) (atSites c) i (u.val + 1) colour.val =
        queryEntry (atSites c) (atSites r) i (u.val + 1) colour.val) :
    (rawTable k).IsHermitian := by
  apply Matrix.IsHermitian.ext
  intro r c
  change star (↑(rawEntry k (atSites c) (atSites r)) : ℂ) =
    ↑(rawEntry k (atSites r) (atSites c))
  rw [star_ratCast, rawEntry_symmetry_from_queries k _ _ (h c r)]

/-- Simulator transitions preserve site types and the selector registers, as
well as the sites outside the queried window. -/
def SameQueryFrame (start width : ℕ) (r c : Word) : Prop :=
  ∀ j, if start ≤ (j : Fin 4).val ∧ j.val < start + width then
    2 ≤ r j ∧ 2 ≤ c j ∧ marking (r j) = marking (c j) ∧ letter (r j) = letter (c j)
  else r j = c j

theorem sameQueryFrame_symm {start width : ℕ} {r c : Word}
    (h : SameQueryFrame start width r c) : SameQueryFrame start width c r := by
  intro j
  specialize h j
  split_ifs at h ⊢
  · exact ⟨h.2.1, h.1, h.2.2.1.symm, h.2.2.2.symm⟩
  · exact h.symm

private theorem install_frame (c : Word) (i u Y : ℕ)
    (data : ∀ j : Fin 4, i ≤ j.val → j.val < i + u → 2 ≤ c j) :
    SameQueryFrame i u (install c i u Y) c := by
  intro j
  by_cases h : i ≤ j.val ∧ j.val < i + u
  · rw [ite_eq_left h]
    have hc := data j h.1 h.2
    let x := Y / 2 ^ (siteWidth * (j.val - i)) % simulatorDimension
    have hd := decode_dataLabel x (marking (c j)) (letter (c j))
      (Nat.mod_lt _ simulator_pos) (letter_lt _)
    rw [install, ite_eq_left h]
    have hdata : 2 ≤ dataLabel x (marking (c j)) (letter (c j)) := by
      unfold dataLabel
      omega
    exact ⟨hdata, hc, hd.2.1, hd.2.2⟩
  · rw [ite_eq_right h, install, ite_eq_right h]

private theorem queryData_of_guard (c : Word) (i u : ℕ)
    (h : (List.range u).any (fun j =>
      if hj : i + j < 4 then !(isData (c ⟨i+j,hj⟩)) else true) = false)
    (j : Fin 4) (hi : i ≤ j.val) (hj : j.val < i + u) : 2 ≤ c j := by
  have hmem : j.val - i ∈ List.range u := List.mem_range.mpr (by omega)
  have hd := List.any_eq_false.mp h (j.val-i) hmem
  have key : i + (j.val - i) = j.val := by omega
  simp only [key, dite_eq_left j.isLt] at hd
  change ¬ ((!isData (c j)) = true) at hd
  have yes : isData (c j) = true := by
    cases e : isData (c j)
    · exact (hd (by simp only [e, Bool.not_false])).elim
    · rfl
  exact of_decide_eq_true yes

theorem queryEntry_zero_of_frame (r c : Word) (i u colour : ℕ) (off : r ≠ c)
    (frame : ¬ SameQueryFrame i u r c) : queryEntry r c i u colour = 0 := by
  unfold queryEntry
  split
  · rfl
  · rename_i allowed
    have nondata : (List.range u).any (fun j =>
        if hj : i + j < 4 then !(isData (c ⟨i+j,hj⟩)) else true) = false :=
      Bool.eq_false_of_not_eq_true fun hn => allowed (Or.inr (Or.inr hn))
    have noInstall (Y : ℕ) : r ≠ install c i u Y := fun e =>
      frame (e ▸ install_frame c i u Y (queryData_of_guard c i u nondata))
    dsimp only
    simp only [deltaEntry, off, noInstall, ite_false, Finset.sum_const_zero,
      add_zero, ite_self, zero_div]

theorem queryEntry_symmetric_of_frame (r c : Word) (i u colour : ℕ)
    (frame : ¬ SameQueryFrame i u r c) :
    queryEntry r c i u colour = queryEntry c r i u colour := by
  by_cases h : r = c
  · subst r; rfl
  · rw [queryEntry_zero_of_frame _ _ _ _ _ h frame,
      queryEntry_zero_of_frame _ _ _ _ _ (Ne.symm h) (fun rev => frame (sameQueryFrame_symm rev))]

theorem rawEntry_symmetric_of_frame (k : ℕ) (r c : Word)
    (h : ∀ (u i : Fin 4), ¬ SameQueryFrame i (u.val + 1) r c) :
    rawEntry k r c = rawEntry k c r := by
  apply rawEntry_symmetry_from_queries
  intro u i colour
  exact queryEntry_symmetric_of_frame _ _ _ _ _ (h u i)

/-- Packed simulator coordinates determine the row of an installation when
the two words have the same selector labels and exterior. -/
theorem install_eq_iff_pack_eq (r c : Word) (i u Y : ℕ) (hi : i + u ≤ 4)
    (bound : Y < simulatorDimension ^ u) (frame : SameQueryFrame i u r c) :
    r = install c i u Y ↔ pack r i u = Y := by
  constructor
  · rintro rfl
    exact pack_install _ _ _ _ hi bound
  · intro hp
    funext j
    have same := frame j
    by_cases h : i ≤ j.val ∧ j.val < i+u
    · rw [ite_eq_left h] at same
      obtain ⟨hr, _, hm, hl⟩ := same
      let loc := j.val - i
      have hloc : loc < u := by dsimp [loc]; omega
      have heq : i + loc = j.val := by dsimp [loc]; omega
      have hij : i + loc < 4 := by rw [heq]; exact j.isLt
      have hfin : (⟨i+loc, hij⟩ : Fin 4) = j := Fin.ext heq
      have digit := pack_digit r i u loc hloc hij
      rw [hp, hfin] at digit
      rw [install, ite_eq_left h, digit, ← hm, ← hl, encode_data (r j) hr]
    · rw [ite_eq_right h] at same
      rw [install, ite_eq_right h]
      exact same

end ChainGap
