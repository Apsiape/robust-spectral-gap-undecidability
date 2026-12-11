import ChainGap.Numbering

/-! Correctness of installing initial counters and of numeric instruction
labels. A rejecting halt translates to an explicit infinite loop. -/
namespace ChainGap
open RobustGap StateTransition

def relativeInstr {d : ℕ} (M : Fin d → CMInstr (Fin d)) (i : Fin d) : ℕ × ℕ × ℕ :=
  match M i with
  | .incA q => (1, q, 0)
  | .incB q => (2, q, 0)
  | .decA q r => (3, q, r)
  | .decB q r => (4, q, r)
  | .accept => (0, 0, 0)
  | .reject => (1, i, 0)

def bodyOf {d : ℕ} (M : Fin d → CMInstr (Fin d)) : List (ℕ × ℕ × ℕ) :=
  List.ofFn (relativeInstr M)

def blankProgram {d : ℕ} (M : Fin d → CMInstr (Fin d)) (entry : Fin d) (p : ℕ) : ℕ :=
  assemble (bodyOf M) entry p

def encodeConfig {d : ℕ} (p : ℕ) (s : Fin d × ℕ × ℕ) : ℕ × ℕ × ℕ :=
  (p + s.1, s.2)

private theorem bodyLegal {d : ℕ} (M : Fin d → CMInstr (Fin d)) :
    ∀ ins ∈ bodyOf M, ins.1 < 8 ∧ ins.2.1 < (bodyOf M).length ∧ ins.2.2 < (bodyOf M).length := by
  intro ins hi
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hi
  have hd : 0 < d := i.pos
  simp only [bodyOf, List.length_ofFn, relativeInstr]
  cases M i <;> simp <;> omega

theorem blankProgram_positive {d : ℕ} (M : Fin d → CMInstr (Fin d)) (entry : Fin d)
    (p : ℕ) : 0 < blankProgram M entry p := by
  have h (t x : ℕ) (ht : 0 < t) : 0 < attachPrefix t x := by
    cases t with
    | zero => omega
    | succ t => rw [attachPrefix]; omega
  unfold blankProgram assemble
  exact h (p + (bodyOf M).length + 2 - 1) _ (by omega)

theorem blankProgram_primrec {d : ℕ} (M : Fin d → CMInstr (Fin d)) (entry : Fin d) :
    Primrec (blankProgram M entry) := assemble_primrec _ _

private theorem numericStepPrefix {d : ℕ} (M : Fin d → CMInstr (Fin d)) (entry : Fin d)
    (p j : ℕ) (hj : j < p) :
    counterInstr (blankProgram M entry p) j =
      .incA (if j + 1 = p then p + entry else j + 1) := by
  have h := assemble_reads (bodyOf M) entry.val p j
    (by simpa [bodyOf] using entry.isLt) (by simp [bodyOf]; omega) (bodyLegal M)
  simpa [blankProgram, numeral, hj, numericInstr] using h

private theorem numericStepSuffix {d : ℕ} (M : Fin d → CMInstr (Fin d)) (entry : Fin d)
    (p : ℕ) (i : Fin d) :
    counterInstr (blankProgram M entry p) (p + i.val) =
      let e := relativeInstr M i
      numericInstr e.1 (p + e.2.1) (p + e.2.2) := by
  have h := assemble_reads (bodyOf M) entry.val p (p + i.val)
    (by simpa [bodyOf] using entry.isLt) (by simp [bodyOf]) (bodyLegal M)
  have hp : ¬ p + i.val < p := by omega
  simpa [blankProgram, numeral, hp, bodyOf, List.getD_eq_getElem?_getD] using h

private theorem reachesEntry {d : ℕ} (M : Fin d → CMInstr (Fin d)) (entry : Fin d)
    (p : ℕ) (hp : 0 < p) :
    Reaches (cmStep (counterInstr (blankProgram M entry p))) blank (p + entry, p, 0) := by
  suffices h : ∀ j ≤ p, Reaches (cmStep (counterInstr (blankProgram M entry p))) blank
      ((if j = p then p + entry else j), j, 0) by simpa using h p le_rfl
  intro j hj
  induction j with
  | zero =>
    rw [ite_eq_right (show 0 ≠ p by omega)]
    exact Relation.ReflTransGen.refl
  | succ j ih =>
    have hl : j < p := by omega
    have h := ih hl.le
    rw [ite_eq_right (Nat.ne_of_lt hl)] at h
    apply h.tail
    simp only [cmStep, numericStepPrefix M entry p j hl, Option.mem_def]

def boundedAccept {d : ℕ} (M : Fin d → CMInstr (Fin d)) : ℕ → Fin d × ℕ × ℕ → Bool
  | 0, _ => false
  | k + 1, s =>
    match cmStep M s with
    | some s' => boundedAccept M k s'
    | none => match M s.1 with | .accept => true | _ => false

private theorem boundedReject {d : ℕ} (M : Fin d → CMInstr (Fin d)) (q : Fin d)
    (hr : M q = .reject) (k a b : ℕ) : boundedAccept M k (q,a,b) = false := by
  cases k <;> simp [boundedAccept, cmStep, hr]

theorem numericSimulation {d : ℕ} (M : Fin d → CMInstr (Fin d)) (entry : Fin d)
    (p fuel : ℕ) (s : Fin d × ℕ × ℕ) :
    boundedStop (cmStep (counterInstr (blankProgram M entry p))) fuel (encodeConfig p s) =
      boundedAccept M fuel s := by
  induction fuel generalizing s with
  | zero => rfl
  | succ fuel ih =>
    obtain ⟨q,a,b⟩ := s
    have prev (q' : Fin d) (a' b' : ℕ) := ih (q',a',b')
    cases hm : M q with
    | incA q' =>
      simpa [boundedStop, boundedAccept, encodeConfig, relativeInstr, numericStepSuffix,
        numericInstr, cmStep, hm] using prev q' (a+1) b
    | incB q' =>
      simpa [boundedStop, boundedAccept, encodeConfig, relativeInstr, numericStepSuffix,
        numericInstr, cmStep, hm] using prev q' a (b+1)
    | decA q' r =>
      by_cases h : a = 0
      · simpa [boundedStop, boundedAccept, encodeConfig, relativeInstr, numericStepSuffix,
          numericInstr, cmStep, hm, h] using prev r a b
      · simpa [boundedStop, boundedAccept, encodeConfig, relativeInstr, numericStepSuffix,
          numericInstr, cmStep, hm, h] using prev q' (a-1) b
    | decB q' r =>
      by_cases h : b = 0
      · simpa [boundedStop, boundedAccept, encodeConfig, relativeInstr, numericStepSuffix,
          numericInstr, cmStep, hm, h] using prev r a b
      · simpa [boundedStop, boundedAccept, encodeConfig, relativeInstr, numericStepSuffix,
          numericInstr, cmStep, hm, h] using prev q' a (b-1)
    | accept =>
      simp [boundedStop, boundedAccept, encodeConfig, relativeInstr, numericStepSuffix,
        numericInstr, cmStep, hm]
    | reject =>
      simpa [boundedStop, boundedAccept, encodeConfig, relativeInstr, numericStepSuffix,
        numericInstr, cmStep, hm, boundedReject M q hm] using prev q (a+1) b

private theorem boundedAccept_sound {d : ℕ} (M : Fin d → CMInstr (Fin d)) (fuel : ℕ)
    (s : Fin d × ℕ × ℕ) (hs : boundedAccept M fuel s = true) :
    ∃ t, Reaches (cmStep M) s t ∧ M t.1 = .accept := by
  induction fuel generalizing s with
  | zero => simp [boundedAccept] at hs
  | succ fuel ih =>
    cases h : cmStep M s with
    | none =>
      refine ⟨s, Relation.ReflTransGen.refl, ?_⟩
      cases hl : M s.1 <;> simp [boundedAccept, h, hl] at hs ⊢
    | some next =>
      obtain ⟨t, ht, ha⟩ := ih next (by simpa [boundedAccept, h] using hs)
      exact ⟨t, ht.head h, ha⟩

private theorem boundedAccept_complete {d : ℕ} (M : Fin d → CMInstr (Fin d))
    {s t : Fin d × ℕ × ℕ} (h : Reaches (cmStep M) s t) (ht : M t.1 = .accept) :
    ∃ fuel, boundedAccept M fuel s = true := by
  change Relation.ReflTransGen (fun x y => cmStep M x = some y) s t at h
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl =>
    obtain ⟨q,a,b⟩ := t
    exact ⟨1, by simp [boundedAccept, cmStep, ht]⟩
  | head step traveled ih =>
    obtain ⟨fuel,hfuel⟩ := ih
    exact ⟨fuel+1, by simp [boundedAccept, step, hfuel]⟩

theorem blankProgram_accepts {d : ℕ} (M : Fin d → CMInstr (Fin d)) (entry : Fin d)
    (p : ℕ) (hp : 0 < p) : halts (blankProgram M entry p) ↔ CMAccepts M entry p 0 := by
  have reach := reaches_eval (reachesEntry M entry p hp)
  constructor
  · rintro ⟨_, hh⟩
    rw [reach] at hh
    obtain ⟨fuel, hastop⟩ := boundedStop_complete _ hh
    have h : boundedAccept M fuel (entry,p,0) = true := by
      rw [← numericSimulation M entry p]
      exact hastop fuel le_rfl
    obtain ⟨⟨q,a,b⟩, hq, ha⟩ := boundedAccept_sound M fuel _ h
    exact ⟨q,a,b,hq,ha⟩
  · rintro ⟨q,a,b,hr,ha⟩
    obtain ⟨fuel,hfuel⟩ := boundedAccept_complete M hr ha
    refine ⟨blankProgram_positive M entry p, ?_⟩
    rw [reach]
    apply boundedStop_sound _ fuel
    rw [← hfuel, ← numericSimulation M entry p]
    rfl

end ChainGap
