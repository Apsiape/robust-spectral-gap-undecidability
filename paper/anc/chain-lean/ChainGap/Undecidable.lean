import ChainGap.Simulation
import RobustGap.FiniteControl
import RobustGap.C3b

/-! Transfer the released finite two-counter interpreter to the chain's
literal positive-number format. -/
namespace ChainGap
open RobustGap StateTransition Relation

noncomputable section

private def controls : Set GRole := roleSet paperInterp regPrime paperClock

private theorem controlsClosed {q : GRole} (hq : q ∈ controls) {r : GRole}
    (hr : r ∈ (paperMachine q).targets) : r ∈ controls := by
  exact roleSet_closed paperInterp regPrime paperClock q hq r hr

private local instance : Fintype controls :=
  (roleSet_finite paperInterp regPrime paperClock).fintype

private def controlId : controls ≃ Fin (Fintype.card controls) := Fintype.equivFin controls

private def rootControl : controls :=
  ⟨gotoRole paperInterp 0, gotoRole_mem_roleSet paperInterp regPrime paperClock 0⟩

private def idx (q : GRole) : Fin (Fintype.card controls) := by
  classical
  exact if h : q ∈ controls then controlId ⟨q,h⟩ else controlId rootControl

private def role (i : Fin (Fintype.card controls)) : GRole := (controlId.symm i).val

private theorem role_idx {q : GRole} (h : q ∈ controls) : role (idx q) = q := by
  simp [idx, h, role]

private def compact : Fin (Fintype.card controls) → CMInstr (Fin (Fintype.card controls)) :=
  fun i => match paperMachine (role i) with
    | .incA x => .incA (idx x)
    | .incB x => .incB (idx x)
    | .decA x y => .decA (idx x) (idx y)
    | .decB x y => .decB (idx x) (idx y)
    | .accept => .accept
    | .reject => .reject

private def lift (x : Fin (Fintype.card controls) × ℕ × ℕ) : GRole × ℕ × ℕ :=
  (role x.1, x.2)

private theorem liftStep (x : Fin (Fintype.card controls) × ℕ × ℕ) :
    (cmStep compact x).map lift = cmStep paperMachine (lift x) := by
  obtain ⟨i,a,b⟩ := x
  have hi : role i ∈ controls := (controlId.symm i).property
  have target (q : GRole) (hq : q ∈ (paperMachine (role i)).targets) :
      role (idx q) = q := role_idx (controlsClosed hi hq)
  cases h : paperMachine (role i) with
  | incA q => simp [cmStep, compact, lift, h, target q (by simp [h, CMInstr.targets])]
  | incB q => simp [cmStep, compact, lift, h, target q (by simp [h, CMInstr.targets])]
  | decA q r =>
    have hq := target q (by simp [h, CMInstr.targets])
    have hr := target r (by simp [h, CMInstr.targets])
    by_cases ha : a = 0 <;> simp [cmStep, compact, lift, h, hq, hr, ha]
  | decB q r =>
    have hq := target q (by simp [h, CMInstr.targets])
    have hr := target r (by simp [h, CMInstr.targets])
    by_cases hb : b = 0 <;> simp [cmStep, compact, lift, h, hq, hr, hb]
  | accept => simp [cmStep, compact, lift, h]
  | reject => simp [cmStep, compact, lift, h]

private theorem acceptsCompact (p : ℕ) :
    CMAccepts compact (controlId rootControl) p 0 ↔ paperHalts p := by
  let start := (controlId rootControl, p, 0)
  have hstart : lift start = (gotoRole paperInterp 0, p, 0) := by
    simp [start, lift, role, rootControl]
  have hlabel (s : Fin (Fintype.card controls) × ℕ × ℕ) :
      compact s.1 = .accept ↔ paperMachine (lift s).1 = .accept := by
    dsimp [compact, lift]
    cases paperMachine (role s.1) <;> simp
  have forward : Respects (cmStep compact) (cmStep paperMachine) (fun x y => lift x = y) := by
    intro x y hxy
    subst y
    cases h : cmStep compact x with
    | none => simpa [h] using (liftStep x).symm
    | some next =>
      exact ⟨lift next, rfl, TransGen.single (by simpa [h] using (liftStep x).symm)⟩
  have backward : Respects (cmStep paperMachine) (cmStep compact) (fun y x => lift x = y) := by
    intro y x hxy
    subst y
    rw [← liftStep x]
    cases h : cmStep compact x with
    | none => rfl
    | some next => exact ⟨next, rfl, TransGen.single h⟩
  constructor
  · rintro ⟨q,a,b,h,hq⟩
    obtain ⟨target, ht, reached⟩ := tr_reaches forward (a₁ := start) rfl h
    refine ⟨target.1,target.2.1,target.2.2,?_,?_⟩
    · rw [← hstart]
      exact reached
    · rw [← ht]
      exact (hlabel (q,a,b)).mp hq
  · rintro ⟨q,a,b,h,hq⟩
    rw [← hstart] at h
    obtain ⟨target, ht, reached⟩ := tr_reaches backward (a₂ := start) rfl h
    refine ⟨target.1,target.2.1,target.2.2,reached,(hlabel target).mpr ?_⟩
    simpa only [ht] using hq

private def ignoredInput (c : Nat.Partrec.Code) : ℕ :=
  Encodable.encode (.comp c .zero : Nat.Partrec.Code)

private theorem ignoredInput_primrec : Primrec ignoredInput :=
  Primrec.encode.comp (Nat.Partrec.Code.primrec₂_comp.comp Primrec.id (Primrec.const Nat.Partrec.Code.zero))

/-- Blank-input halting is undecidable in the manuscript's exact numbering. -/
theorem haltingUndecidable : ¬ ComputablePred halts := by
  intro h
  classical
  apply ComputablePred.halting_problem 0
  apply Computable.computablePred
  let install (c : Nat.Partrec.Code) := paperSeed (ignoredInput c) 1 0 0 0
  have hi : Primrec install := by
    simpa only [install, paperSeed, pow_zero, mul_one, pow_one] using
      Primrec.nat_mul.comp (primrec_pow.comp (Primrec.const 2) ignoredInput_primrec) (Primrec.const 3)
  have compiled := (blankProgram_primrec compact (controlId rootControl)).comp hi
  refine (h.decide.comp compiled.to_comp).of_eq ?_
  intro c
  have hp : 0 < install c := by unfold install paperSeed; positivity
  have a := (blankProgram_accepts compact (controlId rootControl) (install c) hp).trans
    (acceptsCompact (install c))
  have hs := twoCounterSimulates_proof paperInterp regPrime paperClock
      (fun i _ => regPrime_prime i) (fun i _ j _ h => regPrime_strictMono.injective h)
      (regPrime_prime _) (fun i hi => regPrime_strictMono hi) (seedRegs (ignoredInput c) 1 0 0 0)
  rw [paperSeed_eq_godelCode five_le_regBound_paperInterp] at hs
  have b := hs.symm.trans (paperInterp_halts (ignoredInput c) 1 0 0 0)
  apply decide_eq_decide.mpr
  rw [a]
  change CMAccepts (godelProg paperInterp regPrime paperClock) (gotoRole paperInterp 0)
    (paperSeed (ignoredInput c) 1 0 0 0) 0 ↔ _
  rw [b]
  simp [univRun, ignoredInput, Denumerable.ofNat_encode, Nat.Partrec.Code.eval]
  change ((Part.some (0 : ℕ)).bind (fun x => Nat.Partrec.Code.eval c x)).Dom ↔ _
  rw [Part.bind_some]

end
end ChainGap
