import LocalField.StationROM
import LocalField.StationArithmetic

namespace LocalField

abbrev RegisterState := ℕ × (ℕ → ℕ)

def registerTick (registers : ℕ → ℕ) : ℕ → ℕ :=
  Function.update registers 251 (registers 251 + 1)

/-- Semantic register instructions, indexed by their primes. Only the clock is updated on a
jump or on a zero branch. -/
def registerNext (code : Array RomOp) (s : RegisterState) : Option RegisterState :=
  let registers := s.2
  match code[s.1]? with
  | some (.inc p next) =>
    some (next, registerTick (Function.update registers (primeOperand p) (registers (primeOperand p) + 1)))
  | some (.dec p positive onZero) =>
    let r := primeOperand p
    if registers r = 0 then some (onZero, registerTick registers)
    else some (positive, registerTick (Function.update registers r (registers r - 1)))
  | some (.jump next) => some (next, registerTick registers)
  | _ => none

def registerView (s : RomState) : RegisterState :=
  (s.pc, fun p => s.counter.factorization p)

private theorem view_mul_prime {a p : ℕ} (ha : 0 < a) (hp : p.Prime) :
    (fun q => (a * p).factorization q) =
      Function.update (fun q => a.factorization q) p (a.factorization p + 1) := by
  funext q
  rw [Nat.factorization_mul ha.ne' hp.ne_zero, hp.factorization, Finsupp.add_apply]
  by_cases h : q = p
  · subst q
    simp
  · simp [h]

private theorem view_div_prime {a p : ℕ} (hp : p.Prime) (hd : p ∣ a) :
    (fun q => (a / p).factorization q) =
      Function.update (fun q => a.factorization q) p (a.factorization p - 1) := by
  funext q
  rw [Nat.factorization_div hd, hp.factorization, Finsupp.tsub_apply]
  by_cases h : q = p
  · subst q
    simp
  · simp [h]

set_option maxRecDepth 6000 in
private theorem registerNext_exact_aux (code : Array RomOp)
    (cert : ∀ {pc : ℕ} {op : RomOp} {p : ℕ},
      code[pc]? = some op → op.operand = some p → p.Prime)
    (s : RomState) (hs : 0 < s.counter) :
    registerNext code (registerView s) = (romNext code s).map registerView := by
  have clock : Nat.Prime 251 := by decide
  cases hr : code[s.pc]? with
  | none => simp [registerNext, registerView, romNext, hr]
  | some op =>
    cases op with
    | halt => simp [registerNext, registerView, romNext, hr]
    | jump next =>
      simpa [registerNext, registerView, romNext, hr, registerTick] using (view_mul_prime hs clock).symm
    | inc p next =>
      have hp := cert hr (show (RomOp.inc p next).operand = some (primeOperand p) from rfl)
      have he := (view_mul_prime (Nat.mul_pos hs hp.pos) clock)
      simp only [registerNext, registerView, romNext, hr, Option.map_some, Option.some.injEq,
        Prod.mk.injEq, true_and, registerTick]
      rw [he, ← view_mul_prime hs hp]
    | dec p yes no =>
      have hp := cert hr (show (RomOp.dec p yes no).operand = some (primeOperand p) from rfl)
      by_cases h : primeOperand p ∣ s.counter
      · have hpos : 0 < s.counter / primeOperand p := Nat.div_pos (Nat.le_of_dvd hs h) hp.pos
        have hval := (hp.dvd_iff_one_le_factorization hs.ne').mp h
        have hne : s.counter.factorization (primeOperand p) ≠ 0 := by omega
        simp only [registerNext, registerView, romNext, hr, ite_eq_left h, Option.map_some, registerTick]
        rw [view_mul_prime hpos clock, ← view_div_prime hp h]
        simp [hne]
      · have hzero := Nat.factorization_eq_zero_of_not_dvd h
        simp only [registerNext, registerView, romNext, hr, hzero, ite_true, ite_eq_right h,
          Option.map_some, Option.some.injEq, Prod.mk.injEq, true_and, registerTick]
        rw [view_mul_prime hs clock]

private theorem certifiedOperandPrime {pc : ℕ} {op : RomOp} {p : ℕ}
    (h : printerROM[pc]? = some op) (hp : op.operand = some p) : p.Prime := by
  have hm := printerROM_operand (List.mem_of_getElem? (Array.getElem?_toList.trans h)) hp
  have hall : stationFactors.all (fun q => decide q.Prime) = true := by
    set_option maxRecDepth 6000 in decide
  exact of_decide_eq_true (List.all_eq_true.mp hall p hm)

/-- The emitted clocked ROM has exactly the register semantics used by the paper. -/
theorem registerNext_exact (s : RomState) (hs : 0 < s.counter) :
    registerNext printerROM (registerView s) = (romNext printerROM s).map registerView :=
  registerNext_exact_aux printerROM certifiedOperandPrime s hs

theorem stationSeed_registerView (l : ℕ) :
    registerView (stationSeed l) = (0, fun p => if p = 7 then l else 0) := by
  change (0, fun p => (7 ^ l).factorization p) = _
  rw [Nat.Prime.factorization_pow (by decide : Nat.Prime 7)]
  simp [Finsupp.single_apply, eq_comm]

private theorem rom_halt_stop {code : Array RomOp} {s : RomState} (h : code[s.pc]? = some .halt) :
    romNext code s = none := by simp [romNext, h]

private theorem register_halt_stop {code : Array RomOp} {x : RegisterState}
    (h : code[x.1]? = some .halt) : registerNext code x = none := by simp [registerNext, h]

private theorem registerAccepts_aux (code : Array RomOp)
    (cert : ∀ {pc : ℕ} {op : RomOp} {p : ℕ},
      code[pc]? = some op → op.operand = some p → p.Prime)
    (initial : RomState) (hinit : 0 < initial.counter) :
    romAccepts code none initial ↔
      ∃ t : RegisterState, UnitReaches (registerNext code) (registerView initial) t ∧
        code[t.1]? = some .halt := by
  let tr (s : RomState) (v : RegisterState) : Prop := 0 < s.counter ∧ v = registerView s
  have rel : StateTransition.Respects (romNext code) (registerNext code) tr := by
    rintro s v ⟨hs, rfl⟩
    have h := registerNext_exact_aux code cert s hs
    cases he : romNext code s with
    | none => simpa [he] using h
    | some t =>
      refine ⟨registerView t, ⟨hs.trans (romStep_grows hs he), rfl⟩, .single ?_⟩
      change registerNext code (registerView s) = some (registerView t)
      simpa only [he, Option.map_some] using h
  have seed : tr initial (registerView initial) := ⟨hinit, rfl⟩
  constructor
  · rintro ⟨s, hs, halt⟩
    have reached : s ∈ StateTransition.eval (romNext code) initial :=
      StateTransition.mem_eval.mpr ⟨hs, rom_halt_stop halt⟩
    obtain ⟨v, ⟨_, rfl⟩, he⟩ := StateTransition.tr_eval rel seed reached
    exact ⟨registerView s, (StateTransition.mem_eval.mp he).1, halt⟩
  · rintro ⟨v, hv, halt⟩
    have reached : v ∈ StateTransition.eval (registerNext code) (registerView initial) :=
      StateTransition.mem_eval.mpr ⟨hv, register_halt_stop halt⟩
    obtain ⟨s, ⟨_, rfl⟩, hs⟩ := StateTransition.tr_eval_rev rel seed reached
    exact ⟨s, (StateTransition.mem_eval.mp hs).1, halt⟩

/-- From the prime-seven seed, the unbounded ROM halts exactly when its register-file
semantics reaches a halt. -/
theorem registerAccepts_exact (l : ℕ) :
    romAccepts printerROM none (stationSeed l) ↔
      ∃ t : RegisterState, UnitReaches (registerNext printerROM)
        (0, fun p => if p = 7 then l else 0) t ∧ printerROM[t.1]? = some .halt := by
  rw [← stationSeed_registerView]
  exact registerAccepts_aux printerROM certifiedOperandPrime (stationSeed l) (by simp [stationSeed])

end LocalField
