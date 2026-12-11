import LocalField.StationRegisters

namespace LocalField
namespace Lowering

set_option maxRecDepth 6000
set_option maxHeartbeats 3000000

/-- A register operand is its prime minus two, as in the emitted ROM.
The clock is outside this range and does not affect instruction dispatch. -/
abbrev Reg := Fin 249
abbrev File := Reg → ℕ
abbrev State := ℕ × File

def write (s : File) (p : Reg) (n : ℕ) : File := Function.update s p n

@[simp] theorem write_same (s : File) (p : Reg) (n : ℕ) : write s p n p = n := by
  simp [write]

@[simp] theorem write_other (s : File) {p q : Reg} (h : q ≠ p) (n : ℕ) :
    write s p n q = s q := by simp [write, h]

@[simp] theorem write_write (s : File) (p : Reg) (a b : ℕ) :
    write (write s p a) p b = write s p b := by simp [write, Function.update_idem]

@[simp] theorem write_self (s : File) (p : Reg) : write s p (s p) = s := by
  simp [write]

theorem write_comm (s : File) {p q : Reg} (h : p ≠ q) (a b : ℕ) :
    write (write s p a) q b = write (write s q b) p a := by
  funext r
  by_cases hp : r = p
  · subst r
    simp [h]
  · by_cases hq : r = q
    · subst r
      simp [hp]
    · simp [hp, hq]

def next (code : Array RomOp) (s : State) : Option State :=
  match code[s.1]? with
  | some (.inc p q) => some (q, write s.2 p (s.2 p + 1))
  | some (.dec p q z) =>
    if s.2 p = 0 then some (z, s.2) else some (q, write s.2 p (s.2 p - 1))
  | some (.jump q) => some (q, s.2)
  | _ => none

abbrev Step (code : Array RomOp) (s t : State) := next code s = some t

abbrev Reaches (code : Array RomOp) := Relation.ReflTransGen (Step code)

/-- A nonempty run. This lets source progress bound the number of source steps in
a finite halting ROM run. -/
abbrev Advances (code : Array RomOp) := Relation.TransGen (Step code)

def project (s : RegisterState) : State := (s.1, fun p => s.2 (primeOperand p))

set_option warning.simp.otherHead false in
@[simp] private theorem project_update (r : ℕ → ℕ) (p : Reg) (v : ℕ) :
    (fun q => Function.update r (primeOperand p) v (primeOperand q)) =
      write (fun q => r (primeOperand q)) p v := by
  funext q
  by_cases h : q = p
  · subst q
    simp
  · have hp : primeOperand q ≠ primeOperand p := by
      intro he
      apply h
      apply Fin.ext
      exact Nat.add_right_cancel he
    simp [h, hp]

@[simp] private theorem clock_other (r : ℕ → ℕ) (v : ℕ) (p : Reg) :
    Function.update r 251 v (primeOperand p) = r (primeOperand p) := by
  apply Function.update_of_ne
  have hp := p.isLt
  unfold primeOperand
  omega

theorem project_next (code : Array RomOp) (s : RegisterState) :
    next code (project s) = (registerNext code s).map project := by
  obtain ⟨pc, r⟩ := s
  cases h : code[pc]? with
  | none => simp [next, project, registerNext, h]
  | some op =>
    cases op with
    | halt => simp [next, project, registerNext, h]
    | jump q => simp [next, project, registerNext, registerTick, h]
    | inc p q => simp [next, project, registerNext, registerTick, h]
    | dec p q z =>
      by_cases hz : r (primeOperand p) = 0 <;>
        simp [next, project, registerNext, registerTick, h, hz]

def Halted (code : Array RomOp) (s : State) : Prop := code[s.1]? = some .halt

theorem halted_stop {code : Array RomOp} {s : State} (h : Halted code s) :
    next code s = none := by simp [next, Halted] at h ⊢; rw [h]

private theorem rom_reaches_halt_aux (code : Array RomOp) (initial : RomState)
    (hinit : 0 < initial.counter) (P : File → Prop)
    (registerCommute : ∀ s : RomState, 0 < s.counter →
      registerNext code (registerView s) = (romNext code s).map registerView) :
    (∃ t, UnitReaches (romNext code) initial t ∧
        code[t.pc]? = some .halt ∧ P (project (registerView t)).2) ↔
    ∃ t, Reaches code (project (registerView initial)) t ∧ Halted code t ∧ P t.2 := by
  let image (s : RomState) := project (registerView s)
  let rel (s : RomState) (v : State) : Prop := 0 < s.counter ∧ v = image s
  have commute (s : RomState) (hs : 0 < s.counter) :
      next code (image s) = (romNext code s).map image := by
    simp only [image, project_next, registerCommute s hs, Option.map_map, Function.comp_def]
  have respects : StateTransition.Respects (romNext code) (next code) rel := by
    rintro s v ⟨hs, rfl⟩
    have h := commute s hs
    cases he : romNext code s with
    | none => simpa [he] using h
    | some t =>
      refine ⟨image t, ⟨hs.trans (romStep_grows hs he), rfl⟩, .single ?_⟩
      change next code (image s) = some (image t)
      simpa [he] using h
  have seed : rel initial (image initial) := ⟨hinit, rfl⟩
  constructor
  · rintro ⟨s, path, halt, output⟩
    have stop : romNext code s = none := by simp [romNext, halt]
    obtain ⟨t, ⟨_, rfl⟩, run⟩ := StateTransition.tr_eval respects seed
      (StateTransition.mem_eval.mpr ⟨path, stop⟩)
    exact ⟨image s, (StateTransition.mem_eval.mp run).1, halt, output⟩
  · rintro ⟨t, path, halt, output⟩
    obtain ⟨s, ⟨_, rfl⟩, run⟩ := StateTransition.tr_eval_rev respects seed
      (StateTransition.mem_eval.mpr ⟨path, halted_stop halt⟩)
    exact ⟨s, (StateTransition.mem_eval.mp run).1, halt, output⟩

theorem rom_reaches_halt_iff (l : ℕ) (P : File → Prop) :
    (∃ t, UnitReaches (romNext printerROM) (stationSeed l) t ∧
        printerROM[t.pc]? = some .halt ∧ P (project (registerView t)).2) ↔
    ∃ t, Reaches printerROM (0, fun p => if primeOperand p = 7 then l else 0) t ∧
        Halted printerROM t ∧ P t.2 := by
  have result := rom_reaches_halt_aux printerROM (stationSeed l) (by simp [stationSeed])
    P registerNext_exact
  rwa [stationSeed_registerView] at result

/-- Induction along any nonempty fragment of a deterministic run to a terminal state. -/
theorem eval_induction_advances {α : Type} {f : α → Option α} {a b : α}
    (h : b ∈ StateTransition.eval f a) {P : α → Prop}
    (run : ∀ x, b ∈ StateTransition.eval f x →
      (∀ y, StateTransition.Reaches₁ f x y → P y) → P x) : P a := by
  have strong : P a ∧ ∀ y, StateTransition.Reaches₁ f a y → P y := by
    refine StateTransition.evalInduction h ?_
    intro x hx ih
    have later (y : α) (path : StateTransition.Reaches₁ f x y) : P y := by
      obtain ⟨z, step, tail⟩ := Relation.TransGen.head'_iff.mp path
      obtain ⟨here, rest⟩ := ih z step
      rcases Relation.reflTransGen_iff_eq_or_transGen.mp tail with rfl | tail
      · exact here
      · exact rest y tail
    exact ⟨run x hx later, later⟩
  exact strong.1

theorem no_eval_of_advances {α : Type} {f : α → Option α} (I : α → Prop)
    (loop : ∀ x, I x → ∃ y, I y ∧ StateTransition.Reaches₁ f x y)
    {a b : α} (ha : I a) : b ∉ StateTransition.eval f a := by
  intro result
  refine eval_induction_advances result (P := fun x => ¬ I x) ?_ ha
  intro x _ ih hx
  obtain ⟨y, hy, path⟩ := loop x hx
  exact ih y path hy

/-- A contiguous emitted fragment at a given ROM address. -/
def RowsAt (code : Array RomOp) : ℕ → List RomOp → Prop
  | _, [] => True
  | pc, op :: ops => code[pc]? = some op ∧ RowsAt code (pc + 1) ops

theorem RowsAt.append {code : Array RomOp} {pc : ℕ} {a b : List RomOp} :
    RowsAt code pc (a ++ b) ↔ RowsAt code pc a ∧ RowsAt code (pc + a.length) b := by
  induction a generalizing pc with
  | nil => simp [RowsAt]
  | cons op a ih =>
    simp only [List.cons_append, RowsAt, ih, ← and_assoc, List.length_cons]
    rw [show pc + (a.length + 1) = pc + 1 + a.length by omega]

/-- The generator invokes this boolean check separately at every source instruction. -/
def checkRowsAt (lookup : ℕ → Option RomOp) : ℕ → List RomOp → Bool
  | _, [] => true
  | pc, op :: ops => lookup pc == some op && checkRowsAt lookup (pc + 1) ops

theorem checkRowsAt_sound {code : Array RomOp} {pc : ℕ} {ops : List RomOp}
    {lookup : ℕ → Option RomOp} (lookup_eq : ∀ i, lookup i = code[i]?)
    (h : checkRowsAt lookup pc ops = true) : RowsAt code pc ops := by
  induction ops generalizing pc with
  | nil => trivial
  | cons op ops ih =>
    simp only [checkRowsAt, Bool.and_eq_true, beq_iff_eq] at h
    exact ⟨(lookup_eq pc).symm.trans h.1, ih h.2⟩

theorem step_inc {code : Array RomOp} {pc q : ℕ} {p : Reg}
    (h : code[pc]? = some (.inc p q)) (s : File) :
    Step code (pc, s) (q, write s p (s p + 1)) := by simp [Step, next, h]

theorem step_jump {code : Array RomOp} {pc q : ℕ}
    (h : code[pc]? = some (.jump q)) (s : File) :
    Step code (pc, s) (q, s) := by simp [Step, next, h]

theorem step_dec_zero {code : Array RomOp} {pc q z : ℕ} {p : Reg}
    (h : code[pc]? = some (.dec p q z)) {s : File} (hs : s p = 0) :
    Step code (pc, s) (z, s) := by simp [Step, next, h, hs]

theorem step_dec_pos {code : Array RomOp} {pc q z : ℕ} {p : Reg}
    (h : code[pc]? = some (.dec p q z)) {s : File} (hs : s p ≠ 0) :
    Step code (pc, s) (q, write s p (s p - 1)) := by simp [Step, next, h, hs]

end Lowering
end LocalField

