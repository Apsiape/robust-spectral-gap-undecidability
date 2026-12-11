import LocalField.BankRowsGenerated
import LocalField.StationPrinter
import LocalField.StationTermination

namespace LocalField
namespace Banks

inductive Role where
  | row (address : ℕ) (role : ArithmeticRole)
  | drainY | drainN
  deriving DecidableEq, Repr

structure UnitState where
  role : Role
  a : ℕ
  b : ℕ
  deriving DecidableEq, Repr

def entry (destination : Target) (a b : ℕ) : UnitState :=
  let role := match destination with
    | .row pc => Role.row pc .scratch
    | .yes => .drainY
    | .fault => .drainN
  ⟨role, a, b⟩

def route (pc : ℕ) (row : MacroRow) (s : ArithmeticState) : UnitState :=
  match s.role with
  | .yes => entry row.success s.a s.b
  | .no => entry row.blocked s.a s.b
  | .fault => entry .fault s.a s.b
  | role => ⟨.row pc role, s.a, s.b⟩

def rowStep (M pc : ℕ) (row : MacroRow) (r : ArithmeticRole) (a b : ℕ) :
    Option UnitState :=
  let apply (rows : ArithmeticRole → Option ArithmeticRow) :=
    (arithmeticStep rows M ⟨r, a, b⟩).map (route pc row)
  match row.op with
  | .mul d => apply (mulRow d)
  | .div d => apply (divRow d)
  | .floor d => apply (floorRow d)
  | op => if r ≠ .scratch then none else some (match op with
    | .up => if a < M then entry row.success (a + 1) b else entry row.blocked a b
    | .down => if a = 0 then entry row.blocked a b else entry row.success (a - 1) b
    | .bdec => if b = 0 then entry row.blocked a b else entry row.success a (b - 1)
    | _ => entry row.success a b)

def unitStep (program : List MacroRow) (M : ℕ) (s : UnitState) : Option UnitState :=
  match s.role with
  | .drainY | .drainN => if s.b = 0 then none else some {s with b := s.b - 1}
  | .row pc r => program[pc]?.bind fun row => rowStep M pc row r s.a s.b

abbrev Walk (program : List MacroRow) (M : ℕ) := UnitReaches (unitStep program M)

theorem stop_yes (program : List MacroRow) (M a : ℕ) :
    unitStep program M (entry .yes a 0) = none := rfl

theorem stop_fault (program : List MacroRow) (M a : ℕ) :
    unitStep program M (entry .fault a 0) = none := rfl

private theorem liftWalk {α β : Type} {f : α → Option α} {g : β → Option β}
    (lift : α → β) (step : ∀ {x y}, f x = some y → g (lift x) = some (lift y))
    {a b : α} (walk : UnitReaches f a b) : UnitReaches g (lift a) (lift b) := by
  induction walk with
  | refl => exact .refl
  | tail _ h ih => exact ih.tail (step h)

private theorem arithmeticSlice {program : List MacroRow} {M pc : ℕ}
    {row : MacroRow} {rows : ArithmeticRole → Option ArithmeticRow}
    (code : program[pc]? = some row)
    (matchRow : ∀ r a b, rowStep M pc row r a b =
      (arithmeticStep rows M ⟨r, a, b⟩).map (route pc row))
    (noExit : rows .yes = none ∧ rows .no = none ∧ rows .fault = none)
    {s t : ArithmeticState} (run : UnitReaches (arithmeticStep rows M) s t) :
    Walk program M (route pc row s) (route pc row t) := by
  refine liftWalk (route pc row) ?_ run
  intro ⟨r, a, b⟩ ⟨r', a', b'⟩ step
  cases r
  case yes => simp [arithmeticStep, noExit.1] at step
  case no => simp [arithmeticStep, noExit.2.1] at step
  case fault => simp [arithmeticStep, noExit.2.2] at step
  all_goals simp only [route, unitStep, code, Option.bind_some, matchRow, step, Option.map_some]

theorem walk_mul {program : List MacroRow} {M pc d a : ℕ} {y n : Target}
    (row : program[pc]? = some ⟨.mul d, y, n⟩) (hd : 0 < d) (ha : 0 < a) (cap : a ≤ M) :
    Walk program M (entry (.row pc) a 0) (if a * d ≤ M then entry y (a * d) 0 else entry n a 0) := by
  have h := arithmeticSlice row (rows := mulRow d) (by intros; rfl)
    ⟨rfl, rfl, rfl⟩ (unitMul_realizes M d a hd ha cap)
  by_cases fit : a * d ≤ M <;> simpa [route, entry, fit] using h

theorem walk_div {program : List MacroRow} {M pc d a : ℕ} {y n : Target}
    (row : program[pc]? = some ⟨.div d, y, n⟩) (hd : 0 < d) (ha : 0 < a) (cap : a ≤ M) :
    Walk program M (entry (.row pc) a 0) (if d ∣ a then entry y (a / d) 0 else entry n a 0) := by
  have h := arithmeticSlice row (rows := divRow d) (by intros; rfl)
    ⟨rfl, rfl, rfl⟩ (unitDiv_realizes M d a hd ha cap)
  by_cases exactDiv : d ∣ a <;> simpa [route, entry, exactDiv] using h

theorem walk_floor {program : List MacroRow} {M pc d a : ℕ} {y n : Target}
    (row : program[pc]? = some ⟨.floor d, y, n⟩) (hd : 0 < d) (ha : 0 < a) (cap : a ≤ M) :
    Walk program M (entry (.row pc) a 0) (entry y (a / d) 0) :=
  arithmeticSlice row (rows := floorRow d) (by intros; rfl)
    ⟨rfl, rfl, rfl⟩ (unitFloor_realizes M d a hd ha cap)

theorem walk_up {program : List MacroRow} {M pc a b : ℕ} {y n : Target}
    (row : program[pc]? = some ⟨.up, y, n⟩) :
    Walk program M (entry (.row pc) a b) (if a < M then entry y (a + 1) b else entry n a b) := by
  refine .single ?_
  by_cases test : a < M <;> simp [entry, unitStep, row, rowStep, test]

theorem walk_down {program : List MacroRow} {M pc a b : ℕ} {y n : Target}
    (row : program[pc]? = some ⟨.down, y, n⟩) :
    Walk program M (entry (.row pc) a b) (if a = 0 then entry n a b else entry y (a - 1) b) := by
  refine .single ?_
  by_cases test : a = 0 <;> simp [entry, unitStep, row, rowStep, test]

theorem walk_bdec {program : List MacroRow} {M pc a b : ℕ} {y n : Target}
    (row : program[pc]? = some ⟨.bdec, y, n⟩) :
    Walk program M (entry (.row pc) a b) (if b = 0 then entry n a b else entry y a (b - 1)) := by
  refine .single ?_
  by_cases test : b = 0 <;> simp [entry, unitStep, row, rowStep, test]

theorem walk_id {program : List MacroRow} {M pc a b : ℕ} {y n : Target}
    (row : program[pc]? = some ⟨.id, y, n⟩) :
    Walk program M (entry (.row pc) a b) (entry y a b) :=
  .single (by simp [entry, unitStep, row, rowStep])

theorem direct_realizes (M a : ℕ) :
    Walk (emittedRouting .direct) M (entry (.row 0) a 0) (entry .yes a 0) :=
  walk_id rfl

theorem takeY_realizes (M a b : ℕ) :
    Walk (emittedRouting .takeY) M (entry (.row 0) a b) (entry .yes a 0) := by
  induction b with
  | zero => simpa using (walk_bdec (program := emittedRouting .takeY) (M := M) (pc := 0) (a := a)
      (b := 0) (y := .row 0) (n := .yes) rfl)
  | succ b ih =>
    have step := walk_bdec (program := emittedRouting .takeY) (M := M) (pc := 0) (a := a)
      (b := b + 1) (y := .row 0) (n := .yes) rfl
    simp only [Nat.add_one_ne_zero, ite_false, Nat.add_sub_cancel] at step
    exact step.trans ih

theorem fault_drain_realizes (program : List MacroRow) (M a b : ℕ) :
    Walk program M (entry .fault a b) (entry .fault a 0) := by
  induction b with
  | zero => exact .refl
  | succ b ih =>
    refine .head ?_ ih
    simp [unitStep, entry]

/-- A terminating vertex of a bank graph has a finite walk to a stop. -/
def Terminates (program : List MacroRow) (M : ℕ) (s : UnitState) : Prop :=
  ∃ t, Walk program M s t ∧ unitStep program M t = none

theorem Terminates.prepend {program : List MacroRow} {M : ℕ} {s t : UnitState}
    (walk : Walk program M s t) (result : Terminates program M t) : Terminates program M s := by
  obtain ⟨u, path, stop⟩ := result
  exact ⟨u, walk.trans path, stop⟩

theorem drain_terminates (program : List MacroRow) (M a b : ℕ) (t : Target)
    (drain : t = .yes ∨ t = .fault) : Terminates program M (entry t a b) := by
  rcases drain with rfl | rfl
  · induction b with
    | zero => exact ⟨_, .refl, stop_yes ..⟩
    | succ b ih =>
      exact Terminates.prepend (.single (by simp [unitStep, entry])) ih
  · exact ⟨_, fault_drain_realizes _ _ _ _, stop_fault ..⟩

theorem arithmetic_stays {rows : ArithmeticRole → Option ArithmeticRow}
    {M : ℕ} {s t : ArithmeticState} (inside : UnitInSquare M s)
    (step : arithmeticStep rows M s = some t) : UnitInSquare M t := by
  obtain ⟨r, a, b⟩ := s
  obtain ⟨ha, hb⟩ := inside
  change a ≤ M at ha
  change b ≤ M at hb
  cases h : rows r with
  | none => simp [arithmeticStep, h] at step
  | some row =>
    simp only [arithmeticStep, h, Option.map_some, Option.some.injEq] at step
    subst t
    cases row with
    | mk op y n =>
      cases op <;> simp only [UnitInSquare] <;> try (split <;> simp_all <;> omega)
      all_goals exact ⟨ha, hb⟩

private theorem arithmeticSlice_terminates {program : List MacroRow} {M pc : ℕ}
    {row : MacroRow} {rows : ArithmeticRole → Option ArithmeticRow}
    (code : program[pc]? = some row)
    (matchesRow : ∀ r a b, rowStep M pc row r a b =
      (arithmeticStep rows M ⟨r, a, b⟩).map (route pc row))
    (noExit : rows .yes = none ∧ rows .no = none ∧ rows .fault = none)
    (s : ArithmeticState) (inside : UnitInSquare M s)
    (ends : ∃ t, UnitReaches (arithmeticStep rows M) s t ∧ arithmeticStep rows M t = none)
    (success : ∀ a b, a ≤ M → b ≤ M → Terminates program M (entry row.success a b))
    (blocked : ∀ a b, a ≤ M → b ≤ M → Terminates program M (entry row.blocked a b)) :
    Terminates program M (route pc row s) := by
  obtain ⟨t, run, stop⟩ := ends
  have cap : UnitInSquare M t := by
    clear stop
    induction run with
    | refl => exact inside
    | tail _ h ih => exact arithmetic_stays ih h
  refine Terminates.prepend (arithmeticSlice code matchesRow noExit run) ?_
  obtain ⟨r, a, b⟩ := t
  cases r
  case yes => exact success a b cap.1 cap.2
  case no => exact blocked a b cap.1 cap.2
  case fault => exact drain_terminates program M a b .fault (Or.inr rfl)
  all_goals
    exact ⟨_, .refl, by simp only [route, unitStep, code, Option.bind_some,
      matchesRow, stop, Option.map_none]⟩

theorem mul_role_terminates {program : List MacroRow} {M pc d : ℕ} {y n : Target}
    (code : program[pc]? = some ⟨.mul d, y, n⟩) (hd : 0 < d)
    (s : ArithmeticState) (inside : UnitInSquare M s) (legal : legalMulRole d s.role)
    (success : ∀ a b, a ≤ M → b ≤ M → Terminates program M (entry y a b))
    (blocked : ∀ a b, a ≤ M → b ≤ M → Terminates program M (entry n a b)) :
    Terminates program M (route pc ⟨.mul d, y, n⟩ s) :=
  arithmeticSlice_terminates code (by intros; rfl) ⟨rfl, rfl, rfl⟩ s inside
    (unitMul_terminates M d s hd inside legal) success blocked

theorem div_role_terminates {program : List MacroRow} {M pc d : ℕ} {y n : Target}
    (code : program[pc]? = some ⟨.div d, y, n⟩) (hd : 0 < d)
    (s : ArithmeticState) (inside : UnitInSquare M s) (legal : legalDivRole d false s.role)
    (success : ∀ a b, a ≤ M → b ≤ M → Terminates program M (entry y a b))
    (blocked : ∀ a b, a ≤ M → b ≤ M → Terminates program M (entry n a b)) :
    Terminates program M (route pc ⟨.div d, y, n⟩ s) :=
  arithmeticSlice_terminates code (by intros; rfl) ⟨rfl, rfl, rfl⟩ s inside
    (unitDivision_terminates false M d s hd inside legal) success blocked

theorem mul_slot_terminates {program : List MacroRow} {M pc d a b : ℕ} {r : ArithmeticRole}
    {y n : Target} (code : program[pc]? = some ⟨.mul d, y, n⟩) (hd : 0 < d)
    (ha : a ≤ M) (hb : b ≤ M) (legal : legalMulRole d r)
    (success : ∀ a b, a ≤ M → b ≤ M → Terminates program M (entry y a b))
    (blocked : ∀ a b, a ≤ M → b ≤ M → Terminates program M (entry n a b)) :
    Terminates program M ⟨.row pc r, a, b⟩ := by
  have result := mul_role_terminates code hd ⟨r, a, b⟩ ⟨ha, hb⟩ legal success blocked
  cases r <;> first
    | exact result
    | exact ⟨_, .refl, by simp [unitStep, code, rowStep, arithmeticStep, mulRow]⟩

theorem div_slot_terminates {program : List MacroRow} {M pc d a b : ℕ} {r : ArithmeticRole}
    {y n : Target} (code : program[pc]? = some ⟨.div d, y, n⟩) (hd : 0 < d)
    (ha : a ≤ M) (hb : b ≤ M) (legal : legalDivRole d false r)
    (success : ∀ a b, a ≤ M → b ≤ M → Terminates program M (entry y a b))
    (blocked : ∀ a b, a ≤ M → b ≤ M → Terminates program M (entry n a b)) :
    Terminates program M ⟨.row pc r, a, b⟩ := by
  have result := div_role_terminates code hd ⟨r, a, b⟩ ⟨ha, hb⟩ legal success blocked
  cases r <;> first
    | exact result
    | exact ⟨_, .refl, by simp [unitStep, code, rowStep, arithmeticStep, divRow]⟩



theorem floor_slot_terminates {program : List MacroRow} {M pc d a b : ℕ} {r : ArithmeticRole}
    {y n : Target} (code : program[pc]? = some ⟨.floor d, y, n⟩) (hd : 0 < d)
    (ha : a ≤ M) (hb : b ≤ M) (legal : legalDivRole d true r)
    (success : ∀ a b, a ≤ M → b ≤ M → Terminates program M (entry y a b))
    (blocked : ∀ a b, a ≤ M → b ≤ M → Terminates program M (entry n a b)) :
    Terminates program M ⟨.row pc r, a, b⟩ := by
  have result := arithmeticSlice_terminates code (rows := floorRow d) (by intros; rfl)
    ⟨rfl, rfl, rfl⟩ ⟨r, a, b⟩ ⟨ha, hb⟩
    (unitDivision_terminates true M d ⟨r, a, b⟩ hd ⟨ha, hb⟩ legal) success blocked
  cases r <;> first
    | exact result
    | exact ⟨_, .refl, by simp [unitStep, code, rowStep, arithmeticStep, floorRow, divRow]⟩



theorem mul_bad_entry {program : List MacroRow} {M pc d a b : ℕ} {y n : Target}
    (code : program[pc]? = some ⟨.mul d, y, n⟩) (bad : b ≠ 0 ∨ a = 0) :
    Terminates program M (entry (.row pc) a b) := by
  refine Terminates.prepend ?_ (drain_terminates program M a b .fault (Or.inr rfl))
  by_cases empty : b = 0
  · have zero : a = 0 := bad.resolve_left (not_not_intro empty)
    subst a; subst b
    have first : unitStep program M (entry (.row pc) 0 0) = some ⟨.row pc .input, 0, 0⟩ := by
      simp [entry, unitStep, code, rowStep, arithmeticStep, mulRow, route]
    exact .head first (.single (by simp [entry, unitStep, code, rowStep, arithmeticStep, mulRow, route]))
  · exact .single (by simp [entry, unitStep, code, rowStep, arithmeticStep, mulRow, route, empty])

theorem div_bad_entry {program : List MacroRow} {M pc d a b : ℕ} {y n : Target}
    (code : program[pc]? = some ⟨.div d, y, n⟩) (bad : b ≠ 0 ∨ a = 0) :
    Terminates program M (entry (.row pc) a b) := by
  refine Terminates.prepend ?_ (drain_terminates program M a b .fault (Or.inr rfl))
  by_cases empty : b = 0
  · have zero : a = 0 := bad.resolve_left (not_not_intro empty)
    subst a; subst b
    have first : unitStep program M (entry (.row pc) 0 0) = some ⟨.row pc .input, 0, 0⟩ := by
      simp [entry, unitStep, code, rowStep, arithmeticStep, divRow, route]
    exact .head first (.single (by simp [entry, unitStep, code, rowStep, arithmeticStep, divRow, route]))
  · exact .single (by simp [entry, unitStep, code, rowStep, arithmeticStep, divRow, route, empty])


def EmittedRole (program : List MacroRow) (s : UnitState) : Prop :=
  match s.role with
  | .row pc role =>
    program[pc]?.elim True fun row =>
      match row.op with
      | .mul d => legalMulRole d role
      | .div d => legalDivRole d false role
      | .floor d => legalDivRole d true role
      | _ => True
  | _ => True

theorem valid_mul {program : List MacroRow} {pc d a b : ℕ} {r : ArithmeticRole} {y n : Target}
    (row : program[pc]? = some ⟨.mul d, y, n⟩)
    (valid : EmittedRole program ⟨.row pc r, a, b⟩) : legalMulRole d r := by
  simpa only [EmittedRole, row, Option.elim_some] using valid

theorem valid_div {program : List MacroRow} {pc d a b : ℕ} {r : ArithmeticRole} {y n : Target}
    (row : program[pc]? = some ⟨.div d, y, n⟩)
    (valid : EmittedRole program ⟨.row pc r, a, b⟩) : legalDivRole d false r := by
  simpa only [EmittedRole, row, Option.elim_some] using valid

theorem legal_role_up {program : List MacroRow} {M pc a b : ℕ} {r : ArithmeticRole} {y n : Target}
    (row : program[pc]? = some ⟨.up, y, n⟩)
    (success : a < M → Terminates program M (entry y (a + 1) b))
    (blocked : ¬ a < M → Terminates program M (entry n a b)) :
    Terminates program M ⟨.row pc r, a, b⟩ := by
  by_cases scratch : r = .scratch
  · subst r
    have run := walk_up (M := M) (a := a) (b := b) row
    by_cases fit : a < M
    · rw [ite_eq_left fit] at run
      exact Terminates.prepend run (success fit)
    · rw [ite_eq_right fit] at run
      exact Terminates.prepend run (blocked fit)
  · exact ⟨_, .refl, by simp [unitStep, row, rowStep, scratch]⟩

theorem legal_role_down {program : List MacroRow} {M pc a b : ℕ} {r : ArithmeticRole} {y n : Target}
    (row : program[pc]? = some ⟨.down, y, n⟩)
    (success : a ≠ 0 → Terminates program M (entry y (a - 1) b))
    (blocked : a = 0 → Terminates program M (entry n a b)) :
    Terminates program M ⟨.row pc r, a, b⟩ := by
  by_cases scratch : r = .scratch
  · subst r
    have run := walk_down (M := M) (a := a) (b := b) row
    by_cases zero : a = 0
    · rw [ite_eq_left zero] at run
      exact Terminates.prepend run (blocked zero)
    · rw [ite_eq_right zero] at run
      exact Terminates.prepend run (success zero)
  · exact ⟨_, .refl, by simp [unitStep, row, rowStep, scratch]⟩


private theorem terminates_by_rank (program : List MacroRow) (M : ℕ) (rank : UnitState → ℕ)
    (decreases : ∀ s t, unitStep program M s = some t → rank t < rank s) (s : UnitState) :
    Terminates program M s := by
  cases h : unitStep program M s with
  | none => exact ⟨s, .refl, h⟩
  | some t =>
    obtain ⟨u, hw, stop⟩ := terminates_by_rank program M rank decreases t
    exact ⟨u, .head h hw, stop⟩
termination_by rank s
decreasing_by exact decreases _ _ h

private def simpleRank (s : UnitState) : ℕ :=
  match s.role with
  | .drainY | .drainN => s.b
  | .row pc _ => 3 * (s.b + 1) + (if pc = 0 then 0 else 3 - pc)

private def SimpleRow (pc : ℕ) (row : MacroRow) : Prop :=
  match row.op with
  | .id => pc = 0 ∧ row.success = .yes
  | .bdec => pc = 0 ∧ (row.success = .row 0 ∨ row.success = .row 1) ∧ row.blocked = .yes
  | .up | .down =>
    (pc = 1 ∨ pc = 2) ∧ (row.success = .row 0 ∨ pc = 1 ∧ row.success = .row 2) ∧
      row.blocked = .fault
  | _ => False

private theorem simple_row_decreases (M pc a b : ℕ) (row : MacroRow) (r : ArithmeticRole)
    (cert : SimpleRow pc row) (t : UnitState) (step : rowStep M pc row r a b = some t) :
    simpleRank t < simpleRank ⟨.row pc r, a, b⟩ := by
  obtain ⟨op, y, n⟩ := row
  cases op with
  | mul | div | floor => exact False.elim cert
  | id =>
    change pc = 0 ∧ y = .yes at cert
    obtain ⟨rfl, rfl⟩ := cert
    by_cases h : r = .scratch
    · subst r
      simp only [rowStep, ne_eq, not_true_eq_false, ite_false, Option.some.injEq] at step
      subst t
      simp [entry, simpleRank]
      omega
    · simp [rowStep, h] at step
  | bdec =>
    change pc = 0 ∧ (y = .row 0 ∨ y = .row 1) ∧ n = .yes at cert
    obtain ⟨rfl, y0 | y1, rfl⟩ := cert
    · subst y
      by_cases h : r = .scratch <;> by_cases hb : b = 0 <;> simp [rowStep, h, hb] at step <;>
        subst t <;> simp [simpleRank, entry, hb] <;> omega
    · subst y
      by_cases h : r = .scratch <;> by_cases hb : b = 0 <;> simp [rowStep, h, hb] at step <;>
        subst t <;> simp [simpleRank, entry, hb] <;> omega
  | up =>
    change (pc = 1 ∨ pc = 2) ∧ (y = .row 0 ∨ pc = 1 ∧ y = .row 2) ∧ n = .fault at cert
    obtain ⟨p | p, y0 | ⟨p1, y1⟩, rfl⟩ := cert
    · subst pc; subst y
      by_cases h : r = .scratch <;> by_cases ha : a < M <;> simp [rowStep, h, ha] at step <;>
        subst t <;> simp [simpleRank, entry] <;> omega
    · subst pc; subst y
      by_cases h : r = .scratch <;> by_cases ha : a < M <;> simp [rowStep, h, ha] at step <;>
        subst t <;> simp [simpleRank, entry] <;> omega
    · subst pc; subst y
      by_cases h : r = .scratch <;> by_cases ha : a < M <;> simp [rowStep, h, ha] at step <;>
        subst t <;> simp [simpleRank, entry] <;> omega
    · omega
  | down =>
    change (pc = 1 ∨ pc = 2) ∧ (y = .row 0 ∨ pc = 1 ∧ y = .row 2) ∧ n = .fault at cert
    obtain ⟨p | p, y0 | ⟨p1, y1⟩, rfl⟩ := cert
    · subst pc; subst y
      by_cases h : r = .scratch <;> by_cases ha : a = 0 <;> simp [rowStep, h, ha] at step <;>
        subst t <;> simp [simpleRank, entry] <;> omega
    · subst pc; subst y
      by_cases h : r = .scratch <;> by_cases ha : a = 0 <;> simp [rowStep, h, ha] at step <;>
        subst t <;> simp [simpleRank, entry] <;> omega
    · subst pc; subst y
      by_cases h : r = .scratch <;> by_cases ha : a = 0 <;> simp [rowStep, h, ha] at step <;>
        subst t <;> simp [simpleRank, entry] <;> omega
    · omega

private theorem simple_program_terminates (program : List MacroRow) (M : ℕ) (s : UnitState)
    (cert : ∀ pc row, program[pc]? = some row → SimpleRow pc row) :
    Terminates program M s := by
  apply terminates_by_rank program M simpleRank _ s
  intro x t h
  obtain ⟨role, a, b⟩ := x
  cases role with
  | drainY | drainN =>
    by_cases zero : b = 0
    · simp [unitStep, zero] at h
    · simp [unitStep, zero] at h
      subst t
      simp [simpleRank]
      omega
  | row pc r =>
    cases e : program[pc]? with
    | none => simp [unitStep, e] at h
    | some row =>
      exact simple_row_decreases M pc a b row r (cert pc row e) t
        (by simpa only [unitStep, e, Option.bind_some] using h)

private theorem simple_layout (program : List MacroRow)
    (cert : ∀ pc < program.length, (program[pc]?).elim False (SimpleRow pc)) :
    ∀ pc row, program[pc]? = some row → SimpleRow pc row := by
  intro pc row h
  have result := cert pc (List.getElem?_eq_some_iff.mp h).1
  rw [h] at result
  exact result

/-- Every walk of the direct transfer and ordinate graphs terminates,
including arbitrary coordinates and malformed role combinations. -/
theorem transfer_walks_terminate (M : ℕ) (s : UnitState) :
    Terminates (emittedRouting .direct) M s ∧ Terminates (emittedRouting .takeY) M s := by
  constructor <;> apply simple_program_terminates <;> apply simple_layout <;>
    intro pc hp <;> change pc < 1 at hp <;> interval_cases pc <;> simp [bankRouting_exact, routingProgram, projectionProgram, SimpleRow]

/-- All walks of the emitted projection graphs terminate, including entries at
an intermediate shift row with arbitrary coordinates. -/
theorem projection_walks_terminate (M : ℕ) (j : Fin 3) (s : UnitState) :
    Terminates (emittedRouting (.plus j)) M s ∧ Terminates (emittedRouting (.minus j)) M s := by
  fin_cases j <;> constructor <;> apply simple_program_terminates <;> apply simple_layout <;>
    intro pc hp
  all_goals first | change pc < 1 at hp | change pc < 2 at hp | change pc < 3 at hp
  all_goals interval_cases pc <;> simp [bankRouting_exact, routingProgram, projectionProgram, SimpleRow]


end Banks
end LocalField

