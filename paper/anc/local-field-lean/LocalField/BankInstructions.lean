import LocalField.BankLocalData
import LocalField.StationJobTermination

namespace LocalField
namespace Banks

private theorem arithmetic_step_settles (rows : ArithmeticRole → Option ArithmeticRow)
    {n M N : ℕ} (s : ArithmeticState) (ha : s.a ≤ n) (hb : s.b ≤ n) (hm : n < M) (hn : n < N) :
    arithmeticStep rows M s = arithmeticStep rows N s := by
  have am : s.a < M := ha.trans_lt hm
  have an : s.a < N := ha.trans_lt hn
  have bm : s.b < M := hb.trans_lt hm
  have bn : s.b < N := hb.trans_lt hn
  cases h : rows s.role with
  | none => simp [arithmeticStep, h]
  | some row =>
    cases row.action <;> simp [arithmeticStep, *]

private theorem routing_step_settles (program : List MacroRow) {n M N : ℕ}
    (s : UnitState) (ha : s.a ≤ n) (hb : s.b ≤ n) (hm : n < M) (hn : n < N) :
    unitStep program M s = unitStep program N s := by
  obtain ⟨r, a, b⟩ := s
  cases r with
  | drainY => rfl
  | drainN => rfl
  | row pc r =>
    cases h : program[pc]? with
    | none => simp [unitStep, h]
    | some row =>
      obtain ⟨op, success, blocked⟩ := row
      have stable (rows : ArithmeticRole → Option ArithmeticRow) :=
        arithmetic_step_settles rows ⟨r, a, b⟩ ha hb hm hn
      have am : a < M := ha.trans_lt hm
      have an : a < N := ha.trans_lt hn
      cases op <;> simp [unitStep, h, rowStep, stable, am, an]

private theorem station_step_settles (code : List JobMacro) {n M N : ℕ}
    (s : JobUnitState) (ha : s.a ≤ n) (hb : s.b ≤ n) (hm : n < M) (hn : n < N) :
    jobStepWithY code M s = jobStepWithY code N s := by
  unfold jobStepWithY
  split
  · rfl
  · obtain ⟨r, a, b⟩ := s
    cases r with
    | drainN => rfl
    | row pc r =>
      cases h : code[pc]? with
      | none => simp [jobUnitStep, h]
      | some row =>
        have stable (rows : ArithmeticRole → Option ArithmeticRow) :=
          arithmetic_step_settles rows ⟨r, a, b⟩ ha hb hm hn
        cases row <;> simp [jobUnitStep, h, stable]

inductive BankRole where
  | routing (role : Role)
  | station (role : JobRole)

private def liftBankStep (axes : Axes) (M : ℕ) (p : Site)
    (step : ℕ → ℕ → Option (BankRole × ℕ × ℕ)) : Option (BankRole × Site) :=
  let q := axes.toLocal M p
  (step q.1 q.2.1).map fun (r, a, b) => (r, axes.toGlobal M (a, b, q.2.2))

/-- One bank instruction, with its destination expressed in anchored global
coordinates. The bank binding selects the actual routing graph and local axes. -/
def globalBankStep (bank : Bank) (M : ℕ) (p : Site) (role : BankRole) :
    Option (BankRole × Site) :=
  let binding := paperBinding bank
  match binding.graph, role with
  | .station j, .station r =>
    liftBankStep binding.axes M p fun a b =>
      (jobStepWithY (fullStationJob j) M ⟨r, a, b⟩).map fun s => (.station s.role, s.a, s.b)
  | .station _, .routing _ | _, .station _ => none
  | graph, .routing r =>
    liftBankStep binding.axes M p fun a b =>
      (unitStep (emittedRouting graph) M ⟨r, a, b⟩).map fun s => (.routing s.role, s.a, s.b)

private theorem flat_step_settles (graph : Graph) {n M N : ℕ} {p : Site}
    (axes : Axes) (flat : axes ≠ .xZy) (role : Role)
    (localBox : InCube n p) (hm : n < M) (hn : n < N) :
    (liftBankStep axes M p fun a b => (unitStep (emittedRouting graph) M ⟨role, a, b⟩).map
        fun s => (BankRole.routing s.role, s.a, s.b)) =
      liftBankStep axes N p fun a b => (unitStep (emittedRouting graph) N ⟨role, a, b⟩).map
        fun s => (BankRole.routing s.role, s.a, s.b) := by
  obtain ⟨x, y, z⟩ := p
  obtain ⟨hx, hy, hz⟩ := localBox
  cases axes with
  | xyz =>
    simp only [liftBankStep, Axes.toLocal, Axes.toGlobal]
    rw [routing_step_settles _ ⟨role, x, y⟩ hx hy hm hn]
  | yxz =>
    simp only [liftBankStep, Axes.toLocal, Axes.toGlobal]
    rw [routing_step_settles _ ⟨role, y, x⟩ hy hx hm hn]
  | xZy => exact False.elim (flat rfl)

private theorem reversed_direct_step_settles {n M N : ℕ} {p : Site}
    (role : Role) (box : InCube n p) (hm : n < M) (hn : n < N) :
    (liftBankStep .xZy M p fun a b => (unitStep (emittedRouting .direct) M ⟨role, a, b⟩).map
        fun s => (BankRole.routing s.role, s.a, s.b)) =
      liftBankStep .xZy N p fun a b => (unitStep (emittedRouting .direct) N ⟨role, a, b⟩).map
        fun s => (BankRole.routing s.role, s.a, s.b) := by
  obtain ⟨x, y, z⟩ := p
  obtain ⟨hx, hy, hz⟩ := box
  change z ≤ n at hz
  have mPos : M - z ≠ 0 := by omega
  have nPos : N - z ≠ 0 := by omega
  have mDec : M - (M - z - 1) = z + 1 := by omega
  have nDec : N - (N - z - 1) = z + 1 := by omega
  have mId : M - (M - z) = z := by omega
  have nId : N - (N - z) = z := by omega
  cases role with
  | drainY => simp [liftBankStep, Axes.toLocal, Axes.toGlobal, unitStep, mPos, nPos, mDec, nDec]
  | drainN => simp [liftBankStep, Axes.toLocal, Axes.toGlobal, unitStep, mPos, nPos, mDec, nDec]
  | row pc r =>
    by_cases first : pc = 0
    · subst pc
      have line : (emittedRouting .direct)[0]? = some ⟨.id, .yes, .fault⟩ := rfl
      simp [liftBankStep, Axes.toLocal, Axes.toGlobal, unitStep, line, rowStep]
      split <;> simp [entry, mId, nId]
    · have absent : (emittedRouting .direct)[pc]? = none :=
        List.getElem?_eq_none (by change 1 ≤ pc; omega)
      simp [liftBankStep, unitStep, Axes.toLocal, absent]

/-- Every emitted instruction has the same local transition in all anchored
cubes whose moving faces lie beyond the fixed box. -/
theorem bank_instructions_settle (bank : Bank) (role : BankRole) {n M N : ℕ} {p : Site}
    (box : InCube n p) (hm : n < M) (hn : n < N) :
    globalBankStep bank M p role = globalBankStep bank N p role := by
  cases role with
  | routing role =>
    cases bank
    case station j => rfl
    case far1 => exact reversed_direct_step_settles role box hm hn
    all_goals
      apply flat_step_settles _ _ (by intro wrong; cases wrong) _ box hm hn
  | station role =>
    cases bank
    case station j =>
      obtain ⟨x, y, z⟩ := p
      obtain ⟨hx, hy, hz⟩ := box
      change (liftBankStep .xyz M (x, y, z) fun a b =>
        (jobStepWithY (fullStationJob j) M ⟨role, a, b⟩).map
          fun s => (BankRole.station s.role, s.a, s.b)) =
          (liftBankStep .xyz N (x, y, z) fun a b =>
            (jobStepWithY (fullStationJob j) N ⟨role, a, b⟩).map
              fun s => (BankRole.station s.role, s.a, s.b))
      simp only [liftBankStep, Axes.toLocal, Axes.toGlobal]
      rw [station_step_settles _ ⟨role, x, y⟩ hx hy hm hn]
    all_goals rfl


/-- One common cutoff works for the ideal occupations, point bits, signs,
domain guards and instructions in the fixed box. Authorized N occupations
may vary arbitrarily along their moving faces. -/
theorem ideal_bank_data_settles (faults : ℕ → Bank → Site → Prop)
    (authorized : ∀ M b p, faults M b p → ∃ col, faultSite b M col = some p) (n : ℕ) :
    ∃ cap, ∀ M ≥ cap, ∀ b p, InCube n p →
      (routedY M b p ↔ routedY cap b p) ∧
      (sourceSign M b p ↔ sourceSign cap b p) ∧
      (comparisonSign M b p ↔ comparisonSign cap b p) ∧
      (routedFront M p.1 p.2.1 ↔ idealFront p.1 p.2.1) ∧
      (sourceDomain (paperBinding b) M p ↔ sourceDomain (paperBinding b) cap p) ∧
      ¬ faults M b p ∧
      (∀ r, globalBankStep b M p r = globalBankStep b cap p r) := by
  obtain ⟨ready, stable⟩ := ideal_printer_local_settles n
  let cap := max (n + 1) ready
  have small : n < cap := (Nat.lt_succ_self n).trans_le (le_max_left _ _)
  have readyCap : ready ≤ cap := le_max_right _ _
  refine ⟨cap, fun M h b p hp => ?_⟩
  obtain ⟨yM, srcM, cmpM, frontM⟩ := stable M (readyCap.trans h) b p hp
  obtain ⟨yCap, srcCap, cmpCap, _⟩ := stable cap readyCap b p hp
  exact ⟨yM.trans yCap.symm, srcM.trans srcCap.symm, cmpM.trans cmpCap.symm, frontM,
    source_domains_settle b (small.trans_le h) small hp,
    moving_faults_absent faults authorized (small.trans_le h) b p hp,
    fun r => bank_instructions_settle b r hp (small.trans_le h) small⟩


end Banks
end LocalField

