import LocalField.StationJob
import LocalField.StationArithmetic

namespace LocalField

/-- Addressed unit roles in a printer job, together with its N drain.
The cleanup entry is the terminal boundary of the interpreter prefix. -/
inductive JobRole where
  | row (macroAddress : ℕ) (unit : ArithmeticRole)
  | drainN
  deriving DecidableEq, Repr

structure JobUnitState where
  role : JobRole
  a : ℕ
  b : ℕ
  deriving DecidableEq, Repr

def jobUnitEntry (pc a : ℕ) : JobUnitState := ⟨.row pc .scratch, a, 0⟩

def routeUnit (pc yes : ℕ) (no : Option ℕ) (s : ArithmeticState) : JobUnitState :=
  let role := match s.role with
    | .yes => JobRole.row yes .scratch
    | .no => no.elim JobRole.drainN (fun p => .row p .scratch)
    | .fault => .drainN
    | r => .row pc r
  ⟨role, s.a, s.b⟩

def jobUnitStep (program : List JobMacro) (M : ℕ) (s : JobUnitState) :
    Option JobUnitState :=
  match s.role with
  | .drainN => if s.b = 0 then none else some ⟨.drainN, s.a, s.b - 1⟩
  | .row pc unit =>
    match program[pc]? with
    | some (.mul d yes) =>
      (arithmeticStep (mulRow d) M ⟨unit, s.a, s.b⟩).map (routeUnit pc yes none)
    | some (.div d yes no) =>
      (arithmeticStep (divRow d) M ⟨unit, s.a, s.b⟩).map (routeUnit pc yes (some no))
    | some (.id next) => some ⟨.row next .scratch, s.a, s.b⟩
    | some (.down next) =>
      if s.a = 0 then some ⟨.drainN, s.a, s.b⟩ else some ⟨.row next .scratch, s.a - 1, s.b⟩
    | none => none

private theorem route_walk {step : ArithmeticState → Option ArithmeticState}
    {walk : JobUnitState → Option JobUnitState} (f : ArithmeticState → JobUnitState)
    (h : ∀ s t, step s = some t → walk (f s) = some (f t))
    {s t : ArithmeticState} (hw : UnitReaches step s t) :
    UnitReaches walk (f s) (f t) := by
  induction hw with
  | refl => exact .refl
  | tail _ he ih => exact .tail ih (h _ _ he)

theorem jobMul_walk {program : List JobMacro} {pc M d yes a : ℕ}
    (row : program[pc]? = some (.mul d yes)) (hd : 0 < d) (ha : 0 < a) (hM : a ≤ M) :
    UnitReaches (jobUnitStep program M) (jobUnitEntry pc a)
      (if a * d ≤ M then jobUnitEntry yes (a * d) else ⟨.drainN, a, 0⟩) := by
  have hw := route_walk (routeUnit pc yes none) (walk := jobUnitStep program M)
    (fun ⟨unit, x, b⟩ t h => by
      cases unit <;>
        first | exact False.elim (by simpa only [arithmeticStep, mulRow, Option.map_none, reduceCtorEq] using h)
              | simp only [routeUnit, jobUnitStep, row, h, Option.map_some])
    (unitMul_realizes M d a hd ha hM)
  by_cases h : a * d ≤ M <;> simpa [h, jobUnitEntry, routeUnit] using hw

theorem jobDiv_walk {program : List JobMacro} {pc M d yes no a : ℕ}
    (row : program[pc]? = some (.div d yes no)) (hd : 0 < d) (ha : 0 < a) (hM : a ≤ M) :
    UnitReaches (jobUnitStep program M) (jobUnitEntry pc a)
      (if d ∣ a then jobUnitEntry yes (a / d) else jobUnitEntry no a) := by
  have hw := route_walk (routeUnit pc yes (some no)) (walk := jobUnitStep program M)
    (fun ⟨unit, x, b⟩ t h => by
      cases unit <;>
        first | exact False.elim (by simpa only [arithmeticStep, divRow, Option.map_none, reduceCtorEq] using h)
              | simp only [routeUnit, jobUnitStep, row, h, Option.map_some])
    (unitDiv_realizes M d a hd ha hM)
  by_cases h : d ∣ a <;> simpa [h, jobUnitEntry, routeUnit] using hw

/-- From a positive clean macro entry, the printer walks to the exact destination
of one bounded ROM instruction, or to a stopped N drain if it cannot fit. -/
theorem jobDispatch_walk (rom : Array RomOp) (M : ℕ) (s : RomState)
    (valid : rom[s.pc]?.isSome) (ha : 0 < s.counter) (hM : s.counter ≤ M) :
    let program := jobPrefix rom.toList
    let start := jobUnitEntry (jobAddress rom.toList s.pc) s.counter
    match jobDispatch rom.toList [] M s with
    | some t => UnitReaches (jobUnitStep program M) start (jobUnitEntry t.pc t.counter)
    | none => ∃ a, UnitReaches (jobUnitStep program M) start ⟨.drainN, a, 0⟩ := by
  have hr : rom.toList[s.pc]? = rom[s.pc]? := Array.getElem?_toList
  have getBlock {op : RomOp} (hop : rom[s.pc]? = some op) {j : ℕ} (hj : j < romWidth op) :
      (jobPrefix rom.toList)[jobAddress rom.toList s.pc + j]? =
        (jobBlock (jobAddress rom.toList) (jobAddress rom.toList rom.size)
          (jobAddress rom.toList s.pc) op)[j]? := by
    simpa using jobPrefix_get (suffix := []) (hr.trans hop) hj
  have clockPositive : 0 < (251 : ℕ) := by decide
  have factorPositive (p : Fin 249) : 0 < primeOperand p := by simp [primeOperand]
  cases h : rom[s.pc]? with
  | none => simp [h] at valid
  | some op =>
    rw [jobDispatch_exact]
    cases op with
    | halt =>
      have h0 := getBlock h (j := 0) (by simp [romWidth])
      simp [jobBlock] at h0
      simp only [h, ite_true]
      exact .single (by simp [jobUnitEntry, jobUnitStep, h0])
    | jump next =>
      have h0 := getBlock h (j := 0) (by simp [romWidth])
      simp [jobBlock] at h0
      have hw := jobMul_walk h0 clockPositive ha hM
      by_cases hc : s.counter * 251 ≤ M
      · simpa [boundedNext, Option.filter, romNext, h, hc] using hw
      · have hf : boundedNext rom M s = none := by
          simp [boundedNext, Option.filter, romNext, h, Nat.lt_of_not_ge hc]
        simp only [h, Option.some.injEq, reduceCtorEq, ite_false, hf, Option.map_none]
        exact ⟨_, by simpa [hc] using hw⟩
    | inc p next =>
      have h0 := getBlock h (j := 0) (by simp [romWidth])
      have h1 := getBlock h (j := 1) (by simp [romWidth])
      simp [jobBlock] at h0 h1
      have hpos := Nat.mul_pos ha (factorPositive p)
      have hw := jobMul_walk h0 (factorPositive p) ha hM
      have hle : s.counter * primeOperand p ≤ s.counter * primeOperand p * 251 :=
        Nat.le_mul_of_pos_right _ clockPositive
      by_cases hc : s.counter * primeOperand p * 251 ≤ M
      · have hi := hle.trans hc
        have hw1 := jobMul_walk h1 clockPositive hpos hi
        simp [hi] at hw
        simp [hc] at hw1
        simpa [boundedNext, Option.filter, romNext, h, hc] using hw.trans hw1
      · have hf : (boundedNext rom M s) = none := by
          simp [boundedNext, Option.filter, romNext, h, hc]
        simp only [h, Option.some.injEq, reduceCtorEq, ite_false, hf, Option.map_none]
        by_cases hi : s.counter * primeOperand p ≤ M
        · have hw1 := jobMul_walk h1 clockPositive hpos hi
          simp [hi] at hw
          simp [hc] at hw1
          exact ⟨_, hw.trans hw1⟩
        · exact ⟨_, by simpa [hi] using hw⟩
    | dec p yes no =>
      have h0 := getBlock h (j := 0) (by simp [romWidth])
      have h1 := getBlock h (j := 1) (by simp [romWidth])
      have h2 := getBlock h (j := 2) (by simp [romWidth])
      simp [jobBlock] at h0 h1 h2
      have hw := jobDiv_walk h0 (factorPositive p) ha hM
      by_cases hd : primeOperand p ∣ s.counter
      · simp [hd] at hw
        have hp : 0 < s.counter / primeOperand p := Nat.div_pos (Nat.le_of_dvd ha hd) (factorPositive p)
        have hw1 := jobMul_walk h1 clockPositive hp ((Nat.div_le_self _ _).trans hM)
        by_cases hc : s.counter / primeOperand p * 251 ≤ M
        · simp [hc] at hw1
          simpa [boundedNext, Option.filter, romNext, h, hd, hc] using hw.trans hw1
        · have hf : boundedNext rom M s = none := by
            simp [boundedNext, Option.filter, romNext, h, hd, hc]
          simp only [h, Option.some.injEq, reduceCtorEq, ite_false, hf, Option.map_none]
          exact ⟨_, hw.trans (by simpa [hc] using hw1)⟩
      · simp [hd] at hw
        have hw2 := jobMul_walk h2 clockPositive ha hM
        by_cases hc : s.counter * 251 ≤ M
        · simp [hc] at hw2
          simpa [boundedNext, Option.filter, romNext, h, hd, hc] using hw.trans hw2
        · have hf : boundedNext rom M s = none := by
            simp [boundedNext, Option.filter, romNext, h, hd, hc]
          simp only [h, Option.some.injEq, reduceCtorEq, ite_false, hf, Option.map_none]
          exact ⟨_, hw.trans (by simpa [hc] using hw2)⟩

end LocalField
namespace LocalField

private theorem romNext_valid {rom : Array RomOp} (hc : romClosed rom) {s t : RomState}
    (h : romNext rom s = some t) : rom[t.pc]?.isSome := by
  have step (op : RomOp) (ho : rom[s.pc]? = some op) (hpc : t.pc ∈ op.labels) :
      rom[t.pc]?.isSome := by
    have hk : t.pc < rom.toList.length := by
      rw [Array.length_toList]
      exact hc op (List.mem_of_getElem? (Array.getElem?_toList.trans ho)) t.pc hpc
    rw [← Array.getElem?_toList, List.getElem?_eq_getElem hk]
    rfl
  unfold romNext at h
  split at h
  · rename_i p next he
    cases h
    exact step _ he (by simp [RomOp.labels])
  · rename_i p yes no he
    split at h <;> cases h <;> exact step _ he (by simp [RomOp.labels])
  · rename_i next he
    cases h
    exact step _ he (by simp [RomOp.labels])
  · contradiction

private theorem romRun_bounded {rom : Array RomOp} {M : ℕ} (hc : romClosed rom)
    {s t : RomState} (hs : rom[s.pc]?.isSome) (ha : 0 < s.counter) (hm : s.counter ≤ M)
    (run : UnitReaches (boundedNext rom M) s t) :
    rom[t.pc]?.isSome ∧ 0 < t.counter ∧ t.counter ≤ M := by
  induction run with
  | refl => exact ⟨hs, ha, hm⟩
  | tail _ hed ih =>
    obtain ⟨he, hM⟩ := boundedNext_exact.mp hed
    exact ⟨romNext_valid hc he, ih.2.1.trans (romStep_grows ih.2.1 he), hM⟩

private theorem romRun_terminal (rom : Array RomOp) (M : ℕ) (s : RomState)
    (ha : 0 < s.counter) (_hm : s.counter ≤ M) :
    ∃ t, UnitReaches (boundedNext rom M) s t ∧ boundedNext rom M t = none := by
  cases h : boundedNext rom M s with
  | none => exact ⟨s, .refl, h⟩
  | some t =>
    obtain ⟨hstep, hfit⟩ := boundedNext_exact.mp h
    have hl := romStep_grows ha hstep
    obtain ⟨u, hu, hut⟩ := romRun_terminal rom M t (ha.trans hl) hfit
    exact ⟨u, .head h hu, hut⟩
termination_by M - s.counter
decreasing_by omega

theorem unitWalk_from_stop {σ : Type} {f : σ → Option σ} {s t : σ}
    (stop : f s = none) (h : UnitReaches f s t) : s = t := by
  rcases Relation.ReflTransGen.cases_head h with e | ⟨v, hv, _⟩
  · exact e
  · rw [stop] at hv
    contradiction

private theorem job_cleanup_stop (rom : List RomOp) (M a : ℕ) :
    jobUnitStep (jobPrefix rom) M (jobUnitEntry (jobAddress rom rom.length) a) = none := by
  have h : (jobPrefix rom)[jobAddress rom rom.length]? = none :=
    List.getElem?_eq_none (by rw [jobPrefix_length])
  simp [jobUnitStep, jobUnitEntry, h]

private theorem lift_romRun {rom : Array RomOp} {M : ℕ} (hc : romClosed rom)
    {s t : RomState} (hs : rom[s.pc]?.isSome) (ha : 0 < s.counter) (hm : s.counter ≤ M)
    (run : UnitReaches (boundedNext rom M) s t) :
    UnitReaches (jobUnitStep (jobPrefix rom.toList) M)
      (jobUnitEntry (jobAddress rom.toList s.pc) s.counter)
      (jobUnitEntry (jobAddress rom.toList t.pc) t.counter) := by
  induction run with
  | refl => exact .refl
  | @tail x y hrun hxy ih =>
    obtain ⟨hx, hpos, hfit⟩ := romRun_bounded hc hs ha hm hrun
    have hnot : rom[x.pc]? ≠ some .halt := by
      intro hh
      have he := (boundedNext_exact.mp hxy).1
      simp [romNext, hh] at he
    have hw := jobDispatch_walk rom M x hx hpos hfit
    simp [jobDispatch_exact, hnot, hxy] at hw
    exact ih.trans hw

private theorem jobPrefix_realizes (rom : Array RomOp) (closed : romClosed rom)
    (M : ℕ) (s : RomState) (a : ℕ)
    (hs : rom[s.pc]?.isSome) (ha : 0 < s.counter) (hM : s.counter ≤ M) :
    UnitReaches (jobUnitStep (jobPrefix rom.toList) M)
      (jobUnitEntry (jobAddress rom.toList s.pc) s.counter)
      (jobUnitEntry (jobAddress rom.toList rom.size) a) ↔
    ∃ t, UnitReaches (boundedNext rom M) s t ∧ rom[t.pc]? = some .halt ∧ t.counter = a := by
  have length : rom.toList.length = rom.size := Array.length_toList
  have toExit (t : RomState) (hr : UnitReaches (boundedNext rom M) s t)
      (halt : rom[t.pc]? = some .halt) :
      UnitReaches (jobUnitStep (jobPrefix rom.toList) M) (jobUnitEntry (jobAddress rom.toList s.pc) s.counter)
        (jobUnitEntry (jobAddress rom.toList rom.size) t.counter) := by
    have h := lift_romRun closed hs ha hM hr
    obtain ⟨hv, hp, hm⟩ := romRun_bounded closed hs ha hM hr
    have hw := jobDispatch_walk rom M t hv hp hm
    simp [jobDispatch_exact, halt] at hw
    exact h.trans hw
  constructor
  · intro reach
    obtain ⟨t, hr, ht⟩ := romRun_terminal rom M s ha hM
    by_cases halt : rom[t.pc]? = some .halt
    · refine ⟨t, hr, halt, ?_⟩
      have hw := toExit t hr halt
      have hstop (x : ℕ) : jobUnitStep (jobPrefix rom.toList) M
          (jobUnitEntry (jobAddress rom.toList rom.size) x) = none := by
        rw [← length]; exact job_cleanup_stop _ _ _
      rcases StateTransition.reaches_total hw reach with h | h
      · exact congrArg JobUnitState.a (unitWalk_from_stop (hstop _) h)
      · exact (congrArg JobUnitState.a (unitWalk_from_stop (hstop _) h)).symm
    · obtain ⟨hv, hp, hm⟩ := romRun_bounded closed hs ha hM hr
      have hw := jobDispatch_walk rom M t hv hp hm
      simp [jobDispatch_exact, halt, ht] at hw
      obtain ⟨b, hb⟩ := hw
      have h := lift_romRun closed hs ha hM hr
      have hstop : jobUnitStep (jobPrefix rom.toList) M (jobUnitEntry
          (jobAddress rom.toList rom.size) a) = none := by
        rw [← length]; exact job_cleanup_stop _ _ _
      rcases StateTransition.reaches_total (h.trans hb) reach with hw | hw
      · have he := congrArg JobUnitState.role (unitWalk_from_stop rfl hw)
        contradiction
      · have he := congrArg JobUnitState.role (unitWalk_from_stop hstop hw)
        contradiction
  · rintro ⟨t, hr, halt, rfl⟩
    exact toExit t hr halt

/-- With an admitted seed, the finite square job enters cleanup with counter a exactly when
the bounded 3,281-row ROM reaches a halt with counter a. All three emitted jobs use this prefix. -/
theorem printerPrefix_realizes (M l a : ℕ) (hM : (stationSeed l).counter ≤ M) :
    UnitReaches (jobUnitStep (jobPrefix printerROM.toList) M)
      (jobUnitEntry 0 (stationSeed l).counter)
      (jobUnitEntry (jobAddress printerROM.toList printerROM.size) a) ↔
    ∃ t, UnitReaches (boundedNext printerROM M) (stationSeed l) t ∧
      printerROM[t.pc]? = some .halt ∧ t.counter = a := by
  exact jobPrefix_realizes printerROM printerROM_closed M (stationSeed l) a
    printerROM_first (by simp [stationSeed]) hM

private theorem jobPrefix_fault (rom : Array RomOp) (closed : romClosed rom)
    (M : ℕ) (s : RomState) (hs : rom[s.pc]?.isSome) (ha : 0 < s.counter)
    (hM : s.counter ≤ M) (reject : ¬romAccepts rom (some M) s) :
    ∃ a, UnitReaches (jobUnitStep (jobPrefix rom.toList) M)
      (jobUnitEntry (jobAddress rom.toList s.pc) s.counter) ⟨.drainN, a, 0⟩ := by
  obtain ⟨t, hr, ht⟩ := romRun_terminal rom M s ha hM
  have halt : rom[t.pc]? ≠ some .halt := fun h => reject ⟨t, hr, h⟩
  obtain ⟨hv, hp, hm⟩ := romRun_bounded closed hs ha hM hr
  have hw := jobDispatch_walk rom M t hv hp hm
  simp [jobDispatch_exact, halt, ht] at hw
  obtain ⟨a, hw⟩ := hw
  exact ⟨a, (lift_romRun closed hs ha hM hr).trans hw⟩


/-- Every positive clean invocation at a ROM instruction boundary reaches
either the cleanup entry or the stopped N drain within the finite square. -/
theorem jobPrefix_exits (rom : Array RomOp) (closed : romClosed rom)
    (M : ℕ) (s : RomState) (valid : rom[s.pc]?.isSome) (positive : 0 < s.counter)
    (cap : s.counter ≤ M) :
    (∃ a ≤ M, UnitReaches (jobUnitStep (jobPrefix rom.toList) M)
      (jobUnitEntry (jobAddress rom.toList s.pc) s.counter)
      (jobUnitEntry (jobAddress rom.toList rom.size) a)) ∨
    ∃ a, UnitReaches (jobUnitStep (jobPrefix rom.toList) M)
      (jobUnitEntry (jobAddress rom.toList s.pc) s.counter) ⟨.drainN, a, 0⟩ := by
  by_cases accepts : romAccepts rom (some M) s
  · obtain ⟨t, hr, halt⟩ := accepts
    have bound := (romRun_bounded closed valid positive cap hr).2.2
    exact Or.inl ⟨t.counter, bound,
      (jobPrefix_realizes rom closed M s t.counter valid positive cap).mpr ⟨t, hr, halt, rfl⟩⟩
  · exact Or.inr (jobPrefix_fault rom closed M s valid positive cap accepts)


/-- A bounded ROM without an accepting computation reaches the physical N stop. -/
theorem printerPrefix_fault (M l : ℕ) (hM : (stationSeed l).counter ≤ M)
    (reject : ¬romAccepts printerROM (some M) (stationSeed l)) :
    ∃ a, UnitReaches (jobUnitStep (jobPrefix printerROM.toList) M)
      (jobUnitEntry 0 (stationSeed l).counter) ⟨.drainN, a, 0⟩ :=
  jobPrefix_fault printerROM printerROM_closed M (stationSeed l) printerROM_first
    (by simp [stationSeed]) hM reject

end LocalField
