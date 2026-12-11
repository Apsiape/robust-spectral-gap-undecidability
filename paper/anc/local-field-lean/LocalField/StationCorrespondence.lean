import LocalField.StationSourceSelection
import LocalField.StationSourceTape
import LocalField.StationCleanup

namespace LocalField

open Lowering StationSource StationSelection

set_option maxRecDepth 6000
set_option maxHeartbeats 1500000

private theorem selectedInterpreter (n T : ℕ) (s : UserFile)
    (fixed : InterpreterConstants s) (len : s Registers.ell = ell n)
    (out : s Registers.output = T) (P : ℕ → ℕ → Prop) :
    SourceSuccess (Labels.interpret, s) (fun t => P (t Registers.output) (t Registers.ell)) ↔
      physicalBlankHalts n ∧ P T (ell n) := by
  let start := Function.update (Function.update
    (Function.update (Function.update (Function.update s Registers.tmp 32) Registers.code n)
      Registers.tapePC 0) Registers.a 0) Registers.b 0
  have codeEq : ell n - 32 = n := by unfold ell; omega
  have init : Run (Labels.interpret, s) (Labels.fetch, start) := by
    source_step 60
    source_step 61 [len, codeEq]
    source_step 62
    source_step 63
    source_step 64
    exact .refl
  rw [success_after init]
  have sf : InterpreterConstants start := ⟨fixed.one_eq, fixed.two_eq, fixed.four_eq⟩
  have run := sourceInterpreter_success start sf P
  have read : start Registers.code = n := rfl
  have pc : start Registers.tapePC = 0 := rfl
  have a : start Registers.a = 0 := rfl
  have b : start Registers.b = 0 := rfl
  have o : start Registers.output = T := out
  have e : start Registers.ell = ell n := len
  simpa only [read, pc, a, b, o, e, sourceTapeHalts_iff] using run

private theorem selectedSuccess (i : ℕ) (s : UserFile) (h : SelectedRegisters s (cursor i))
    (P : ℕ → ℕ → Prop) :
    SourceSuccess (Labels.selected, s) (fun t => P (t Registers.output) (t Registers.ell)) ↔
      SelectedAccepts i ∧ P (cursor i).output (ell (cursor i).tier) := by
  by_cases optional : (cursor i).remaining = 1
  · have zero : s Registers.remain = 0 := by rw [h.remain_eq, optional]
    have go : Run (Labels.selected, s) (Labels.interpret, s) := by
      source_step 58 [zero]
      exact .refl
    rw [success_after go, selectedInterpreter _ _ s ⟨h.one_eq, h.two_eq, h.four_eq⟩ h.ell_eq h.output_eq]
    simp only [SelectedAccepts, optional, forall_const]
  · have pos := (cursor_position i).1
    have nonzero : s Registers.remain ≠ 0 := by rw [h.remain_eq]; omega
    have go : Run (Labels.selected, s) (59, s) := by
      source_step 58 [nonzero]
      exact .refl
    have halt : SourceHalted sourceProgram (59, s) := rfl
    rw [success_after go, success_at_halt halt]
    simp only [SelectedAccepts, optional, false_implies, true_and, h.output_eq, h.ell_eq]

/-- An unbounded emitted ROM run succeeds at the paper's positive station
index i+1 precisely when that station is prescribed. Its output valuations
are the successive least CRT exponent and the selected tier exponent. -/
theorem stationROM_selection (i : ℕ) (P : ℕ → ℕ → Prop) :
    (∃ t, UnitReaches (romNext printerROM) (stationSeed (seedExponent (i + 1))) t ∧
        printerROM[t.pc]? = some .halt ∧ P (t.counter.factorization 2) (t.counter.factorization 19)) ↔
      SelectedAccepts i ∧ P (cursor i).output (ell (cursor i).tier) := by
  let Q (s : UserFile) := P (s Registers.output) (s Registers.ell)
  have rom := printerROM_source (seedExponent (i + 1)) Q
  obtain ⟨s, path, selected⟩ := sourceSelection_reaches i
  exact rom.trans ((success_after path Q).trans (selectedSuccess i s selected P))

private theorem selection_congruences (i : ℕ) :
    let c := cursor i
    2 ≤ c.output ∧ 0 < ell c.tier ∧
      c.output % (4 * 5 ^ ell c.tier) = 4 * 5 ^ (ell c.tier - 1) ∧
      c.output % (3 * 7 ^ ell c.tier) = 1 + 3 * 7 ^ (ell c.tier - 1) := by
  let c := cursor i
  have spec := leastExponent_spec c.tier c.bound
  have lower : 1000 * stationLength c.tier < c.output :=
    (le_max_left _ _).trans_lt spec.1
  have k : 0 < stationLength c.tier := by unfold stationLength; positivity
  change 2 ≤ c.output ∧ 0 < ell c.tier ∧
    c.output % (4 * 5 ^ ell c.tier) = 4 * 5 ^ (ell c.tier - 1) ∧
    c.output % (3 * 7 ^ ell c.tier) = 1 + 3 * 7 ^ (ell c.tier - 1)
  exact ⟨by omega, by unfold ell; omega, spec.2.1, spec.2.2⟩

private theorem bounded_reaches_unbounded {rom : Array RomOp} {M : ℕ} {s t : RomState}
    (path : UnitReaches (boundedNext rom M) s t) : UnitReaches (romNext rom) s t := by
  induction path with
  | refl => exact .refl
  | tail _ edge ih => exact ih.tail (boundedNext_exact.mp edge).1

private theorem job_column_unique {code : List JobMacro} {M col want : ℕ} {s : JobUnitState}
    (a : UnitReaches (jobUnitStep code M) s (jobUnitEntry code.length col))
    (b : UnitReaches (jobUnitStep code M) s (jobUnitEntry code.length want)) :
    col = want := by
  have stop (x : ℕ) : jobUnitStep code M (jobUnitEntry code.length x) = none := by
    simp [jobUnitStep, jobUnitEntry]
  have ha := StateTransition.mem_eval.mpr ⟨a, stop col⟩
  have hb := StateTransition.mem_eval.mpr ⟨b, stop want⟩
  exact congrArg JobUnitState.a (Part.mem_unique ha hb)

/-- The shared preflight synchronizes all three Y outputs at any capacity
that admits a halt, including capacities below the eventual threshold. -/
theorem station_selected_at_capacity (i M : ℕ)
    (hM : (stationSeed (seedExponent (i + 1))).counter ≤ M)
    (halted : romAccepts printerROM (some M) (stationSeed (seedExponent (i + 1)))) :
    SelectedAccepts i ∧ 2 ^ (cursor i).output * stationLength (cursor i).tier ≤ M ∧
      ∀ j : Fin 3, UnitReaches (jobUnitStep (fullStationJob j) M)
        (jobUnitEntry 0 (stationSeed (seedExponent (i + 1))).counter)
        (jobUnitEntry (fullStationJob j).length
          ((2 ^ (cursor i).output - j.val) * stationLength (cursor i).tier)) := by
  obtain ⟨t, bounded, halt⟩ := halted
  have unbounded := bounded_reaches_unbounded bounded
  obtain ⟨accepts, outT, outE⟩ :=
    (stationROM_selection i (fun T e => t.counter.factorization 2 = T ∧
      t.counter.factorization 19 = e)).mp ⟨t, unbounded, halt, rfl, rfl⟩
  obtain ⟨hT, he, h5, h7⟩ := selection_congruences i
  have fit := station_preflight_bound hM bounded
  rw [outT, outE] at fit
  exact ⟨accepts, fit, fun j => stationJob_at_halt M _ j t hM bounded halt outT outE hT he h5 h7⟩

/-- A normal bounded Y success of any emitted station job has the exact
selected column and implies that the prescribed station accepts. -/
theorem stationJob_selected_sound (i M col : ℕ) (j : Fin 3)
    (hM : (stationSeed (seedExponent (i + 1))).counter ≤ M)
    (run : UnitReaches (jobUnitStep (fullStationJob j) M)
      (jobUnitEntry 0 (stationSeed (seedExponent (i + 1))).counter)
      (jobUnitEntry (fullStationJob j).length col)) :
    SelectedAccepts i ∧ col = (2 ^ (cursor i).output - j.val) * stationLength (cursor i).tier := by
  have halt := stationJob_sound M (seedExponent (i + 1)) col j hM run
  obtain ⟨accepts, _, synchronized⟩ := station_selected_at_capacity i M hM halt
  exact ⟨accepts, job_column_unique run (synchronized j)⟩

/-- All three jobs for a prescribed successful station produce its exact
columns above a single finite capacity threshold. -/
theorem stationJob_selected_eventually (i : ℕ) (h : SelectedAccepts i) :
    ∃ M₀, ∀ M ≥ M₀, ∀ j : Fin 3,
      UnitReaches (jobUnitStep (fullStationJob j) M)
        (jobUnitEntry 0 (stationSeed (seedExponent (i + 1))).counter)
        (jobUnitEntry (fullStationJob j).length
          ((2 ^ (cursor i).output - j.val) * stationLength (cursor i).tier)) := by
  let c := cursor i
  obtain ⟨t, run, halt, output, length⟩ := (stationROM_selection i
    (fun T e => T = c.output ∧ e = ell c.tier)).mpr ⟨h, rfl, rfl⟩
  obtain ⟨hT, he, h5, h7⟩ := selection_congruences i
  exact stationJob_eventually _ t run halt output length hT he h5 h7

end LocalField

