import RobustGap.Universal
import PlanarGap.Definitions

/-! A fixed finite-register interpreter and its bounded terminal simulation. -/
namespace PlanarGap
open RobustGap Nat.Partrec.Code

theorem interpreter_spec : RunsUniversal interpreter := by
  have comp : Computable (fun v : List.Vector ℕ 1 => v.get 0) :=
    Computable.vector_get.comp Computable.id (Computable.const 0)
  have run : Nat.Partrec' (fun v : List.Vector ℕ 1 =>
      eval (Denumerable.ofNat Nat.Partrec.Code (v.get 0)) 0) := by
    apply Nat.Partrec'.part_iff.2
    exact eval_part.comp ((Computable.ofNat Nat.Partrec.Code).comp comp) (Computable.const 0)
  obtain ⟨P, hP⟩ := registerUniversal_proof 1 _ run
  apply Classical.epsilon_spec
  exact ⟨P, fun p => hP ⟨[p - 1], rfl⟩⟩

theorem stoppedWithin_sound {σ : Type} (step : σ → Option σ) :
    ∀ k start, stoppedWithin step k start = true → (StateTransition.eval step start).Dom := by
  intro k
  induction k with
  | zero =>
    intro x hx
    have hx' : step x = none := Option.isNone_iff_eq_none.mp hx
    exact Part.dom_iff_mem.mpr ⟨x, StateTransition.mem_eval.mpr ⟨Relation.ReflTransGen.refl, hx'⟩⟩
  | succ k ih =>
    intro x hx
    cases hs : step x with
    | none =>
      exact Part.dom_iff_mem.mpr ⟨x, StateTransition.mem_eval.mpr ⟨Relation.ReflTransGen.refl, hs⟩⟩
    | some y =>
      have hy : stoppedWithin step k y = true := by simpa [stoppedWithin, hs] using hx
      obtain ⟨z, hz⟩ := Part.dom_iff_mem.mp (ih y hy)
      obtain ⟨reach, stop⟩ := StateTransition.mem_eval.mp hz
      exact Part.dom_iff_mem.mpr ⟨z, StateTransition.mem_eval.mpr ⟨reach.head hs, stop⟩⟩

theorem stoppedWithin_complete {σ : Type} (step : σ → Option σ) {x : σ}
    (h : (StateTransition.eval step x).Dom) : ∃ K, ∀ k ≥ K, stoppedWithin step k x = true := by
  obtain ⟨z, hz⟩ := Part.dom_iff_mem.mp h
  refine StateTransition.evalInduction hz fun y hy ih => ?_
  cases hs : step y with
  | none =>
    refine ⟨0, fun k _ => ?_⟩
    cases k <;> simp [stoppedWithin, hs]
  | some next =>
    obtain ⟨K, hK⟩ := ih next hs
    refine ⟨K + 1, fun k hk => ?_⟩
    cases k with
    | zero => omega
    | succ k => simpa [stoppedWithin, hs] using hK k (by omega)

private theorem interpreter_dom (p : ℕ) :
    (StateTransition.eval (regStep interpreter) (0, initialRegisters p)).Dom ↔
      (eval (programCode p) 0).Dom := by
  rw [← interpreter_spec p, regHalts_iff_sem]
  rfl

theorem terminalAnswer_correct {k p : ℕ} (h : terminalAnswer k p = true) : halts p := by
  obtain ⟨hp, hk⟩ := Bool.and_eq_true_iff.mp h
  exact ⟨of_decide_eq_true hp, (interpreter_dom p).mp (stoppedWithin_sound _ _ _ hk)⟩

theorem terminalAnswer_eventually (p : ℕ) :
    ∃ K, ∀ k ≥ K, terminalAnswer k p = true ↔ halts p := by
  classical
  by_cases hh : halts p
  · obtain ⟨K, hK⟩ := stoppedWithin_complete _ ((interpreter_dom p).mpr hh.2)
    exact ⟨K, fun k hk => ⟨terminalAnswer_correct, fun _ =>
      Bool.and_eq_true_iff.mpr ⟨decide_eq_true hh.1, hK k hk⟩⟩⟩
  · exact ⟨0, fun _ _ => ⟨terminalAnswer_correct, fun h => (hh h).elim⟩⟩

theorem haltingUndecidable : ¬ ComputablePred halts := by
  intro h
  classical
  apply ComputablePred.halting_problem 0
  apply Computable.computablePred
  refine (h.decide.comp (Primrec.succ.to_comp.comp Computable.encode)).of_eq ?_
  intro c
  simp [halts, programCode, Nat.succ_eq_add_one, Denumerable.ofNat_encode]


end PlanarGap
