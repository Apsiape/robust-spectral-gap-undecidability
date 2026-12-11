import LocalField.SourceROM
import Lean.Elab.Tactic

namespace LocalField
namespace StationSource

open Lowering Lean.Elab.Tactic

abbrev Run := StateTransition.Reaches sourceNext
abbrev Progress := StateTransition.Reaches₁ sourceNext

abbrev SourceSuccess (s : SourceState) (P : UserFile → Prop) :=
  ∃ t, Run s t ∧ SourceHalted sourceProgram t ∧ P t.2

theorem halted_stop {t : SourceState} (h : SourceHalted sourceProgram t) :
    sourceNext t = none := by
  unfold sourceNext
  rw [show sourceProgram[t.1]? = some .halt from h]
  rfl

theorem success_after {s t : SourceState} (h : Run s t) (P : UserFile → Prop) :
    SourceSuccess s P ↔ SourceSuccess t P := by
  constructor
  · rintro ⟨v, hv, halt, out⟩
    have evaluation : v ∈ StateTransition.eval sourceNext s :=
      StateTransition.mem_eval.mpr ⟨hv, halted_stop halt⟩
    rw [StateTransition.reaches_eval h] at evaluation
    exact ⟨v, (StateTransition.mem_eval.mp evaluation).1, halt, out⟩
  · rintro ⟨v, hv, halt, out⟩
    exact ⟨v, h.trans hv, halt, out⟩

theorem success_at_halt {t : SourceState} (halt : SourceHalted sourceProgram t)
    (P : UserFile → Prop) : SourceSuccess t P ↔ P t.2 := by
  constructor
  · rintro ⟨v, hv, _, out⟩
    have evalT : t ∈ StateTransition.eval sourceNext t :=
      StateTransition.mem_eval.mpr ⟨.refl, halted_stop halt⟩
    rwa [(StateTransition.eval_maximal evalT).mp hv] at out
  · exact fun h => ⟨t, .refl, halt, h⟩

def SameOutside (writes : List User) (s t : UserFile) : Prop :=
  ∀ p, p ∉ writes → t p = s p

theorem SameOutside.refl (writes : List User) (s : UserFile) : SameOutside writes s s :=
  fun _ _ => rfl

theorem SameOutside.trans {writes : List User} {s t u : UserFile}
    (a : SameOutside writes s t) (b : SameOutside writes t u) : SameOutside writes s u :=
  fun p h => (b p h).trans (a p h)

theorem SameOutside.enlarge {writes more : List User} {s t : UserFile}
    (h : SameOutside writes s t) (sub : writes ⊆ more) : SameOutside more s t :=
  fun p hp => h p (fun old => hp (sub old))

theorem SameOutside.update_right {writes : List User} {s t : UserFile}
    (h : SameOutside writes s t) {r : User} {v : ℕ} (changed : r ∈ writes) :
    SameOutside writes s (Function.update t r v) := by
  intro p hp
  have ne : p ≠ r := by
    intro e
    subst r
    exact hp changed
  rw [Function.update_of_ne ne, h _ hp]

macro "source_frame" : tactic =>
  `(tactic| repeat' first
    | apply SameOutside.update_right
    | exact SameOutside.refl _ _
    | decide)

/-- One concrete source edge, using its generated fetch equation. The optional
facts simplify the symbolic register values and the zero tests on that edge. -/
elab "source_edge " n:num " [" facts:term,* "]" : tactic => do
  let line : Lean.Term := ⟨Lean.mkIdent (("LocalField.Lowering.sourceAt_" ++ toString n.getNat).toName)⟩
  let args ← (#[line] ++ facts.getElems).mapM fun rule => `(Lean.Parser.Tactic.simpLemma| $rule:term)
  evalTactic (← `(tactic| change Lowering.sourceNext _ = some _))
  evalTactic (← `(tactic| simp (disch := decide) only [
      Lowering.SourceInstr.next, Lowering.Arith.eval, Lowering.Arith.defined,
      Function.update_self, Function.update_of_ne, ite_true, ite_false, Nat.reduceAdd,
      Nat.zero_add, Nat.add_zero, Nat.one_mul, Nat.mul_one, Nat.sub_zero, $[$args],*]))
  unless (← getGoals).isEmpty do evalTactic (← `(tactic| rfl))

elab "source_step " n:num " [" facts:term,* "]" : tactic => do
  evalTactic (← `(tactic| refine Relation.ReflTransGen.head (b := ?_) ?edge ?_))
  evalTactic (← `(tactic| case edge => source_edge $n [$facts,*]))

macro "source_step " n:num : tactic => `(tactic| source_step $n [])

elab "source_start " n:num " [" facts:term,* "]" : tactic => do
  evalTactic (← `(tactic| refine Relation.TransGen.head' (b := ?_) ?edge ?_))
  evalTactic (← `(tactic| case edge => source_edge $n [$facts,*]))

macro "source_start " n:num : tactic => `(tactic| source_start $n [])

end StationSource
end LocalField
