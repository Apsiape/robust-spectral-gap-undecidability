import LocalField.LoweringMachine
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Logic.Equiv.Option
import Mathlib.SetTheory.Cardinal.NatCard

namespace LocalField
namespace Banks

abbrev WeakComponent {V : Type} (step : V → Option V) :=
  Relation.EqvGen (fun x y => step x = some y)

theorem weak_component_eval {V : Type} {step : V → Option V} {x y : V}
    (connected : WeakComponent step x y) :
    StateTransition.eval step x = StateTransition.eval step y := by
  induction connected with
  | rel _ _ h => exact StateTransition.reaches_eval (.single h)
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ha hb => exact ha.trans hb

/-- A terminal vertex determines its component. This applies to functional
graphs without any bound on the length of a terminating walk. -/
theorem terminal_component_exact {V : Type} {step : V → Option V} {root : V}
    (stop : step root = none) (x : V) :
    WeakComponent step x root ↔ StateTransition.Reaches step x root := by
  constructor
  · intro connected
    have rootEval : root ∈ StateTransition.eval step root :=
      StateTransition.mem_eval.mpr ⟨.refl, stop⟩
    rw [← weak_component_eval connected] at rootEval
    exact (StateTransition.mem_eval.mp rootEval).1
  · intro reach
    clear stop
    induction reach with
    | refl => exact .refl _
    | tail _ arrow ih => exact .trans _ _ _ ih (.rel _ _ arrow)

def functionalGraph {V : Type} (step : V → Option V) : SimpleGraph V where
  Adj x y := x ≠ y ∧ (step x = some y ∨ step y = some x)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

private theorem no_cycle_if_evaluates {V : Type} {step : V → Option V} {x root : V}
    (result : root ∈ StateTransition.eval step x) (cycle : StateTransition.Reaches₁ step x x) :
    False :=
  Lowering.no_eval_of_advances (fun y => y = x)
    (fun _ h => ⟨x, rfl, h.symm ▸ cycle⟩) rfl result

/-- A finite functional graph in which every vertex reaches the same stop is
a tree. Each nonroot vertex contributes exactly one unordered edge. -/
theorem rooted_functional_tree {V : Type} [Finite V] (step : V → Option V) (root : V)
    (stop : step root = none) (reaches : ∀ x, StateTransition.Reaches step x root) :
    (functionalGraph step).IsTree := by
  let G := functionalGraph step
  have result (x : V) : root ∈ StateTransition.eval step x :=
    StateTransition.mem_eval.mpr ⟨reaches x, stop⟩
  have nonloop {x y : V} (edge : step x = some y) : x ≠ y := by
    rintro rfl
    exact no_cycle_if_evaluates (result x) (.single edge)
  have noReverse {x y : V} (edge : step x = some y) : step y ≠ some x := by
    intro reverse
    have line : StateTransition.Reaches₁ step x y := .single edge
    exact no_cycle_if_evaluates (result x) (line.tail reverse)
  have walks {x y : V} (h : StateTransition.Reaches step x y) : G.Reachable x y := by
    induction h with
    | refl => exact .rfl
    | tail _ h ih => exact ih.trans ⟨(show G.Adj _ _ from ⟨nonloop h, Or.inl h⟩).toWalk⟩
  have connected : G.Connected :=
    (SimpleGraph.connected_iff_exists_forall_reachable G).mpr ⟨root, fun x => (walks (reaches x)).symm⟩
  have onward (x : {v : V // v ≠ root}) : ∃ y, step x.val = some y := by
    cases h : step x.val with
    | some y => exact ⟨y, rfl⟩
    | none =>
      have eval : x.val ∈ StateTransition.eval step x.val := StateTransition.mem_eval.mpr ⟨.refl, h⟩
      exact False.elim (x.property (Part.mem_unique eval (result x.val)))
  classical
  let toEdge (x : {v : V // v ≠ root}) : G.edgeSet :=
    ⟨s(x.val, (onward x).choose), (SimpleGraph.mem_edgeSet G).mpr
      ⟨nonloop (onward x).choose_spec, Or.inl (onward x).choose_spec⟩⟩
  have injective : Function.Injective toEdge := by
    intro x y eq
    have edgeEq := congrArg Subtype.val eq
    change s(x.val, (onward x).choose) = s(y.val, (onward y).choose) at edgeEq
    rcases Sym2.eq_iff.mp edgeEq with ⟨h, _⟩ | ⟨a, b⟩
    · exact Subtype.ext h
    · exact False.elim (noReverse (onward x).choose_spec (by
        rw [b, a]
        exact (onward y).choose_spec))
  have source {a b : V} (h : step a = some b) : ∃ x, (toEdge x).val = s(a, b) := by
    have ha : a ≠ root := by rintro rfl; rw [stop] at h; contradiction
    let x : {v : V // v ≠ root} := ⟨a, ha⟩
    refine ⟨x, ?_⟩
    change s(a, (onward x).choose) = s(a, b)
    have eq : (onward x).choose = b := Option.some.inj ((onward x).choose_spec.symm.trans h)
    rw [eq]
  have surjective : Function.Surjective toEdge := by
    rintro ⟨edge, mem⟩
    refine Sym2.inductionOn edge (fun a b mem => ?_) mem
    rcases ((SimpleGraph.mem_edgeSet G).mp mem).2 with ab | ba
    · obtain ⟨x, eq⟩ := source ab
      exact ⟨x, Subtype.ext eq⟩
    · obtain ⟨x, eq⟩ := source ba
      exact ⟨x, Subtype.ext (eq.trans (Sym2.eq_iff.mpr (Or.inr ⟨rfl, rfl⟩)))⟩
  have edges := Nat.card_congr (Equiv.ofBijective toEdge ⟨injective, surjective⟩)
  have vertices := Nat.card_congr (Equiv.optionSubtypeNe root)
  rw [Finite.card_option, edges] at vertices
  exact (SimpleGraph.isTree_iff_connected_and_card (G := G)).mpr ⟨connected, vertices⟩


private theorem terminal_edge_bridge {V : Type} {step : V → Option V} {src dst root : V}
    (edge : step src = some dst) (terminal : root ∈ StateTransition.eval step src) :
    (functionalGraph step).IsBridge s(src, dst) := by
  classical
  let cut (x : V) := if x = src then none else step x
  have gone : cut src = none := by simp [cut]
  have keep {x y : V} (h : cut x = some y) : step x = some y := by
    by_cases atCut : x = src <;> simp_all [cut]
  have forward {x y : V} (h : step x = some y) (avoid : s(x, y) ≠ s(src, dst)) :
      WeakComponent cut x y := by
    by_cases atCut : x = src
    · subst x
      exact False.elim (avoid (congrArg (fun z => s(src, z)) (Option.some.inj (h.symm.trans edge))))
    · exact .rel _ _ (by simpa [cut, atCut] using h)
  have connect {x y : V} (p : ((functionalGraph step).deleteEdges {s(src, dst)}).Walk x y) :
      WeakComponent cut x y := by
    induction p with
    | nil => exact .refl _
    | @cons a b c adjacent _ ih =>
      obtain ⟨h, avoid⟩ := SimpleGraph.deleteEdges_adj.mp adjacent
      have localEdge : WeakComponent cut a b := by
        rcases h.2 with ab | ba
        · exact forward ab (by simpa only [Set.mem_singleton_iff] using avoid)
        · refine .symm _ _ (forward ba ?_)
          simpa only [Set.mem_singleton_iff, Sym2.eq_swap] using avoid
      exact .trans _ _ _ localEdge ih
  refine SimpleGraph.isBridge_iff.mpr ?_
  rintro ⟨alternate⟩
  have cutReturn := (terminal_component_exact gone dst).mp (.symm _ _ (connect alternate))
  have originalReturn : StateTransition.Reaches step dst src :=
    Relation.ReflTransGen.mono (fun _ _ h => keep h) dst src cutReturn
  have cycle : StateTransition.Reaches₁ step src src :=
    Relation.TransGen.head'_iff.mpr ⟨dst, edge, originalReturn⟩
  exact no_cycle_if_evaluates terminal cycle

/-- A functional graph in which each vertex reaches a terminal vertex has
no undirected cycles, with no finite-cardinality premise. -/
theorem terminating_functional_acyclic {V : Type} (step : V → Option V)
    (terminates : ∀ x, ∃ root, StateTransition.Reaches step x root ∧ step root = none) :
    (functionalGraph step).IsAcyclic := by
  rw [SimpleGraph.isAcyclic_iff_forall_adj_isBridge]
  intro x y adjacency
  rcases adjacency.2 with xy | yx
  · obtain ⟨r, reach, stop⟩ := terminates x
    exact terminal_edge_bridge xy (StateTransition.mem_eval.mpr ⟨reach, stop⟩ : r ∈ StateTransition.eval step x)
  · obtain ⟨r, reach, stop⟩ := terminates y
    rw [Sym2.eq_swap]
    exact terminal_edge_bridge yx (StateTransition.mem_eval.mpr ⟨reach, stop⟩ : r ∈ StateTransition.eval step y)

private theorem rooted_functional_tree_general {V : Type} (step : V → Option V) (root : V)
    (stop : step root = none) (reaches : ∀ x, StateTransition.Reaches step x root) :
    (functionalGraph step).IsTree := by
  have walk {x y : V} (h : StateTransition.Reaches step x y) :
      (functionalGraph step).Reachable x y := by
    induction h with
    | refl => exact .rfl
    | @tail a b _ edge ih =>
      have different : a ≠ b := by
        rintro rfl
        exact no_cycle_if_evaluates (StateTransition.mem_eval.mpr ⟨reaches a, stop⟩) (.single edge)
      exact ih.trans (show (functionalGraph step).Adj a b from ⟨different, Or.inl edge⟩).reachable
  exact ⟨(SimpleGraph.connected_iff_exists_forall_reachable _).mpr ⟨root, fun x => (walk (reaches x)).symm⟩,
    terminating_functional_acyclic step (fun x => ⟨root, reaches x, stop⟩)⟩


abbrev ComponentAt {V : Type} (step : V → Option V) (root : V) :=
  {x : V // WeakComponent step x root}

def componentStep {V : Type} (step : V → Option V) (root : V)
    (x : ComponentAt step root) : Option (ComponentAt step root) :=
  (step x.val).pbind fun y h =>
    some ⟨y, .trans _ _ _ (.symm _ _ (.rel _ _ h)) x.property⟩

/-- Each weak component that contains a terminal vertex is a tree. -/
theorem terminal_component_tree {V : Type} (step : V → Option V) (root : V)
    (stop : step root = none) : (functionalGraph (componentStep step root)).IsTree := by
  let r : ComponentAt step root := ⟨root, .refl _⟩
  have rStop : componentStep step root r = none := by simp [componentStep, r, stop]
  let rel (x : V) (y : ComponentAt step root) := y.val = x
  have respect : StateTransition.Respects step (componentStep step root) rel := by
    rintro x ⟨y, hy⟩ h
    change y = x at h
    subst x
    cases edge : step y with
    | none => simp [componentStep, edge]
    | some z =>
      let next : ComponentAt step root := ⟨z, .trans _ _ _ (.symm _ _ (.rel _ _ edge)) hy⟩
      exact ⟨next, rfl, .single (by simp [componentStep, edge, next])⟩
  apply rooted_functional_tree_general _ r rStop
  intro x
  have path := (terminal_component_exact stop x.val).mp x.property
  obtain ⟨y, eq, lift⟩ := StateTransition.tr_reaches respect (a₂ := x) rfl path
  have eq' : y = r := Subtype.ext eq
  exact eq' ▸ lift



/-- A terminating vertex belongs to a tree with one terminal vertex. -/
theorem terminal_tree_unique {V : Type} (step : V → Option V) (s : V)
    (termination : ∃ t, StateTransition.Reaches step s t ∧ step t = none) :
    ∃! t, WeakComponent step s t ∧ step t = none ∧
      (functionalGraph (componentStep step t)).IsTree := by
  obtain ⟨root, reaches, stop⟩ := termination
  refine ⟨root, ⟨(terminal_component_exact stop s).mpr reaches, stop, terminal_component_tree step root stop⟩, ?_⟩
  rintro other ⟨component, terminal, _⟩
  exact Part.mem_unique (StateTransition.mem_eval.mpr ⟨(terminal_component_exact terminal s).mp component, terminal⟩)
    (StateTransition.mem_eval.mpr ⟨reaches, stop⟩)


end Banks
end LocalField

