import LocalField.ArithmeticDestinations
import LocalField.BankForest
import LocalField.BankTermination
import LocalField.StationJobTermination

namespace LocalField
namespace Banks

/-- The component of a vertex is a tree rooted at its unique stop. -/
def HasTerminalTree {V : Type} (step : V → Option V) (s : V) : Prop :=
  ∃! t, WeakComponent step s t ∧ step t = none ∧
    (functionalGraph (componentStep step t)).IsTree

/-- A component of an emitted nonstation routing graph that intersects the
finite square at a legal role is a tree with a unique terminal vertex. -/
theorem routing_terminal_forest (graph : Graph) (M : ℕ) (s : UnitState)
    (nonstation : ∀ j, graph ≠ .station j) (ha : s.a ≤ M) (hb : s.b ≤ M)
    (valid : EmittedRole (emittedRouting graph) s) :
    HasTerminalTree (unitStep (emittedRouting graph) M) s :=
  terminal_tree_unique _ s (routing_walks_terminate graph M s nonstation ha hb valid)

/-- The station role graphs with both drains have the same terminal-component
property for all three jobs and all injected legal roles on the square. -/
theorem station_terminal_forest (variant : Fin 3) (M : ℕ) (s : JobUnitState)
    (ha : s.a ≤ M) (hb : s.b ≤ M) (valid : EmittedJobRole (fullStationJob variant) s) :
    HasTerminalTree (jobStepWithY (fullStationJob variant) M) s :=
  terminal_tree_unique _ s (station_full_walks_terminate variant M s ha hb valid)


private def routingRolePresent (op : Operation) (r : ArithmeticRole) : Prop :=
  match op with
  | .mul d => (mulRow d r).isSome
  | .div d => (divRow d r).isSome
  | .floor d => (floorRow d r).isSome
  | _ => r = .scratch

/-- An explicit vertex of the emitted routing graph, including both drains. -/
def RoutingVertex (code : List MacroRow) (s : UnitState) : Prop :=
  match s.role with
  | .drainY | .drainN => True
  | .row pc r => ∃ row, code[pc]? = some row ∧ routingRolePresent row.op r

private theorem routing_vertex_entry {code : List MacroRow} {target : Target}
    (present : target.inside code.length) (a b : ℕ) : RoutingVertex code (entry target a b) := by
  cases target
  case yes => trivial
  case fault => trivial
  case row pc =>
    change pc < code.length at present
    refine ⟨code[pc], List.getElem?_eq_getElem present, ?_⟩
    cases code[pc].op <;> simp [routingRolePresent, mulRow, divRow, floorRow]

private theorem routing_arithmetic_vertex {code : List MacroRow}
    {M pc : ℕ} {row : MacroRow} {rows : ArithmeticRole → Option ArithmeticRow}
    (line : code[pc]? = some row) (roles : ∀ r, routingRolePresent row.op r ↔ (rows r).isSome)
    (checked : ArithmeticDestinations rows)
    (branches : row.success.inside code.length ∧ row.blocked.inside code.length)
    {s t : ArithmeticState} (step : arithmeticStep rows M s = some t) :
    RoutingVertex code (route pc row t) := by
  have supported := arithmetic_step_destination checked step
  obtain ⟨r, a, b⟩ := t
  cases r
  case yes => exact routing_vertex_entry branches.1 a b
  case no => exact routing_vertex_entry branches.2 a b
  case fault => trivial
  all_goals exact ⟨row, line, (roles _).mpr supported⟩

/-- The only stops among the emitted vertices are the Y and N drains with
zero scratch. Every other vertex takes an edge within the same role graph. -/
private theorem routing_vertex_step_or_stop {code : List MacroRow} (closed : TargetsPresent code)
    (M : ℕ) (s : UnitState) (vertex : RoutingVertex code s) :
    (unitStep code M s).elim
      (s.b = 0 ∧ (s.role = .drainY ∨ s.role = .drainN)) (RoutingVertex code) := by
  obtain ⟨role, a, b⟩ := s
  cases role with
  | drainY => by_cases zero : b = 0 <;> simp [unitStep, zero, RoutingVertex]
  | drainN => by_cases zero : b = 0 <;> simp [unitStep, zero, RoutingVertex]
  | row pc r =>
    obtain ⟨⟨op, yesTarget, noTarget⟩, line, present⟩ := vertex
    have branches := closed pc _ line
    cases op with
    | mul d =>
      obtain ⟨u, move⟩ := arithmetic_has_step (rows := mulRow d) (M := M)
        (s := ⟨r, a, b⟩) present
      simp only [unitStep, line, Option.bind_some, rowStep, move, Option.map_some, Option.elim_some]
      exact routing_arithmetic_vertex line (fun _ => Iff.rfl) (mul_destinations _) branches move
    | div d =>
      obtain ⟨u, move⟩ := arithmetic_has_step (rows := divRow d) (M := M)
        (s := ⟨r, a, b⟩) present
      simp only [unitStep, line, Option.bind_some, rowStep, move, Option.map_some, Option.elim_some]
      exact routing_arithmetic_vertex line (fun _ => Iff.rfl) (div_destinations _) branches move
    | floor d =>
      obtain ⟨u, move⟩ := arithmetic_has_step (rows := floorRow d) (M := M)
        (s := ⟨r, a, b⟩) present
      simp only [unitStep, line, Option.bind_some, rowStep, move, Option.map_some, Option.elim_some]
      exact routing_arithmetic_vertex line (fun _ => Iff.rfl) (floor_destinations _) branches move
    | up =>
      change r = .scratch at present
      subst r
      by_cases fit : a < M
      · simpa [unitStep, line, rowStep, fit] using routing_vertex_entry branches.1 (a + 1) b
      · simpa [unitStep, line, rowStep, fit] using routing_vertex_entry branches.2 a b
    | down =>
      change r = .scratch at present
      subst r
      by_cases zero : a = 0
      · simpa [unitStep, line, rowStep, zero] using routing_vertex_entry branches.2 a b
      · simpa [unitStep, line, rowStep, zero] using routing_vertex_entry branches.1 (a - 1) b
    | bdec =>
      change r = .scratch at present
      subst r
      by_cases zero : b = 0
      · simpa [unitStep, line, rowStep, zero] using routing_vertex_entry branches.2 a b
      · simpa [unitStep, line, rowStep, zero] using routing_vertex_entry branches.1 a (b - 1)
    | id =>
      change r = .scratch at present
      subst r
      simpa [unitStep, line, rowStep] using routing_vertex_entry branches.1 a b

/-- All legal emitted vertices of nonstation routing graphs reach a
designated drain at scratch coordinate zero, including malformed contents. -/
theorem routing_walks_reach_drains (graph : Graph) (M : ℕ) (s : UnitState)
    (nonstation : ∀ j, graph ≠ .station j) (ha : s.a ≤ M) (hb : s.b ≤ M)
    (valid : EmittedRole (emittedRouting graph) s) (vertex : RoutingVertex (emittedRouting graph) s) :
    ∃ t, Walk (emittedRouting graph) M s t ∧ t.b = 0 ∧ (t.role = .drainY ∨ t.role = .drainN) := by
  let code := emittedRouting graph
  have closed : TargetsPresent code := bank_targets_present graph
  obtain ⟨t, path, stop⟩ := routing_walks_terminate graph M s nonstation ha hb valid
  have atT : RoutingVertex code t := by
    change Walk code M s t at path
    clear stop
    induction path with
    | refl => exact vertex
    | tail _ step ih =>
      have visit := routing_vertex_step_or_stop closed M _ ih
      rw [step] at visit
      exact visit
  have result := routing_vertex_step_or_stop closed M _ atT
  change unitStep code M t = none at stop
  rw [stop] at result
  exact ⟨t, path, result⟩


end Banks
end LocalField

