import LocalField.StationArithmetic

namespace LocalField
namespace Banks

inductive Target where
  | row (address : ℕ) | yes | fault
  deriving DecidableEq, Repr

inductive Operation where
  | mul (d : ℕ) | div (d : ℕ) | floor (d : ℕ)
  | up | down | bdec | id
  deriving DecidableEq, Repr

structure MacroRow where
  op : Operation
  success : Target
  blocked : Target
  deriving DecidableEq, Repr

inductive Graph where
  | count | bin | direct | takeY
  | move (j : Fin 3) | plus (j : Fin 3) | minus (j : Fin 3) | station (j : Fin 3)
  deriving DecidableEq, Repr


def Target.inside (length : ℕ) : Target → Prop
  | .row address => address < length
  | .yes | .fault => True

/-- Both branch targets of an emitted row are present or name a drain. -/
def TargetsPresent (program : List MacroRow) : Prop :=
  ∀ (pc : ℕ) (row : MacroRow), program[pc]? = some row →
    row.success.inside program.length ∧ row.blocked.inside program.length


private def flow (op : Operation) (pc : ℕ) : MacroRow := ⟨op, .row (pc + 1), .fault⟩

/-- Multiply to saturation with a 2*stride phase counter, then undo all
successful multiplications. The two restoration copies preserve the parity. -/
def countTest (pc stride : ℕ) (even odd : Target) : List MacroRow :=
  let start := pc + 2
  let restore := start + 2 * stride
  [flow (.mul 22) pc, flow .up (pc + 1)] ++
    (List.range (2 * stride)).map (fun r =>
      ⟨.mul 11, .row (start + (r + 1) % (2 * stride)), .row (restore + 3 * (r / stride))⟩) ++
    [⟨.div 11, .row restore, .row (restore + 1)⟩, flow .down (restore + 1),
      ⟨.div 22, even, .fault⟩,
      ⟨.div 11, .row (restore + 3), .row (restore + 4)⟩, flow .down (restore + 4),
      ⟨.div 22, odd, .fault⟩]

def countProgram : List MacroRow := countTest 0 16 .fault .yes

/-- The partial-group rollback, the two prime exchanges, and the parity scan
of the compressed bin program. -/
def binProgram : List MacroRow :=
  [flow (.mul 22) 0, flow .up 1] ++
  (List.range 16).map (fun r => ⟨.mul 11, .row (2 + (r + 1) % 16), .row (33 - r)⟩) ++
  (List.range 15).map (fun r => flow (.div 11) (18 + r)) ++
  (List.range 16).map (fun r => ⟨.div 11, .row (34 + r), if r = 0 then .row 50 else .fault⟩) ++
  [⟨.mul 2, .row 33, .fault⟩, ⟨.div 2, .row 51, .row 66⟩] ++
  (List.range 15).map (fun r => ⟨.mul 11, .row (if r = 14 then 50 else 52 + r), .fault⟩) ++
  [flow .down 66, flow (.floor 22) 67] ++
  countTest 68 1 (.row 78) (.row 89) ++
  [flow .up 78] ++ countTest 79 1 (.row 68) (.row 100) ++
  [flow .up 89] ++ countTest 90 1 (.row 100) (.row 68) ++
  [⟨.down, .yes, .fault⟩]

def moveProgram (j : Fin 3) : List MacroRow :=
  [flow (.mul 22) 0] ++ (List.range (j.val + 1)).map (fun r => flow .up (r + 1)) ++
    [⟨.mul 7, .row (j.val + 2), .yes⟩]

def projectionProgram (delta : Operation) (j : Fin 3) : List MacroRow :=
  ⟨.bdec, .row (if j.val = 0 then 0 else 1), .yes⟩ ::
    (List.range j.val).map (fun r =>
      ⟨delta, .row (if r + 1 < j.val then r + 2 else 0), .fault⟩)

/-- The nonstation routing graphs. The station graphs use fullStationJob. -/
def routingProgram : Graph → List MacroRow
  | .count => countProgram
  | .bin => binProgram
  | .direct => [⟨.id, .yes, .fault⟩]
  | .takeY => [⟨.bdec, .row 0, .yes⟩]
  | .move j => moveProgram j
  | .plus j => projectionProgram .up j
  | .minus j => projectionProgram .down j
  | .station _ => []

inductive Bank where
  | count | bin | move (j : Fin 3) | up (j : Fin 3) | ordinate | turn | seed
  | station (j : Fin 3) | down (j : Fin 3) | far0 | far1
  deriving DecidableEq, Repr

inductive Read where
  | one | rearPoint | frontPoint | bank (name : Bank) | right (name : Bank)
  deriving DecidableEq, Repr

inductive Axes where
  | xyz | yxz | xZy
  deriving DecidableEq, Repr

inductive Face where
  | zero | far
  deriving DecidableEq, Repr

inductive Test where
  | any | positive | zero | far
  deriving DecidableEq, Repr

structure Binding where
  tier : ℕ
  graph : Graph
  axes : Axes
  domain : Test × Test × Test
  sources : List Read
  yesFace : Face
  faultFace : Option Face
  compare : Option Bank
  deriving DecidableEq, Repr

private def free (tier : ℕ) (graph : Graph) (axes : Axes) (domain : Test × Test × Test)
    (bits : List Read) (yes : Face) : Binding :=
  ⟨tier, graph, axes, domain, bits, yes, some .far, none⟩

private def comparison (tier : ℕ) (graph : Graph) (face : Face)
    (domain : Test × Test × Test) (bit : Read) (list : Bank) : Binding :=
  ⟨tier, graph, .xyz, domain, [bit], face, none, some list⟩

/-- The source domains and copy-face bindings of FINAL.md §2.7. -/
def paperBinding : Bank → Binding
  | .count => free 0 .count .xyz (.positive, .zero, .far) [.one] .far
  | .bin => free 1 .bin .xyz (.positive, .zero, .far) [.bank .count, .right .count] .far
  | .move j => free 2 (.move j) .xyz (.positive, .zero, .far) [.bank .bin] .far
  | .up j => comparison 3 (.plus j) .far (.any, .any, .far) .rearPoint (.move j)
  | .ordinate => free 4 .takeY .yxz (.any, .any, .far) [.rearPoint] .far
  | .turn => free 5 (.plus 1) .xyz (.zero, .any, .far) [.bank .ordinate] .far
  | .seed => free 6 .direct .xyz (.any, .zero, .far) [.bank .turn] .zero
  | .station j => free 7 (.station j) .xyz (.positive, .zero, .zero) [.bank .seed] .zero
  | .down j => comparison 8 (.minus j) .zero (.any, .any, .zero) .frontPoint (.station j)
  | .far0 => free 9 .direct .xyz (.any, .zero, .zero) [.bank (.station 0)] .far
  | .far1 => free 10 .direct .xZy (.any, .zero, .zero) [.bank .far0] .far

abbrev Site := ℕ × ℕ × ℕ

def Axes.toLocal (axes : Axes) (M : ℕ) (p : Site) : Site :=
  match axes, p with
  | .xyz, _ => p
  | .yxz, (x, y, z) => (y, x, z)
  | .xZy, (x, y, z) => (x, M - z, y)

def Axes.toGlobal (axes : Axes) (M : ℕ) (p : Site) : Site :=
  match axes, p with
  | .xyz, _ => p
  | .yxz, (a, b, c) => (b, a, c)
  | .xZy, (a, b, c) => (a, c, M - b)

def InCube (M : ℕ) (p : Site) : Prop := p.1 ≤ M ∧ p.2.1 ≤ M ∧ p.2.2 ≤ M

theorem axes_inverse (axes : Axes) (M : ℕ) {p : Site} (h : InCube M p) :
    axes.toGlobal M (axes.toLocal M p) = p := by
  obtain ⟨x, y, z⟩ := p
  cases axes <;> simp only [Axes.toGlobal, Axes.toLocal]
  rw [Nat.sub_sub_self h.2.2]

def Face.value (f : Face) (M : ℕ) : ℕ := match f with | .zero => 0 | .far => M

def Test.holds (t : Test) (M x : ℕ) : Prop :=
  match t with
  | .any => True
  | .positive => 0 < x
  | .zero => x = 0
  | .far => x = M

def sourceDomain (binding : Binding) (M : ℕ) (p : Site) : Prop :=
  let localSite := binding.axes.toLocal M p
  binding.domain.1.holds M localSite.1 ∧
    binding.domain.2.1.holds M localSite.2.1 ∧ binding.domain.2.2.holds M localSite.2.2

def yesSite (bank : Bank) (M column : ℕ) : Site :=
  let binding := paperBinding bank
  binding.axes.toGlobal M (column, 0, binding.yesFace.value M)

def faultSite (bank : Bank) (M column : ℕ) : Option Site :=
  let binding := paperBinding bank
  binding.faultFace.map fun face => binding.axes.toGlobal M (column, 0, face.value M)

/-- Every authorized N occupation is on a receding global face, including the
garbage of the reflected corner transfer, whose receding face is y = M. -/
theorem faultSite_recedes (bank : Bank) (M column : ℕ) (p : Site)
    (h : faultSite bank M column = some p) : p.2.1 = M ∨ p.2.2 = M := by
  cases bank <;> simp [faultSite, paperBinding, free, comparison, Axes.toGlobal, Face.value] at h
  all_goals subst p; simp

theorem copyFace_locations (M column : ℕ) :
    yesSite .ordinate M column = (0, column, M) ∧
    yesSite .turn M column = (column, 0, M) ∧
    yesSite .seed M column = (column, 0, 0) ∧
    yesSite .far0 M column = (column, 0, M) ∧
    yesSite .far1 M column = (column, M, M) := by
  simp [yesSite, paperBinding, free, Axes.toGlobal, Face.value]

theorem comparison_no_fault_occupation (j : Fin 3) (M column : ℕ) :
    faultSite (.up j) M column = none ∧ faultSite (.down j) M column = none :=
  ⟨rfl, rfl⟩

end Banks
end LocalField

