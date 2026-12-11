import ChainGap.CheckedSource

/-! Direct word semantics of the structured rule and its correspondence to
the sparse table. Opcode 9 reads the image of the structured rule itself. -/
namespace ChainGap.WordVM.Source

attribute [local irreducible] lowerImage frames pieces ROM.image

def lookup (code : Array Nat) (address : Nat) : Nat :=
  code[address % 65536]?.getD 0

def stepImage (code : Array Nat) (W : Nat) (s : State) : Option State :=
  let i := decode (lookup code s.pc)
  let a := s.reg i.left
  let b := s.reg i.right
  let next := (s.pc + 1) % 65536
  if i.opcode = 0 then none
  else if i.opcode = 10 then some ⟨if a = 0 then i.literal % 65536 else next, s.reg⟩
  else if i.opcode = 11 then some ⟨a % 65536, s.reg⟩
  else
    let result := if i.opcode = 9 then lookup code a else wordResult W a b i
    some ⟨next, Function.update s.reg i.dest result⟩

def runImage (code : Array Nat) (W : Nat) : Nat → State → State
  | 0, s => s
  | fuel + 1, s =>
    match stepImage code W s with
    | none => s
    | some next => runImage code W fuel next

/-- Word-level semantics of the source, including its specified finite fuel.
The image comes from lowering the source syntax in Lean. -/
def ruleQuery : Nat → Nat → Nat → Nat → Nat :=
  queryWith (runImage (lowerImage frames pieces).toArray)

private theorem stepImage_agrees (code : Array Nat)
    (same : ∀ address, lookup code address = rom address) (W : Nat) (s : State) :
    stepImage code W s = step W s := by
  simp only [stepImage, same, step]
  generalize decode (rom s.pc) = inst
  by_cases h : inst.opcode = 9
  · have result : wordResult W (s.reg inst.left) (s.reg inst.right) inst =
        rom (s.reg inst.left) := by simp [wordResult, h]
    rw [ite_eq_left h, result]
  · rw [ite_eq_right h]

private theorem runImage_agrees (code : Array Nat)
    (same : ∀ address, lookup code address = rom address) (W fuel : Nat) (s : State) :
    runImage code W fuel s = run W fuel s := by
  induction fuel generalizing s with
  | zero => rfl
  | succ fuel ih =>
    rw [runImage, stepImage_agrees code same, run]
    cases step W s with
    | none => rfl
    | some next => exact ih next

/-- The published word program implements the structured word rule at every
level, for every request, parameter and label, including malformed labels. -/
theorem ruleQuery_agrees (level name param label : Nat) :
    ruleQuery level name param label = query level name param label := by
  have same (address : Nat) : lookup (lowerImage frames pieces).toArray address = rom address := by
    rw [sourceImage_agrees, lookup, rom, words]
  have runEq : runImage (lowerImage frames pieces).toArray = run := by
    funext W fuel state
    exact runImage_agrees _ same W fuel state
  change queryWith (runImage (lowerImage frames pieces).toArray) level name param label =
    queryWith run level name param label
  rw [runEq]

end ChainGap.WordVM.Source
