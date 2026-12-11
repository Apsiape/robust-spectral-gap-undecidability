import ChainGap.CompilerIR

/-! The structured rule language and its lowering to the word instructions of
§12.4.4. The compiler consumes syntax, frame allocations and entry addresses.
It does not consult the ROM or the Python lowerer's instruction image. -/
namespace ChainGap.WordVM.Source

inductive Binary
  | add | sub | mul | div | mod | shl | shr | xor | and

inductive Compare
  | eq | ne | lt | le | gt | ge

mutual
  inductive Expr
    | variable (reg : Nat)
    | numeral (value : Nat)
    | binary (op : Binary) (x y : Expr)
    | compare (op : Compare) (x y : Expr)
    | all (args : Args)
    | any (args : Args)
    | call (function : Nat) (args : Args)
    | rom (address : Expr)

  inductive Args
    | nil
    | cons (head : Expr) (tail : Args)
end

mutual
  inductive Statement
    | assign (reg : Nat) (value : Expr)
    | ret (value : Expr)
    | branch (test : Expr) (yes no : Suite)
    | loop (test : Expr) (body : Suite)

  inductive Suite
    | nil
    | cons (head : Statement) (tail : Suite)
end

structure Frame where
  entry : Nat
  result : Nat
  arguments : List Nat
  returnAddress : Nat
  deriving Inhabited

/-- Code is stored backwards to make insertion constant time. PC values and
temporary-register numbers are absolute even when lowering one statement. -/
private structure Emission where
  pc : Nat
  nextRegister : Nat
  reversed : List Instruction

private abbrev Emit := StateM Emission

private def nextPC : Emit Nat := return (← get).pc

private def put (opcode : Nat) (dest left right literal : Nat := 0) : Emit Nat := do
  let s ← get
  set { s with pc := s.pc + 1, reversed := ⟨opcode, dest, left, right, literal⟩ :: s.reversed }
  return s.pc

private def fresh : Emit Nat := do
  let s ← get
  set { s with nextRegister := s.nextRegister + 1 }
  return s.nextRegister

private def value (opcode : Nat) (left right literal : Nat := 0) : Emit Nat := do
  let dest ← fresh
  let _ ← put opcode dest left right literal
  return dest

private def move (dest left : Nat) : Emit Unit := do
  let _ ← put 2 dest left 1

private def jump (target : Nat := 0) : Emit Nat := put 10 0 1 0 target

private def patch (address target : Nat) : Emit Unit := modify fun s =>
  let index := s.pc - address - 1
  let inst := s.reversed[index]?.getD ⟨0, 0, 0, 0, 0⟩
  { s with reversed := s.reversed.set index { inst with literal := target } }

private def patchHere (address : Nat) : Emit Unit := do
  patch address (← nextPC)

private def normalize (reg : Nat) (negate : Bool) : Emit Nat := do
  let dest ← value 1 0 0 (if negate then 1 else 0)
  let skip ← put 10 0 reg
  let _ ← put 1 dest 0 0 (if negate then 0 else 1)
  patchHere skip
  return dest

private def shift (left count : Nat) (up : Bool) : Emit Nat := do
  let one ← value 1 0 0 1
  let remaining ← value 2 count 1
  let dest ← value 2 left 1
  let start ← put 10 0 remaining
  let _ ← put (if up then 6 else 7) dest dest
  let _ ← put 5 remaining remaining one
  let _ ← jump start
  patchHere start
  return dest

private def product (left right : Nat) : Emit Nat := do
  let acc ← value 1
  let one ← value 1 0 0 1
  let term ← value 2 left 1
  let remaining ← value 2 right 1
  let start ← put 10 0 remaining
  let low ← value 3 remaining one
  let skip ← put 10 0 low
  let _ ← put 4 acc acc term
  patchHere skip
  let _ ← put 6 term term
  let _ ← put 7 remaining remaining
  let _ ← jump start
  patchHere start
  return acc

private def below (left right : Nat) : Emit Nat := do
  value 8 (← value 5 left right)

private def division (left right : Nat) (takeRemainder : Bool) : Emit Nat := do
  let remainder ← value 2 left 1
  let divisor ← value 2 right 1
  let bit ← value 1 0 0 1
  let quotient ← value 1
  let loop ← nextPC
  let test ← put 10 0 (← below remainder divisor)
  let skip ← jump
  patchHere test
  let _ ← put 6 divisor divisor
  let _ ← put 6 bit bit
  let _ ← jump loop
  patchHere skip
  let done ← put 10 0 bit
  let take ← put 10 0 (← below remainder divisor)
  let next ← jump
  patchHere take
  let _ ← put 5 remainder remainder divisor
  let _ ← put 4 quotient quotient bit
  patchHere next
  let _ ← put 7 divisor divisor
  let _ ← put 7 bit bit
  let _ ← jump done
  patchHere done
  return if takeRemainder then remainder else quotient

private def lowerBinary (op : Binary) (left right : Nat) : Emit Nat :=
  match op with
  | .add => value 4 left right
  | .sub => value 5 left right
  | .mul => product left right
  | .div => division left right false
  | .mod => division left right true
  | .shl => shift left right true
  | .shr => shift left right false
  | .xor => value 2 left right
  | .and => value 3 left right

private def lowerCompare (op : Compare) (left right : Nat) : Emit Nat := do
  match op with
  | .eq => normalize (← value 2 left right) true
  | .ne => normalize (← value 2 left right) false
  | .lt => below left right
  | .le => normalize (← below right left) true
  | .gt => below right left
  | .ge => normalize (← below left right) true

mutual
  private def lowerExpr (frames : List Frame) : Expr → Emit Nat
    | .variable reg => pure reg
    | .numeral n => value 1 0 0 n
    | .binary op l r => do
      let left ← lowerExpr frames l
      let right ← lowerExpr frames r
      lowerBinary op left right
    | .compare op l r => do
      let left ← lowerExpr frames l
      let right ← lowerExpr frames r
      lowerCompare op left right
    | .all args => do
      let dest ← value 1
      let skips ← lowerTests frames true args
      let _ ← put 1 dest 0 0 1
      skips.forM patchHere
      return dest
    | .any args => do
      let dest ← value 1 0 0 1
      let skips ← lowerTests frames false args
      let _ ← put 1 dest
      skips.forM patchHere
      return dest
    | .call function args => do
      let frame := frames[function]?.getD default
      let regs ← lowerArgs frames args
      (frame.arguments.zip regs).forM fun (d, s) => move d s
      let _ ← put 1 frame.returnAddress 0 0 ((← nextPC) + 2)
      let _ ← jump frame.entry
      value 2 frame.result 1
    | .rom address => do
      value 9 (← lowerExpr frames address)

  private def lowerArgs (frames : List Frame) : Args → Emit (List Nat)
    | .nil => pure []
    | .cons head tail => do
      let reg ← lowerExpr frames head
      return reg :: (← lowerArgs frames tail)

  private def lowerTests (frames : List Frame) (all : Bool) : Args → Emit (List Nat)
    | .nil => pure []
    | .cons head tail => do
      let reg ← lowerExpr frames head
      let test ← if all then pure reg else normalize reg true
      let skip ← put 10 0 test
      return skip :: (← lowerTests frames all tail)
end

mutual
  private def lowerStatement (frames : List Frame) (frame : Frame)
      (entry : Bool) : Statement → Emit Unit
    | .assign reg expr => do
      move reg (← lowerExpr frames expr)
    | .ret expr => do
      move frame.result (← lowerExpr frames expr)
      let _ ← if entry then put 0 else put 11 0 frame.returnAddress
    | .branch test yes no => do
      let condition ← lowerExpr frames test
      let skipYes ← put 10 0 condition
      lowerSuite frames frame entry yes
      let skipNo ← jump
      patchHere skipYes
      lowerSuite frames frame entry no
      patchHere skipNo
    | .loop test body => do
      let start ← nextPC
      let condition ← lowerExpr frames test
      let skip ← put 10 0 condition
      lowerSuite frames frame entry body
      let _ ← jump start
      patchHere skip

  private def lowerSuite (frames : List Frame) (frame : Frame)
      (entry : Bool) : Suite → Emit Unit
    | .nil => pure ()
    | .cons head tail => do
      lowerStatement frames frame entry head
      lowerSuite frames frame entry tail
end

structure Piece where
  function : Nat
  pc : Nat
  nextRegister : Nat
  statement : Statement

/-- Lower one top-level statement. Absolute program counters and fresh
registers are checkpoint hints so each certificate can be checked locally. -/
def lower (frames : List Frame) (piece : Piece) : List Nat × Nat × Nat :=
  let frame := frames[piece.function]?.getD default
  let initial : Emission := ⟨piece.pc, piece.nextRegister, []⟩
  let final := (lowerStatement frames frame (piece.function == 0) piece.statement).run initial |>.2
  (final.reversed.reverse.map CompilerIR.packInstruction, final.pc, final.nextRegister)

def lowerImage (frames : List Frame) (pieces : List Piece) : List Nat :=
  (pieces.map fun piece => (lower frames piece).1).flatten

/-- A certificate threads the real instruction addresses and fresh registers
through the individually lowered statements and checks every emitted word. -/
inductive CheckedSource (frames : List Frame) :
    Nat → Nat → List Piece → List (List Nat) → Nat → Nat → Prop
  | nil {pc reg : Nat} : CheckedSource frames pc reg [] [] pc reg
  | cons {piece : Piece} {emitted : List Nat} {pieces : List Piece} {rest : List (List Nat)}
      {afterPC afterReg endPC endReg : Nat} :
      lower frames piece = (emitted, afterPC, afterReg) →
      CheckedSource frames afterPC afterReg pieces rest endPC endReg →
      CheckedSource frames piece.pc piece.nextRegister (piece :: pieces) (emitted :: rest) endPC endReg

theorem CheckedSource.image_eq
    (h : CheckedSource frames pc reg pieces checked endPC endReg) :
    lowerImage frames pieces = checked.flatten := by
  induction h with
  | nil => rfl
  | cons head _ ih =>
    simp only [lowerImage, List.map_cons, List.flatten_cons] at ih ⊢
    rw [head, ih]

end ChainGap.WordVM.Source
