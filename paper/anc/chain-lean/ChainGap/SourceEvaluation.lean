import ChainGap.CheckedSource

/-! An evaluator for the structured program with the Python integer
operations. It has its own call and statement semantics and does not execute
a lowered program. The fuel bounds the evaluator's recursion depth. -/
namespace ChainGap.WordVM.Source

private def truth (a : Int) : Bool := a != 0

private def bitAnd : Int → Int → Int
  | .ofNat a, .ofNat b => .ofNat (a &&& b)
  | .ofNat a, .negSucc b => .ofNat (a ^^^ (a &&& b))
  | .negSucc a, .ofNat b => .ofNat (b ^^^ (a &&& b))
  | .negSucc a, .negSucc b => .negSucc (a ||| b)

private def bitXor : Int → Int → Int
  | .ofNat a, .ofNat b => .ofNat (a ^^^ b)
  | .ofNat a, .negSucc b => .negSucc (a ^^^ b)
  | .negSucc a, .ofNat b => .negSucc (a ^^^ b)
  | .negSucc a, .negSucc b => .ofNat (a ^^^ b)

private def floorQuotient (a b : Int) : Int :=
  if 0 < b then a / b else (-a) / (-b)

private def binary : Binary → Int → Int → Option Int
  | .add, a, b => some (a + b)
  | .sub, a, b => some (a - b)
  | .mul, a, b => some (a * b)
  | .div, a, b => if b = 0 then none else some (floorQuotient a b)
  | .mod, a, b => if b = 0 then none else some (a - b * floorQuotient a b)
  | .shl, a, b => if b < 0 then none else some (a <<< b.toNat)
  | .shr, a, b => if b < 0 then none else some (a >>> b.toNat)
  | .xor, a, b => some (bitXor a b)
  | .and, a, b => some (bitAnd a b)

private def compare (op : Compare) (a b : Int) : Int :=
  let result := match op with
    | .eq => a == b
    | .ne => a != b
    | .lt => decide (a < b)
    | .le => decide (a ≤ b)
    | .gt => decide (b < a)
    | .ge => decide (b ≤ a)
  if result then 1 else 0

private abbrev Locals := Nat → Option Int

private inductive Flow
  | next (locals : Locals)
  | returnValue (value : Int)

private def defineArguments (args : List Nat) (values : List Int) : Option Locals :=
  if args.length = values.length then
    some ((args.zip values).foldl (fun locals (reg, val) => Function.update locals reg (some val))
      (fun _ => none))
  else none

private def suites (frames : List Frame) (source : List Piece) : Array Suite :=
  (List.range frames.length |>.map fun n =>
    source.foldr (fun piece rest =>
      if piece.function = n then .cons piece.statement rest else rest) .nil).toArray

mutual
  private def evalExpr (lookup : Int → Int) (layout : List Frame) (body : Array Suite) :
      Nat → Locals → Expr → Option Int
    | 0, _, _ => none
    | fuel+1, locals, expr =>
      match expr with
      | .variable reg => locals reg
      | .numeral n => some n
      | .binary op lhs rhs => do
        let a ← evalExpr lookup layout body fuel locals lhs
        let b ← evalExpr lookup layout body fuel locals rhs
        binary op a b
      | .compare op lhs rhs => do
        let a ← evalExpr lookup layout body fuel locals lhs
        let b ← evalExpr lookup layout body fuel locals rhs
        return compare op a b
      | .all args => evalBoolean lookup layout body fuel locals true args
      | .any args => evalBoolean lookup layout body fuel locals false args
      | .call function args => do
        let values ← evalArgs lookup layout body fuel locals args
        call lookup layout body fuel function values
      | .rom address => do
        return lookup (← evalExpr lookup layout body fuel locals address)

  private def evalArgs (lookup : Int → Int) (layout : List Frame) (body : Array Suite) :
      Nat → Locals → Args → Option (List Int)
    | 0, _, _ => none
    | _+1, _, .nil => some []
    | fuel+1, locals, .cons expr rest => do
      let value ← evalExpr lookup layout body fuel locals expr
      return value :: (← evalArgs lookup layout body fuel locals rest)

  private def evalBoolean (lookup : Int → Int) (layout : List Frame) (body : Array Suite) :
      Nat → Locals → Bool → Args → Option Int
    | 0, _, _, _ => none
    | _+1, _, _, .nil => none
    | fuel+1, locals, continueOn, .cons expr rest => do
      let value ← evalExpr lookup layout body fuel locals expr
      match rest with
      | .nil => some value
      | .cons _ _ =>
        if truth value = continueOn then evalBoolean lookup layout body fuel locals continueOn rest
        else some value

  private def evalStatement (lookup : Int → Int) (layout : List Frame) (body : Array Suite) :
      Nat → Locals → Statement → Option Flow
    | 0, _, _ => none
    | fuel+1, locals, statement =>
      match statement with
      | .assign reg expr => do
        return .next (Function.update locals reg (some (← evalExpr lookup layout body fuel locals expr)))
      | .ret expr => do
        return .returnValue (← evalExpr lookup layout body fuel locals expr)
      | .branch test yes no => do
        let condition ← evalExpr lookup layout body fuel locals test
        evalSuite lookup layout body fuel locals (if truth condition then yes else no)
      | .loop test statements => do
        let condition ← evalExpr lookup layout body fuel locals test
        if truth condition then
          match ← evalSuite lookup layout body fuel locals statements with
          | .next after => evalStatement lookup layout body fuel after (.loop test statements)
          | .returnValue value => some (.returnValue value)
        else some (.next locals)

  private def evalSuite (lookup : Int → Int) (layout : List Frame) (body : Array Suite) :
      Nat → Locals → Suite → Option Flow
    | 0, _, _ => none
    | _+1, locals, .nil => some (.next locals)
    | fuel+1, locals, .cons statement rest => do
      match ← evalStatement lookup layout body fuel locals statement with
      | .next after => evalSuite lookup layout body fuel after rest
      | .returnValue value => some (.returnValue value)

  private def call (lookup : Int → Int) (layout : List Frame) (body : Array Suite) :
      Nat → Nat → List Int → Option Int
    | 0, _, _ => none
    | fuel+1, function, values => do
      let frame ← layout[function]?
      let statements ← body[function]?
      let locals ← defineArguments frame.arguments values
      match ← evalSuite lookup layout body fuel locals statements with
      | .next _ => none
      | .returnValue value => some value
end

/-- Run an entry in the source syntax with ordinary Python integer
semantics. Uninitialized locals, invalid arithmetic and insufficient
recursion depth all give `none`. -/
def evaluate (lookup : Int → Int) (layout : List Frame) (source : List Piece)
    (fuel function : Nat) (input : List Int) : Option Int :=
  call lookup layout (suites layout source) fuel function input

/-- The compiled literal is the single external used by the Python rule. -/
def evaluateProgram (fuel level name param label : Nat) : Option Int :=
  evaluate (fun i => if i < 0 ∨ 65536 ≤ i then 0 else Int.ofNat (rom i.toNat))
    frames pieces fuel 0 [level, name, param, label]

private def Survives {α : Type} (old new : Option α) : Prop :=
  ∀ result, old = some result → new = some result

private theorem Survives.refl {α : Type} (value : Option α) : Survives value value :=
  fun _ h => h

private theorem Survives.none {α : Type} (value : Option α) : Survives none value := by
  intro _ impossible
  cases impossible

private theorem Survives.bind {α β : Type} {a b : Option α} {f g : α → Option β}
    (input : Survives a b) (rest : ∀ x, Survives (f x) (g x)) :
    Survives (a.bind f) (b.bind g) := by
  cases seen : a with
  | none => exact Survives.none _
  | some x => rw [input x seen]; exact rest x

private theorem Survives.bindSame {α β : Type} (a : Option α) {f g : α → Option β}
    (rest : ∀ x, Survives (f x) (g x)) : Survives (a.bind f) (a.bind g) :=
  (Survives.refl a).bind rest

private structure FuelRefines (lookup : Int → Int) (layout : List Frame) (body : Array Suite)
    (fuel more : Nat) : Prop where
  expression : ∀ locals exp, Survives (evalExpr lookup layout body fuel locals exp)
    (evalExpr lookup layout body more locals exp)
  arguments : ∀ locals args, Survives (evalArgs lookup layout body fuel locals args)
    (evalArgs lookup layout body more locals args)
  boolean : ∀ locals flag args, Survives (evalBoolean lookup layout body fuel locals flag args)
    (evalBoolean lookup layout body more locals flag args)
  statement : ∀ locals stmt, Survives (evalStatement lookup layout body fuel locals stmt)
    (evalStatement lookup layout body more locals stmt)
  suite : ∀ locals stmts, Survives (evalSuite lookup layout body fuel locals stmts)
    (evalSuite lookup layout body more locals stmts)
  invoke : ∀ name input, Survives (call lookup layout body fuel name input)
    (call lookup layout body more name input)

private theorem fuelRefines (lookup : Int → Int) (layout : List Frame) (body : Array Suite)
    (fuel more : Nat) (hle : fuel ≤ more) : FuelRefines lookup layout body fuel more := by
  induction fuel generalizing more with
  | zero =>
    exact ⟨fun _ _ => Survives.none _, fun _ _ => Survives.none _, fun _ _ _ => Survives.none _,
      fun _ _ => Survives.none _, fun _ _ => Survives.none _, fun _ _ => Survives.none _⟩
  | succ fuel ih =>
    cases more with
    | zero => omega
    | succ more =>
      have smaller := ih more (by omega)
      constructor
      · intro locals expr
        cases expr with
        | «variable» | numeral => exact Survives.refl _
        | binary op lhs rhs =>
          apply (smaller.expression locals lhs).bind
          intro a
          exact (smaller.expression locals rhs).bind (fun _ => Survives.refl _)
        | compare op lhs rhs =>
          apply (smaller.expression locals lhs).bind
          intro a
          exact (smaller.expression locals rhs).bind (fun _ => Survives.refl _)
        | all args => exact smaller.boolean locals true args
        | any args => exact smaller.boolean locals false args
        | call name args => exact (smaller.arguments locals args).bind (smaller.invoke name)
        | rom addr => exact (smaller.expression locals addr).bind (fun _ => Survives.refl _)
      · intro locals args
        cases args with
        | nil => exact Survives.refl _
        | cons exp rest =>
          apply (smaller.expression locals exp).bind
          intro result
          exact (smaller.arguments locals rest).bind (fun _ => Survives.refl _)
      · intro locals flag args
        cases args with
        | nil => exact Survives.none _
        | cons exp rest =>
          apply (smaller.expression locals exp).bind
          intro result
          cases rest with
          | nil => exact Survives.refl _
          | cons exp next =>
            change Survives
              (if truth result = flag then evalBoolean lookup layout body fuel locals flag (.cons exp next)
               else some result)
              (if truth result = flag then evalBoolean lookup layout body more locals flag (.cons exp next)
               else some result)
            split
            · exact smaller.boolean _ _ _
            · exact Survives.refl _
      · intro locals statement
        cases statement with
        | assign reg expr | ret expr =>
          exact (smaller.expression locals expr).bind (fun _ => Survives.refl _)
        | branch test yes no =>
          exact (smaller.expression locals test).bind (fun result => smaller.suite locals _)
        | loop test statements =>
          apply (smaller.expression locals test).bind
          intro result
          by_cases enabled : truth result = true
          · simp only [enabled, ite_true]
            apply (smaller.suite locals statements).bind
            intro flow
            cases flow with
            | next after => exact smaller.statement after (.loop test statements)
            | returnValue => exact Survives.refl _
          · simp only [enabled, ite_false]
            exact Survives.refl _
      · intro locals statements
        cases statements with
        | nil => exact Survives.refl _
        | cons statement rest =>
          apply (smaller.statement locals statement).bind
          intro flow
          cases flow with
          | next after => exact smaller.suite after rest
          | returnValue => exact Survives.refl _
      · intro name values
        apply Survives.bindSame
        intro frame
        apply Survives.bindSame
        intro statements
        apply Survives.bindSame
        intro locals
        apply (smaller.suite locals statements).bind
        intro flow
        exact Survives.refl _

/-- Increasing the recursion-depth budget preserves all successful
evaluations and their exact returned integers. -/
theorem evaluateProgram_fuel_mono {fuel more level name param label : Nat} {result : Int}
    (hle : fuel ≤ more) (ok : evaluateProgram fuel level name param label = some result) :
    evaluateProgram more level name param label = some result := by
  unfold evaluateProgram evaluate at *
  exact (fuelRefines _ _ _ _ _ hle).invoke _ _ _ ok


private def getterBody : Suite :=
  .cons (.ret (.binary .and (.binary .shr (.variable 24) (.variable 25))
    (.binary .sub (.binary .shl (.numeral 1) (.variable 26)) (.numeral 1)))) .nil

set_option maxRecDepth 8192 in
private theorem getterBody_checked : (suites frames pieces)[4]? = some getterBody := by
  rfl

set_option maxRecDepth 4096 in
/-- The integer evaluator reads exactly the advertised bit field for
the source's `get` definition, with depth 32. -/
theorem evaluateSourceGet (x offset width : Nat) :
    evaluate (fun i => if i < 0 ∨ 65536 ≤ i then 0 else Int.ofNat (rom i.toNat))
      frames pieces 32 4 [x, offset, width] =
      some (Int.ofNat ((x >>> offset) &&& ((1 <<< width) - 1))) := by
  unfold evaluate
  rw [call, getterBody_checked]
  have decodedFrame : frames[4]? = some ⟨123, 23, [24, 25, 26], 27⟩ := by rfl
  rw [decodedFrame]
  have mask : Int.sub (Int.ofNat ((1 : Nat) <<< width)) (Int.ofNat 1) =
      Int.ofNat (((1 : Nat) <<< width) - 1) := by
    symm
    exact Int.ofNat_sub (by rw [Nat.shiftLeft_eq, one_mul]; exact Nat.two_pow_pos width)
  have no : ¬ (offset : Int) < 0 := not_lt.mpr (by omega)
  have nw : ¬ (width : Int) < 0 := not_lt.mpr (by omega)
  simp [defineArguments, getterBody, evalSuite, evalStatement, evalExpr, binary]
  simp only [if_neg no, if_neg nw, Option.bind_some]
  change some (bitAnd (Int.ofNat (x >>> offset)) (Int.sub (Int.ofNat ((1 : Nat) <<< width)) (Int.ofNat 1))) =
    some (Int.ofNat ((x >>> offset) &&& ((1 <<< width) - 1)))
  rw [mask]
  rfl


end ChainGap.WordVM.Source
