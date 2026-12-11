import LocalField.StationCleanup
import LocalField.StationTermination
import Lean.Data.Json

/- Render the formal data for byte-level comparison with the paper's external JSON.
   Lean proofs do not use the renderer. -/
open LocalField Lean

private def num (n : ℕ) : Json := toJson n
private def row (fields : List Json) : Json := .arr fields.toArray

private def romRow : RomOp → Json
  | .inc p q => row [toJson "I", num (primeOperand p), num q, num 0]
  | .dec p q z => row [toJson "D", num (primeOperand p), num q, num z]
  | .jump q => row [toJson "J", num 0, num q, num 0]
  | .halt => row [toJson "H", num 0, num 0, num 0]

private def target (terminal : Option ℕ) (address : ℕ) : Json :=
  if terminal = some address then toJson "Y" else num address

private def jobRow (terminal : Option ℕ) : JobMacro → Json
  | .mul d q => row [toJson "MUL", num d, target terminal q, toJson "N"]
  | .div d q z => row [toJson "DIV", num d, target terminal q, target terminal z]
  | .id q => row [toJson "ID", num 0, target terminal q, toJson "N"]
  | .down q => row [toJson "DOWN", num 0, target terminal q, toJson "N"]

private def mulRoles (d : ℕ) : List ArithmeticRole :=
  [.scratch, .input, .take 0] ++ (List.range d).map ArithmeticRole.add ++
    [.returnB, .returnA] ++ ((List.range d).drop 1).reverse.map ArithmeticRole.undo ++
    [.undoA] ++ (List.range d).map ArithmeticRole.rollback ++ [.rollbackA]

private def divRoles (d : ℕ) : List ArithmeticRole :=
  [.scratch, .input] ++ (List.range d).map ArithmeticRole.take ++
    [.add 0, .returnB, .returnA] ++ ((List.range d).drop 1).reverse.map ArithmeticRole.restore ++
    [.restoreB] ++ (List.range d).map ArithmeticRole.restoreA

private def floorRoles (d : ℕ) : List ArithmeticRole :=
  [.scratch, .input] ++ (List.range d).map ArithmeticRole.take ++ [.add 0, .returnB, .returnA]

private def unitTarget (roles : List ArithmeticRole) : ArithmeticRole → Json
  | .yes => toJson "+"
  | .no => toJson "-"
  | .fault => toJson "!"
  | r => num (roles.idxOf r)

private def unitRow (roles : List ArithmeticRole) (r : ArithmeticRow) : Json :=
  let (axis, delta) : String × Int := match r.action with
    | .incA => ("a", 1)
    | .decA => ("a", -1)
    | .incB => ("b", 1)
    | .decB => ("b", -1)
    | .zeroA => ("Z", 0)
    | .zeroB => ("W", 0)
  row [toJson axis, toJson delta, unitTarget roles r.success, unitTarget roles r.blocked]

private def template (roles : List ArithmeticRole) (table : ArithmeticRole → Option ArithmeticRow) :
    Json :=
  row (roles.map (fun role => (table role).elim Json.null (unitRow roles)))

def main (keys : List String) : IO Unit := do
  let rom := printerROM.toList
  let mut templates : List (String × Json) := []
  for k in keys do
    match k.splitOn ":" with
    | [op, raw] =>
      let some d := raw.toNat? | throw (IO.userError s!"Invalid operand in {k}")
      let rows ← match op with
        | "MUL" => pure (template (mulRoles d) (mulRow d))
        | "DIV" => pure (template (divRoles d) (divRow d))
        | "FLOOR" => pure (template (floorRoles d) (floorRow d))
        | _ => throw (IO.userError s!"Unknown template {op}")
      templates := (k, rows) :: templates
    | _ => throw (IO.userError s!"Invalid key {k}")
  let prefixRows := jobPrefix rom
  let jobs := ([0, 1, 2] : List (Fin 3)).map fun j =>
    let code := prefixRows ++ jobCleanup prefixRows.length j
    row (code.map (jobRow (some code.length)))
  IO.println (Json.mkObj
    [("rom", row (rom.map romRow)),
      ("entries", toJson ((List.range rom.length).map (jobAddress rom))),
      ("prefix", row (prefixRows.map (jobRow none))),
      ("jobs", row jobs),
      ("templates", Json.mkObj templates)]).compress
