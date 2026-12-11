import ChainGap.Definitions
import ChainGap.WordVM
import RobustGap.Analysis

/-! Indexed rational entries of the level-one table in §14. All operations
use one four-site column and a bounded number of candidate rows. -/
namespace ChainGap
open RobustGap
open scoped Matrix.Norms.L2Operator

abbrev Word := Fin 4 → ℕ


def isData (a : ℕ) : Bool := decide (2 ≤ a)
def simulator (a : ℕ) : ℕ := (a - 2) % simulatorDimension
def marking (a : ℕ) : ℕ := (a - 2) / (4 * simulatorDimension)
def letter (a : ℕ) : ℕ := ((a - 2) / simulatorDimension) % 4

def dataLabel (x mark kind : ℕ) : ℕ := 2 + x + (4 * mark + kind) * simulatorDimension

def changedLetter (word : Word) (i : Fin 4) (newLetter : ℕ) : Word :=
  Function.update word i (dataLabel (simulator (word i)) (marking (word i)) newLetter)

def pack (col : Word) (start width : ℕ) : ℕ :=
  Id.run do
    let mut n := 0
    for j in List.range width do
      if h : start + j < 4 then
        n := n + simulator (col ⟨start + j, h⟩) * 2 ^ (siteWidth * j)
    return n

def install (col : Word) (start width Y : ℕ) : Word :=
  fun i => if start ≤ i.val ∧ i.val < start + width then
    let x := Y / 2 ^ (siteWidth * (i.val - start)) % simulatorDimension
    dataLabel x (marking (col i)) (letter (col i))
  else col i

def deltaEntry (row target : Word) (a : ℚ) : ℚ := if row = target then a else 0
def flag (p : Prop) [Decidable p] : ℚ := if p then 1 else 0
def sign (p : Prop) [Decidable p] : ℚ := if p then -1 else 1

def zPrice (k : ℕ) : ℚ := 1 / (2 : ℚ) ^ (period k - 1)
def tExponent (k : ℕ) : ℕ := 2 ^ (20 * period k + k + 10)
def tPrice (k : ℕ) : ℚ := 1 / (2 : ℚ) ^ tExponent k

def lineEntry (k : ℕ) (closed : Bool) (row col : Word) (i : Fin 4) : ℚ :=
  let a := letter (col i)
  if a < 2 then 0 else
    let z := zPrice k
    ∑ b : Fin 2, deltaEntry row (changedLetter col i (b + 2))
      (sign (b.val + 2 ≠ a) * if closed then z ^ (4 - (b.val + 2) - (a - 2)) / (1 + z ^ 2)
        else 1 / 2)

def padEntry (row col : Word) : ℚ :=
  deltaEntry row col ((2 : ℚ) ^ 50 *
    ((if col 0 = 0 then -1 else if col 0 = 1 then 2 else 0) +
      (if col 3 = 1 then -1 else if col 3 = 0 then 2 else 0)))

def unitEntry (k : ℕ) (row col : Word) (i : Fin 4) : ℚ :=
  let a := col i
  if a < 2 then 0 else
    let m := marking a
    (deltaEntry row col
      (flag (simulator a % 2 ^ 43024 / 4 ≠ m) + tPrice k / (period k) +
        if m = 0 then 0 else flag (letter a = 1)) +
      if m = 0 then 0 else lineEntry k false row col i) / 4

def moveEntry (row col : Word) (i j : Fin 4) (bit : Fin 2) : ℚ :=
  let head := bit.val + 2
  let x := letter (col i)
  let y := letter (col j)
  let a := (1 : ℚ) / 2 ^ bit.val
  if x = head ∧ y = 1 then
    deltaEntry row col (a ^ 2) + deltaEntry row (changedLetter (changedLetter col i 0) j head) (-a)
  else if x = 0 ∧ y = head then
    deltaEntry row col 1 + deltaEntry row (changedLetter (changedLetter col i head) j 1) (-a)
  else 0

def pairEntry (k : ℕ) (row col : Word) (i : Fin 3) : ℚ :=
  let l : Fin 4 := i.castSucc
  let r : Fin 4 := i.succ
  let a := col l
  let b := col r
  let x := letter a
  let y := letter b
  let ends := (if b < 2 then 0 else
      flag ((simulator b % 2 = 1) ≠ (a = 0)) +
        if a = 0 then (2 : ℚ) ^ 20 * (1 - (marking b : ℚ)) else 0) +
    (if a < 2 then 0 else
      flag ((simulator a / 2 % 2 = 1) ≠ (b = 1)) + flag (b = 1 ∧ x = 0))
  let selector := if a < 2 ∨ b < 2 then 0 else
    if marking b ≠ 0 then
      deltaEntry row col (flag (x = 0) - tPrice k) + lineEntry k true row col l
    else deltaEntry row col (flag (¬((x = 0 ∧ y ≠ 1) ∨ (x ≠ 0 ∧ y = 1)))) +
      ∑ bit : Fin 2, moveEntry row col l r bit
  (deltaEntry row col ends + selector) / 3

def active (d : ℕ) : Bool := d.testBit 0
def finalSide (d : ℕ) : Bool := d.testBit 1
def hadamard (d : ℕ) : Bool := d.testBit 2
def diagonalBit (d : ℕ) : Bool := d.testBit 3
def colourCount (u : ℕ) : ℕ := ([3, 1, 7, 3] : List ℕ)[u - 1]?.getD 0

def queryEntry (row col : Word) (i u c : ℕ) : ℚ :=
  if i + u > 4 ∨ c ≥ colourCount u ∨
      (List.range u).any (fun j => if h : i + j < 4 then !(isData (col ⟨i+j,h⟩)) else true)
  then 0
  else
    let X := pack col i u
    let name := 3 + 100 * (u - 1) + c
    let d := WordVM.query 1 name 0 X
    let Y := d / 16
    let diag := deltaEntry row col (if diagonalBit d then 1 else 0)
    let hop := if active d then
      let post := if finalSide d then d else WordVM.query 1 name 0 Y
      let off := if hadamard post then
        let o := 25 * 43024
        let a := Y / 2 ^ o % 2
        let b := Y / 2 ^ (o + 3) % 2
        ∑ x : Fin 2, ∑ y : Fin 2,
          let Z := Y ^^^ ((x.val ^^^ a) <<< o) ^^^ ((y.val ^^^ b) <<< (o + 3))
          deltaEntry row (install col i u Z) (sign ((x.val * a + y.val * b) % 2 = 0) / 4)
      else deltaEntry row (install col i u Y) (-1 / 2)
      deltaEntry row col (1/2) + off
    else 0
    (diag + hop) / ((5 - u : ℕ) : ℚ)

def rawEntry (k : ℕ) (row col : Word) : ℚ :=
  padEntry row col +
  (∑ u : Fin 4, ∑ i : Fin 4, ∑ c : Fin 7, queryEntry row col i (u.val + 1) c) +
  (∑ i : Fin 4, unitEntry k row col i) +
  (∑ i : Fin 3, pairEntry k row col i)

def atSites (x : BoxCfg localDimension 4 1) : Word := fun j => (x (fun _ => j)).val

noncomputable def rawTable (k : ℕ) : LocalTable localDimension :=
  Matrix.of fun row col => (rawEntry k (atSites row) (atSites col) : ℂ)

/-- One fixed rational scale for the entire seed family. -/
def scaleDen : ℕ := 2 * 2 ^ 54 * localDimension ^ 8

noncomputable def scaledSeed (k : ℕ) : LocalTable localDimension :=
  Matrix.of fun row col => ((rawEntry k (atSites row) (atSites col) / scaleDen : ℚ) : ℂ)

end ChainGap
