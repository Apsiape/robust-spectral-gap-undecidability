import RobustGap.DefsC3b
import RobustGap.MemTest
import RobustGap.Witness
import Mathlib.Data.Nat.Dist

/-! Shared definitions for the proof modules and the independent comparator challenge. -/
namespace PlanarGap
open RobustGap Nat.Partrec.Code
open scoped Matrix.Norms.L2Operator
noncomputable section

section

/-- Program zero is the inactive sentinel. Program (e+1) runs code (e) on zero. -/
def programCode (p : ℕ) : Nat.Partrec.Code := Denumerable.ofNat _ (p - 1)

def halts (p : ℕ) : Prop := 0 < p ∧ (eval (programCode p) 0).Dom

def initialRegisters (p : ℕ) : ℕ → ℕ := vecRegs ⟨[p - 1], rfl⟩

def RunsUniversal (P : RegProg) : Prop :=
  ∀ p, RegHalts P (initialRegisters p) ↔ (eval (programCode p) 0).Dom

/-- The choice is made once, independently of levels, programs, and shifts. Its code is finite. -/
noncomputable def interpreter : RegProg := Classical.epsilon RunsUniversal

def stoppedWithin {σ : Type} (step : σ → Option σ) : ℕ → σ → Bool
  | 0, start => (step start).isNone
  | k + 1, start => (step start).elim true (stoppedWithin step k)

noncomputable def terminalAnswer (k p : ℕ) : Bool :=
  (0 < p) && stoppedWithin (regStep interpreter) k (0, initialRegisters p)

end

section

def boxSide : ℕ := 1967

def zoom (C₀ k : ℕ) : ℕ := boxSide * (2 ^ (C₀ + k) + 1)

def period (C₀ : ℕ) : ℕ → ℕ
  | 0 => 1
  | k + 1 => zoom C₀ k * period C₀ k

def vertices (C₀ k : ℕ) : ℕ := 2 ^ ((C₀ + k) / 4)

def tap (C₀ k i : ℕ) : ℕ := boxSide * (128 + 64 * (4 * vertices C₀ k + i)) + 140

def lowerAddress (C₀ : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => lowerAddress C₀ k + period C₀ k * tap C₀ k 0

def address (C₀ p : ℕ) : ℕ := period C₀ p * tap C₀ p 1 + lowerAddress C₀ p

def threshold (C₀ p : ℕ) : ℕ := 2 * address C₀ p + 1

/-- The integer reciprocal of §4.2's selector gap. -/
def selectorGapDen (a : ℕ) : ℕ := 4 * (2 * a + 1) * (a + 1)

def sizeParam (C₀ p : ℕ) : ℕ := 2 + threshold C₀ p + selectorGapDen (threshold C₀ p)

/-- On projecting a register from level (k+1), truncate the program but preserve the answer. -/
def projectRegister (k : ℕ) (c : ℕ × Bool) : ℕ × Bool :=
  (if c.1 ≤ k then c.1 else 0, c.2)

noncomputable def register (K j : ℕ) : ℕ → ℕ × Bool
  | 0 => (j, terminalAnswer K j)
  | t + 1 => projectRegister (K - (t + 1)) (register K j t)

end

section

def levelSide (C₀ L k : ℕ) : ℕ := L / period C₀ k

theorem zoom_gt_one (C₀ k : ℕ) : 1 < zoom C₀ k := by
  have h : 0 < 2 ^ (C₀ + k) := pow_pos (by decide) _
  unfold zoom boxSide
  omega

theorem period_ge_succ (C₀ k : ℕ) : k + 1 ≤ period C₀ k := by
  induction k with
  | zero => simp [period]
  | succ k ih =>
    rw [period]
    have h := Nat.mul_le_mul (show 2 ≤ zoom C₀ k from zoom_gt_one C₀ k) ih
    omega

end

section

def selectorRate (a : ℕ) : ℝ := (1 / 4) / ((a : ℝ) + 1 / 2)

def selectorGap (a : ℕ) : ℝ := selectorRate a / (2 * ((a : ℝ) + 1))

def selectorEnergy (a ones walls : ℕ) (bonus first : Bool) : ℝ :=
  (walls : ℝ) + selectorRate a * ones - if bonus && first then 1 / 4 else 0

def idealOnes (a length : ℕ) (bonus : Bool) : ℕ :=
  if bonus && decide (length ≤ a) then length else 0

def idealEnergy (a length : ℕ) (bonus : Bool) : ℝ :=
  selectorEnergy a (idealOnes a length bonus) 0 (bonus && decide (length ≤ a)) true

end

section

abbrev SquareTable (q : ℕ) := Table q 3 2

abbrev radius : ℚ := 1 / 16

abbrev Coordinates := ℕ × List (List (ℕ × ℕ))

noncomputable def decodeTable {q D : ℕ} (e : BoxCfg q 3 2 ≃ Fin D) (c : Coordinates) :
    SquareTable q :=
  ratTable e c.1 c.2

/-- A name computes rational Hermitian tables at a prescribed operator-norm precision. -/
def HasTableName {q D : ℕ} (e : BoxCfg q 3 2 ≃ Fin D) (V : SquareTable q) : Prop :=
  ∃ name : ℕ → Coordinates, Computable name ∧
    ∀ k, 0 < (name k).1 ∧ ‖decodeTable e (name k) - V‖ ≤ 1 / (2 : ℝ) ^ k

def residualDen (C₀ scale c d p : ℕ) : ℕ :=
  2 ^ (scale + c) * sizeParam C₀ p ^ d

noncomputable def tolerance (C₀ scale c d p : ℕ) : ℝ :=
  1 / (residualDen C₀ scale c d p : ℝ)

end

section
variable {q D : ℕ}

def family (e : BoxCfg q 3 2 ≃ Fin D) (T : ℕ → SquareTable q) (n : ℕ) : SquareTable q :=
  T n.unpair.1 - paperList e radius n.unpair.2

def checkedCoordinates (D : ℕ) (j : ℕ) : Coordinates :=
  let c := Denumerable.ofNat Coordinates j
  bif (decide (0 < c.1) && memTest radius D c.1 c.2) then c else (1, [])

/-- An exact uniform rational description in the fixed basis, as a difference of two coded tables. -/
def ExactFamily (e : BoxCfg q 3 2 ≃ Fin D) (F : ℕ → SquareTable q) : Prop :=
  ∃ name : ℕ → Coordinates × Coordinates, Computable name ∧
    ∀ n, F n = decodeTable e (name n).1 - decodeTable e (name n).2

/-- A seed's isolated one-level band and the approximation of the two-wall band. -/
def SeedSpectra {ι : ℕ → Type} [∀ L, Fintype (ι L)] [∀ L, DecidableEq (ι L)]
    (Vol : ∀ L, SquareTable q → Matrix (ι L) (ι L) ℂ)
    (T : ℕ → SquareTable q) (C₀ scale c d : ℕ) : Prop :=
  ∀ p, 0 < p → ∀ W : SquareTable q, W.IsHermitian → ‖W‖ < tolerance C₀ scale c d p →
    (halts p → Gapped (fun L => Vol L (T p + W))) ∧
    (¬ halts p → Gapless (fun L => Vol L (T p + W)))

/-- Every image program has the promised label. The index map is total, including at the sentinel. -/
def IndexReduction {ι : ℕ → Type} [∀ L, Fintype (ι L)] [∀ L, DecidableEq (ι L)]
    (Vol : ∀ L, SquareTable q → Matrix (ι L) (ι L) ℂ)
    (F : ℕ → SquareTable q) (V : SquareTable q) (index : ℕ → ℕ) : Prop :=
  Computable index ∧
    ∀ p, 0 < p →
      (halts p → index p ∈ gappedSetVia Vol F V) ∧
      (¬ halts p → index p ∈ gaplessSetVia Vol F V)

end

section

abbrev Word (α : Type) (L : ℕ) := Site 2 L → α

abbrev Patch (α : Type) (r : ℕ) := Site 2 (2 * r + 1) → Option α

/-- Read a centered oriented patch, using the exterior code at missing positions. -/
def readPatch {α : Type} {L : ℕ} (w : Word α L) (r : ℕ) (x : Site 2 L) : Patch α r :=
  fun u =>
    if h : ∀ i : Fin 2, r ≤ (x i : ℕ) + (u i : ℕ) ∧ (x i : ℕ) + (u i : ℕ) - r < L then
      some (w (fun i => ⟨(x i : ℕ) + (u i : ℕ) - r, (h i).2⟩))
    else none

def histogram {α : Type} [DecidableEq α] {L r : ℕ} (w : Word α L) (patch : Patch α r) : ℕ :=
  (Finset.univ.filter fun x => readPatch w r x = patch).card

def histogramDistance {α : Type} [Fintype α] [DecidableEq α] {L : ℕ}
    (r : ℕ) (u v : Word α L) : ℕ :=
  ∑ pat : Patch α r, Nat.dist (histogram u pat) (histogram v pat)

theorem existsLargePeriod (C₀ r : ℕ) : ∃ k, 10 * (r + 1) < period C₀ k :=
  ⟨10 * (r + 1), (Nat.lt_succ_self _).trans_le (period_ge_succ _ _)⟩

noncomputable def observationPeriod (C₀ r : ℕ) : ℕ :=
  period C₀ (Nat.find (existsLargePeriod C₀ r) + 1)

/-- Theorem 5.1, with the actual clean-word predicate carried by the array failure counter. -/
def HistogramInput (α : Type) [Fintype α] [DecidableEq α] (C₀ : ℕ)
    (failures : ∀ L, Word α L → ℕ) : Prop :=
  (∀ L, 0 < L → ∃ u, failures L u = 0) ∧
    ∃ C : ℕ, 0 < C ∧ ∀ L r, 0 < L →
      observationPeriod C₀ r ≤ C * (1 + r) ^ 3 ∧
        ∀ u v, failures L u = 0 →
          histogramDistance r v u ≤ C * (observationPeriod C₀ r) ^ 4 * (failures L v + 1)

end

section
variable {q : ℕ} {ι : ℕ → Type} [∀ L, Fintype (ι L)] [∀ L, DecidableEq (ι L)]

/-- The manuscript uses a one-site collar, so the cheap segment has physical length (L-3). -/
def wallRank (L : ℕ) : ℕ := (L - 3) ^ 2

def IsolatedLowestBand (H : ∀ L, Matrix (ι L) (ι L) ℂ) (rank : ℕ → ℕ) : Prop :=
  ∃ γ : ℝ, 0 < γ ∧ ∃ L₀, ∀ L ≥ L₀,
    0 < rank L ∧ rank L < (sortedEigs (H L)).length ∧
      γ ≤ eigAt (H L) (rank L) - eigAt (H L) (rank L - 1)

/-- Stability of the bottom band under a permitted residual. The one-level case also specifies
its ground multiplicity, so the isolated lowest eigenvalue is a simple ground. -/
def StabilityInput (Vol : ∀ L, SquareTable q → Matrix (ι L) (ι L) ℂ)
    (T : ℕ → SquareTable q) (C₀ scale c d : ℕ) : Prop :=
  ∀ p, 0 < p → ∀ W : SquareTable q, W.IsHermitian → ‖W‖ < tolerance C₀ scale c d p →
    (halts p → IsolatedLowestBand (fun L => Vol L (T p + W)) (fun _ => 1) ∧
      ∃ L₀, ∀ L ≥ L₀, (eigs (Vol L (T p + W))).count (eigAt (Vol L (T p + W)) 0) = 1) ∧
    (¬ halts p → IsolatedLowestBand (fun L => Vol L (T p + W)) wallRank)

/-- Conclusion of the finite-volume two-wall approximation. The approximating eigenvalue is
chosen from the isolated band and the interval starts at the finite-volume ground energy. -/
def TwoWallBandInput (Vol : ∀ L, SquareTable q → Matrix (ι L) (ι L) ℂ)
    (T : ℕ → SquareTable q) (C₀ scale c d : ℕ) : Prop :=
  ∀ p, 0 < p → ∀ W : SquareTable q, W.IsHermitian → ‖W‖ < tolerance C₀ scale c d p →
    ¬ halts p →
    ∃ width : ℝ, 0 < width ∧ ∀ ε : ℝ, 0 < ε → ∃ L₀, ∀ L ≥ L₀,
      ∀ energy ∈ Set.Icc (eigAt (Vol L (T p + W)) 0) (eigAt (Vol L (T p + W)) 0 + width),
        ∃ k < wallRank L, eigAt (Vol L (T p + W)) k ∈ eigs (Vol L (T p + W)) ∧
          dist energy (eigAt (Vol L (T p + W)) k) ≤ ε

end

section

structure LetterRule (α : Type) where
  blank : α
  unary : (Fin 4 → Bool) → α → Bool
  right : α → α → Bool
  down : α → α → Bool
  pulse : α → Bool

/-- The collar flag and supplemental registers of §§3.1–3.2 and 5.1. -/
structure ProgramSite (C₀ : ℕ) (α : Type) where
  present : Bool
  letter : α
  z : Bool
  beam : Bool
  answer : Option (Fin (tap C₀ 0 2 + 1) × Bool)
  horizontal : Bool
  vertical : Bool
deriving DecidableEq

abbrev LocalWord (C₀ : ℕ) (α : Type) := Cell 3 2 → ProgramSite C₀ α

def point (x y : Fin 3) : Cell 3 2 := ![x,y]

abbrev middle : Cell 3 2 := point 1 1


def blankSite {α : Type} (rule : LetterRule α) (C₀ : ℕ) : ProgramSite C₀ α :=
  ⟨false, rule.blank, false, false, none, false, false⟩

def transportNext {C₀ : ℕ} :
    Option (Fin (tap C₀ 0 2 + 1) × Bool) → Option (Fin (tap C₀ 0 2 + 1) × Bool)
  | none => none
  | some (k, b) => if h : (k : ℕ) < tap C₀ 0 2 then some (⟨k + 1, by omega⟩, b) else none

def answerValid {C₀ : ℕ} {α : Type} (rule : LetterRule α)
    (x : ProgramSite C₀ α) (atNorth atWest : Bool) (pred : ProgramSite C₀ α) : Bool :=
  let propagation :=
    if atNorth && atWest then
      match x.answer with
      | some (k, _) => decide ((k : ℕ) = 0)
      | none => false
    else if atNorth || atWest || !pred.present then x.answer.isNone
    else decide (x.answer = transportNext pred.answer)
  let agrees :=
    match x.answer with
    | some (k, b) => if (k : ℕ) = tap C₀ 0 2 then b == rule.pulse x.letter else true
    | none => true
  propagation && agrees

def wallPrice (C₀ p : ℕ) : ℝ := selectorGap (threshold C₀ p) / 100

def hoppingStrength (C₀ p : ℕ) : ℝ := wallPrice C₀ p / 100

/-- The terms of one local entry, before their program-dependent rational weights are applied. -/
structure SeedCounts where
  fixedCost : ℕ
  fixedGain : ℕ
  selectorSites : ℕ
  bonusSites : ℕ
  walls : ℕ
  hops : ℕ

def SeedCounts.mass (c : SeedCounts) : ℕ :=
  c.fixedCost + c.fixedGain + c.selectorSites + c.bonusSites + c.walls + c.hops

def SeedCounts.value (c : SeedCounts) (C₀ p : ℕ) : ℝ :=
  (c.fixedCost : ℝ) - c.fixedGain + selectorRate (threshold C₀ p) * c.selectorSites -
    (1 / 4) * c.bonusSites + wallPrice C₀ p * c.walls - hoppingStrength C₀ p * c.hops

def flagCount (b : Bool) : ℕ := if b then 1 else 0

/-- The diagonal terms of §5.1 count the same local tests for every program. -/
def diagonalCounts {C₀ : ℕ} {α : Type} [DecidableEq α] (rule : LetterRule α)
    (M : ℕ) (u : LocalWord C₀ α) : SeedCounts :=
  let x := u middle
  let n := u (point 1 0)
  let e := u (point 2 1)
  let s := u (point 1 2)
  let w := u (point 0 1)
  let nw := u (point 0 0)
  let sw := u (point 0 2)
  let se := u (point 2 2)
  let N := !n.present
  let E := !e.present
  let S := !s.present
  let W := !w.present
  let flagCost := ∑ loc : Cell 3 2, if loc = middle then 0 else M * flagCount (u loc).present
  let flagGain := 10 * M * flagCount x.present
  let exterior := ∑ loc : Cell 3 2, flagCount (!((u loc).present) && decide (u loc ≠ blankSite rule C₀))
  let arrayCost := flagCount (!rule.unary ![N,E,S,W] x.letter) +
    flagCount (e.present && !rule.right x.letter e.letter) +
    flagCount (s.present && !rule.down x.letter s.letter)
  let beamValue := (N && W) || (!N && !W && x.z && nw.present && nw.beam)
  let beamCost := flagCount (x.beam != beamValue) +
    flagCount (x.beam && !(se.present && se.z) && !rule.pulse x.letter)
  let corner := (x.answer.map Prod.snd).getD false
  let cheap := flagCount (N && e.present && (x.horizontal == e.horizontal)) +
    flagCount (W && s.present && (x.vertical == s.vertical))
  let expensive := flagCount (E && s.present && (x.horizontal == s.horizontal)) +
    flagCount (S && e.present && (x.vertical == e.vertical)) +
    flagCount (!(N || E) && x.horizontal) + flagCount (!(W || S) && x.vertical) +
    flagCount (E && S && x.horizontal) + flagCount (E && S && x.vertical) +
    flagCount (N && W && (x.horizontal == corner)) + flagCount (N && W && (x.vertical == corner))
  { fixedCost := flagCost + exterior + if x.present then
      arrayCost + flagCount (sw.present && (x.z != sw.z)) + beamCost +
        flagCount (!answerValid rule x N W nw) else 0
    fixedGain := flagGain
    selectorSites := flagCount (x.present && x.z)
    bonusSites := flagCount (x.present && N && x.z)
    walls := if x.present then cheap + 10 * expensive else 0
    hops := 0 }

def diagonalCost {C₀ : ℕ} {α : Type} [DecidableEq α] (rule : LetterRule α)
    (p M : ℕ) (u : LocalWord C₀ α) : ℝ :=
  (diagonalCounts rule M u).value C₀ p

def flipHorizontal {C₀ : ℕ} {α : Type} (u : LocalWord C₀ α) : LocalWord C₀ α :=
  Function.update u middle { u middle with horizontal := !(u middle).horizontal }

def flipVertical {C₀ : ℕ} {α : Type} (u : LocalWord C₀ α) : LocalWord C₀ α :=
  Function.update u middle { u middle with vertical := !(u middle).vertical }

def canFlipHorizontal {C₀ : ℕ} {α : Type} (u : LocalWord C₀ α) : Bool :=
  (u middle).present && !(u (point 1 0)).present &&
    (u (point 0 1)).present && (u (point 2 1)).present &&
    ((u (point 0 1)).horizontal != (u (point 2 1)).horizontal)

def canFlipVertical {C₀ : ℕ} {α : Type} (u : LocalWord C₀ α) : Bool :=
  (u middle).present && !(u (point 0 1)).present &&
    (u (point 1 0)).present && (u (point 1 2)).present &&
    ((u (point 1 0)).vertical != (u (point 1 2)).vertical)

/-- A two-way check makes the off-diagonal convention Hermitian on all local flag patterns. -/
def hopPairCount {C₀ : ℕ} {α : Type} [DecidableEq α]
    (canFlip : LocalWord C₀ α → Bool) (flip : LocalWord C₀ α → LocalWord C₀ α)
    (u v : LocalWord C₀ α) : ℕ :=
  flagCount ((canFlip u && decide (v = flip u)) && (canFlip v && decide (u = flip v)))

def hopPair {C₀ : ℕ} {α : Type} [DecidableEq α]
    (canFlip : LocalWord C₀ α → Bool) (flip : LocalWord C₀ α → LocalWord C₀ α)
    (u v : LocalWord C₀ α) : ℝ :=
  (hopPairCount canFlip flip u v : ℝ)

def bareTable {C₀ q : ℕ} {α : Type} [DecidableEq α] (rule : LetterRule α)
    (e : ProgramSite C₀ α ≃ Fin q) (p M : ℕ) : SquareTable q :=
  Matrix.of fun x y =>
    let u : LocalWord C₀ α := e.symm ∘ x
    let v : LocalWord C₀ α := e.symm ∘ y
    (((if x = y then diagonalCost rule p M u else 0) -
      hoppingStrength C₀ p * (hopPair canFlipHorizontal flipHorizontal u v +
        hopPair canFlipVertical flipVertical u v)) : ℝ)

end

section

def oneBasis : BoxCfg 1 3 2 ≃ Fin 1 := Equiv.ofUnique _ _

def onlyCfg : BoxCfg 1 3 2 := fun _ => 0

def mockCoordinates (p : ℕ) : Coordinates := (p + 2, [[(p + 3, p + 2)]])

def mockSeed (p : ℕ) : SquareTable 1 := decodeTable oneBasis (mockCoordinates p)

def center (p : ℕ) : ℝ := 1 / ((p : ℝ) + 2)

def Good (A : SquareTable 1) : Prop :=
  ∃ p, 0 < p ∧ halts p ∧ |(A onlyCfg onlyCfg).re - center p| < tolerance 16 0 3 2 p

def mockBand (L : ℕ) (i : Fin (wallRank L + 2)) : ℝ :=
  if (i : ℕ) < wallRank L then ((i : ℕ) : ℝ) / ((wallRank L - 1 : ℕ) : ℝ) else 2

open Classical in
def mockVolume (L : ℕ) (A : SquareTable 1) : Matrix (Fin (wallRank L + 2)) (Fin (wallRank L + 2)) ℂ :=
  if Good A then Witness.gapM (wallRank L) else Witness.diagR (mockBand L)

end

/-- Local failure count for the unselected letter rule. The orientation is north, east,
south, west. Each outgoing edge is counted once. -/
def boardFaults {A : ℕ} (rule : LetterRule (Fin A)) (L : ℕ) (word : Word (Fin A) L) : ℕ :=
  ∑ pos : Site 2 L,
    let x := pos 0
    let y := pos 1
    let N := decide ((y : ℕ) = 0)
    let W := decide ((x : ℕ) = 0)
    let E := decide ((x : ℕ) + 1 = L)
    let S := decide ((y : ℕ) + 1 = L)
    let localFailure : ℕ := if rule.unary ![N,E,S,W] (word pos) then 0 else 1
    let horizontalFailure : ℕ := if h : (x : ℕ) + 1 < L then
      if rule.right (word pos) (word ![⟨(x : ℕ) + 1, h⟩, y]) then 0 else 1 else 0
    let verticalFailure : ℕ := if h : (y : ℕ) + 1 < L then
      if rule.down (word pos) (word ![x, ⟨(y : ℕ) + 1, h⟩]) then 0 else 1 else 0
    localFailure + horizontalFailure + verticalFailure

/-- The normalized table that appears in each countershift column of §9. -/
noncomputable def scaledSeed {A C₀ q : ℕ} (rule : LetterRule (Fin A))
    (alphabet : ProgramSite C₀ (Fin A) ≃ Fin q) (M scale p : ℕ) : SquareTable q :=
  ((1 / (2 : ℝ) ^ scale : ℝ) : ℂ) • bareTable rule alphabet p M


/-- The full entry uses the diagonal counts only on the diagonal and the two hop tests on every
pair. The counts themselves have no dependence on the program. -/
def physicalEntryCounts {A C₀ q : ℕ} (rule : LetterRule (Fin A))
    (alphabet : ProgramSite C₀ (Fin A) ≃ Fin q) (M : ℕ) (x y : BoxCfg q 3 2) : SeedCounts :=
  let u := alphabet.symm ∘ x
  let v := alphabet.symm ∘ y
  let counts := if x = y then diagonalCounts rule M u else ⟨0, 0, 0, 0, 0, 0⟩
  { counts with hops := hopPairCount canFlipHorizontal flipHorizontal u v +
      hopPairCount canFlipVertical flipVertical u v }

/-- A single integer bounds the sum of the entry norms, independently of the program. -/
def bareSeedBound {A C₀ q : ℕ} (rule : LetterRule (Fin A))
    (alphabet : ProgramSite C₀ (Fin A) ≃ Fin q) (M : ℕ) : ℕ :=
  ∑ x : BoxCfg q 3 2, ∑ y : BoxCfg q 3 2, (physicalEntryCounts rule alphabet M x y).mass

/-- The dyadic scaling exponent is fixed before choosing a program or perturbation. -/
def physicalScale {A C₀ q : ℕ} (rule : LetterRule (Fin A))
    (alphabet : ProgramSite C₀ (Fin A) ≃ Fin q) (M : ℕ) : ℕ :=
  2 * bareSeedBound rule alphabet M + 1

/-- This common denominator clears the wall, hopping, selector, and bonus denominators. -/
def entryDenominator (a : ℕ) : ℕ := 10000 * selectorGapDen a

def SeedCounts.positiveNumerator (c : SeedCounts) (a : ℕ) : ℕ :=
  entryDenominator a * c.fixedCost + (20000 * (a + 1)) * c.selectorSites + 100 * c.walls

def SeedCounts.negativeNumerator (c : SeedCounts) (a : ℕ) : ℕ :=
  entryDenominator a * c.fixedGain + (2500 * selectorGapDen a) * c.bonusSites + c.hops

def seedDenominator (C₀ scale p : ℕ) : ℕ :=
  2 ^ scale * entryDenominator (threshold C₀ p)

/-- The coordinate offset is the denominator plus the signed numerator. All entries are real. -/
def seedCoordinates {A C₀ q D : ℕ} (rule : LetterRule (Fin A))
    (alphabet : ProgramSite C₀ (Fin A) ≃ Fin q) (e : BoxCfg q 3 2 ≃ Fin D)
    (M scale p : ℕ) : Coordinates :=
  let a := threshold C₀ p
  let den := seedDenominator C₀ scale p
  (den, List.ofFn fun i : Fin D => List.ofFn fun j : Fin D =>
    let coeff := physicalEntryCounts rule alphabet M (e.symm i) (e.symm j)
    (den + coeff.positiveNumerator a - coeff.negativeNumerator a, den))

end
end PlanarGap
