import Mathlib.Analysis.Matrix.PosDef
import RobustGap.Defs

/-!
# Lean core for the robust spectral-gap paper, Section 9.1 (C3a): definitions and statements

Section 9.1 of the paper (family.tex, "Normalization and computable shifts"):

> In a fixed rational Hermitian basis enumerate all rational-coordinate tables `D_j` with
> `‖D_j‖ < 2r`. The list is computable and dense. Strict membership is decidable by positive
> definiteness of `2rI ± D_j`, using exact rational leading principal minors (Sylvester's
> criterion). Indexing the list by canonical rational coordinates makes a listed table's index
> computable from its coordinates; repetitions are harmless.

`RobustGap.Defs` states the effective part of this paragraph as the named hypothesis
`EffectiveIndex`. This file states what is proved instead:
* `NormLtIffPosDef`: for Hermitian `X` and `t > 0`, `‖X‖ < t ↔ t•1 - X ≻ 0 ∧ t•1 + X ≻ 0`;
* `SylvesterCriterion`: a complex matrix is positive definite iff it is Hermitian and every
  leading principal minor is positive;
* `StrictMembershipByMinors`, `StrictMembershipDecidable`: for canonical coordinates, the strict
  membership `‖D‖ < 2r` is the positivity of the leading principal minors of `2rI ± D`, and a
  computable exact test decides it;
* `paperList`: the paper's list `(D_j)`, defined from the canonical coordinates of `RobustGap.Defs`;
  `PaperListClauses`: the four list clauses of Theorem 2.1 hold for it; `PaperListEffective`:
  `EffectiveIndex` holds for it;
* `InseparabilityVia'`, `InseparabilityThmA'`: the inseparability step of Theorem A with
  `EffectiveIndex` removed from the hypotheses (the list is the paper's own list);
  `SeedsInterfaceSatisfiable'`: the new hypothesis set is jointly satisfiable.

Positive definiteness of complex matrices uses Mathlib's `Matrix.PosDef` with the partial order
of `ComplexOrder` (`0 < z` iff `z` is a positive real).
-/

open scoped Matrix.Norms.L2Operator ComplexOrder

namespace RobustGap

noncomputable section

/-! ## 1. Canonical-coordinate tables in the enumerated basis, and the paper's list -/

/-- The canonical-coordinate table with coordinates `rows` at scale `N`, as a matrix on the
enumerated basis `Fin Dm` (so `ratTable e N rows` is this matrix read through `e`). -/
def ratMat (Dm N : ℕ) (rows : List (List (ℕ × ℕ))) : Matrix (Fin Dm) (Fin Dm) ℂ :=
  Matrix.of fun i j => ratEntry N rows i j

/-- **The paper's list `(D_j)`** (Section 9.1), in the fixed basis enumerated by `e`. The index `j`
is decoded (Mathlib's `Denumerable` bijection) into canonical coordinates `(N, rows)`; `D_j` is the
table with these coordinates when `N > 0` and its norm is `< 2r`, and the table `0` otherwise
(itself a listed table). -/
def paperList {q R d Dm : ℕ} (e : BoxCfg q R d ≃ Fin Dm) (r : ℚ) (j : ℕ) : Table q R d :=
  if 0 < (Denumerable.ofNat (ℕ × List (List (ℕ × ℕ))) j).1 ∧
      ‖ratTable e (Denumerable.ofNat (ℕ × List (List (ℕ × ℕ))) j).1
        (Denumerable.ofNat (ℕ × List (List (ℕ × ℕ))) j).2‖ < 2 * (r : ℝ)
  then ratTable e (Denumerable.ofNat (ℕ × List (List (ℕ × ℕ))) j).1
    (Denumerable.ofNat (ℕ × List (List (ℕ × ℕ))) j).2
  else 0

/-! ## 2. Statements -/

/-- **The operator norm by positive definiteness.** For a Hermitian matrix `X` and real `t > 0`:
`‖X‖ < t ↔ (t•1 - X).PosDef ∧ (t•1 + X).PosDef` (operator norm). -/
def NormLtIffPosDef : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (X : Matrix ι ι ℂ) (t : ℝ), X.IsHermitian → 0 < t →
    (‖X‖ < t ↔ ((t : ℂ) • (1 : Matrix ι ι ℂ) - X).PosDef ∧ ((t : ℂ) • (1 : Matrix ι ι ℂ) + X).PosDef)

/-- **Sylvester's criterion.** A complex square matrix is positive definite iff it is
Hermitian and all its leading principal minors are positive. -/
def SylvesterCriterion : Prop :=
  ∀ (n : ℕ) (M : Matrix (Fin n) (Fin n) ℂ),
    M.PosDef ↔ M.IsHermitian ∧
      ∀ (k : ℕ) (hk : k ≤ n), 0 < (M.submatrix (Fin.castLE hk) (Fin.castLE hk)).det

/-- **Section 9.1, strict membership by exact principal minors.** For canonical coordinates, the
table `D` read through any enumeration `e` has `‖D‖ < 2r` iff every leading principal minor of
`2rI - D` and of `2rI + D` (in the enumerated basis) is positive. -/
def StrictMembershipByMinors : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (Dm : ℕ) (e : ι ≃ Fin Dm) (r : ℚ) (N : ℕ)
    (rows : List (List (ℕ × ℕ))), 0 < r →
    (‖ratTable e N rows‖ < 2 * (r : ℝ) ↔
      ∀ (k : ℕ) (hk : k ≤ Dm),
        0 < ((((2 * (r : ℝ) : ℝ) : ℂ) • (1 : Matrix (Fin Dm) (Fin Dm) ℂ) - ratMat Dm N rows).submatrix
          (Fin.castLE hk) (Fin.castLE hk)).det ∧
        0 < ((((2 * (r : ℝ) : ℝ) : ℂ) • (1 : Matrix (Fin Dm) (Fin Dm) ℂ) + ratMat Dm N rows).submatrix
          (Fin.castLE hk) (Fin.castLE hk)).det)

/-- **Section 9.1, "strict membership is decidable".** For every fixed `Dm` and rational `r > 0`
there is a total computable test on canonical coordinates `(N, rows)`, `N > 0`, that returns
`true` exactly when the table has norm `< 2r` (in every enumerated basis of size `Dm`). -/
def StrictMembershipDecidable : Prop :=
  ∀ (Dm : ℕ) (r : ℚ), 0 < r →
    ∃ test : ℕ → List (List (ℕ × ℕ)) → Bool, Computable₂ test ∧
      ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (e : ι ≃ Fin Dm) (N : ℕ)
        (rows : List (List (ℕ × ℕ))), 0 < N →
        (test N rows = true ↔ ‖ratTable e N rows‖ < 2 * (r : ℝ))

/-- **The four list clauses of Theorem 2.1 for the paper's list**: every `D_j` is Hermitian, has
rational coordinates and norm `< 2r`, and every such table is some `D_j` (for `0 < r ≤ 1/2`;
the paper has `r < 1/8`). -/
def PaperListClauses : Prop :=
  ∀ (q R d Dm : ℕ) (e : BoxCfg q R d ≃ Fin Dm) (r : ℚ), 0 < r → r ≤ 1 / 2 →
    (∀ j, (paperList e r j).IsHermitian ∧ IsRationalTable (paperList e r j) ∧
        ‖paperList e r j‖ < 2 * (r : ℝ)) ∧
      ∀ X : Table q R d, X.IsHermitian → IsRationalTable X → ‖X‖ < 2 * (r : ℝ) →
        ∃ j, paperList e r j = X

/-- **`EffectiveIndex` holds for the paper's list**: a computable map from canonical coordinates to
an index of the same table, defined on every table of norm `< 2r`. -/
def PaperListEffective : Prop :=
  ∀ (q R d Dm : ℕ) (e : BoxCfg q R d ≃ Fin Dm) (S : SeedData q R d),
    0 < S.r → S.D = paperList e S.r → EffectiveIndex e S

/-- **Inseparability step of Theorem A** for any volume procedure, CONDITIONAL on Theorem 2.1
(`SeedsTheorem`) for the paper's own list `D = paperList e r` and on the interpreter facts
(`InterpreterSpec`); the hypothesis `EffectiveIndex` of `InseparabilityVia` is discharged. -/
def InseparabilityVia' : Prop :=
  ∀ (q R d Dm : ℕ) (ι : ℕ → Type) [∀ L, Fintype (ι L)] [∀ L, DecidableEq (ι L)]
    (Vol : ∀ L, Table q R d → Matrix (ι L) (ι L) ℂ) (S : SeedData q R d)
    (e : BoxCfg q R d ≃ Fin Dm),
    S.D = paperList e S.r → SeedsTheorem Vol S → InterpreterSpec S →
    ∀ (fam : ℕ → Table q R d) (colIdx : ℕ → ℕ → ℕ), Computable₂ colIdx →
      (∀ p j, 1 ≤ p → fam (colIdx p j) = S.col p j) →
      ∀ V : Table q R d, V.IsHermitian → ‖V‖ < (S.r : ℝ) →
        ¬ HasDecidableSeparator (gappedSetVia Vol fam V) (gaplessSetVia Vol fam V)

/-- **Inseparability step of Theorem A** on open three-dimensional cubes (equation (2.1)),
CONDITIONAL only on Theorem 2.1 for the paper's own list and on the interpreter facts. -/
def InseparabilityThmA' : Prop :=
  ∀ (q R Dm : ℕ) (S : SeedData q R 3) (e : BoxCfg q R 3 ≃ Fin Dm),
    S.D = paperList e S.r →
    SeedsTheorem (fun L h => volumeHam q R 3 L h) S → InterpreterSpec S →
    ∀ (fam : ℕ → Table q R 3) (colIdx : ℕ → ℕ → ℕ), Computable₂ colIdx →
      (∀ p j, 1 ≤ p → fam (colIdx p j) = S.col p j) →
      ∀ V : Table q R 3, V.IsHermitian → ‖V‖ < (S.r : ℝ) →
        ¬ HasDecidableSeparator (gappedSet fam V) (gaplessSet fam V)

/-- Non-vacuity of the new hypothesis set: the paper's list, Theorem 2.1 for it (with an explicit
volume procedure), the interpreter facts and the family/pairing hypotheses hold at once. -/
def SeedsInterfaceSatisfiable' : Prop :=
  ∃ (q R Dm : ℕ) (Vol : ∀ L : ℕ, Table q R 3 → Matrix (Fin (L + 2)) (Fin (L + 2)) ℂ)
    (S : SeedData q R 3) (e : BoxCfg q R 3 ≃ Fin Dm) (fam : ℕ → Table q R 3)
    (colIdx : ℕ → ℕ → ℕ),
    S.D = paperList e S.r ∧ SeedsTheorem Vol S ∧ InterpreterSpec S ∧ Computable₂ colIdx ∧
      (∀ p j, 1 ≤ p → fam (colIdx p j) = S.col p j)

end

end RobustGap
