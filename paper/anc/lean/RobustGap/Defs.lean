import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Computability.Halting
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Data.Multiset.Sort

/-!
# Lean core for the robust spectral-gap paper: definitions and statements

Paper: S. Douglas, N. Mghirbi, *Undecidability of the spectral gap survives every small
translation-invariant perturbation of the same range in three dimensions* (the LaTeX source in
`paper/` of this repository). Numbers refer to that text (Theorem 2.1 = `thm:seeds`,
Proposition 11.1 = `prop:uniform`, Section 9 = "One family for every common real shift").
The paper's constants `d_seed` and `C_seed` of Theorem 2.1 are the fields `A` and `C` of
`SeedData` below.

This file holds the definitions and statements (as named `Prop`s) of Proposition 11.1 and of the
inseparability step; `RobustGap.DefsC3a` and `RobustGap.DefsC3b` add those of Section 9.1 and of
the interpreter. `Challenge/` mirrors these three files, `Challenge.lean` adds one
`theorem name : Statement := ...` stub per target, the proof files prove each statement, and
`RobustGap/Solution.lean` collects them under the Challenge names.

Conventions.
* A side-`R` table on `d`-dimensional cells with on-site dimension `q` is a matrix indexed by the
  product basis of `(ℂ^q)^{⊗ R^d}`, i.e. by functions `Fin d → Fin R` to `Fin q`.
* Norms of matrices are the L2 operator norm (`Matrix.Norms.L2Operator`).
* The paper's cube `{1,…,L}^d` is written `{0,…,L-1}^d`.
-/

open scoped Matrix.Norms.L2Operator

namespace RobustGap

noncomputable section

/-! ## 1. Tables and the open-cube volume map (Section 2, equation (2.1)) -/

/-- The cell `{0,…,R-1}^d` of a side-`R` table. -/
abbrev Cell (R d : ℕ) := Fin d → Fin R

/-- Product-basis labels of `(ℂ^q)^{⊗ R^d}`: a letter of `Fin q` on every cell site. -/
abbrev BoxCfg (q R d : ℕ) := Cell R d → Fin q

/-- "A side-`R` table is a Hermitian operator on `(ℂ^q)^{⊗R^d}`." The matrix type; Hermiticity
is stated separately wherever the paper requires it. -/
abbrev Table (q R d : ℕ) := Matrix (BoxCfg q R d) (BoxCfg q R d) ℂ

/-- The open cube `Λ_L = {0,…,L-1}^d`. -/
abbrev Site (d L : ℕ) := Fin d → Fin L

/-- Product-basis labels of `(ℂ^q)^{⊗ Λ_L}`. -/
abbrev Cfg (q d L : ℕ) := Site d L → Fin q

/-- Anchors `x` with `x + {0,…,R-1}^d ⊂ Λ_L` ("every fully contained translate occurs once"). -/
def anchors (R d L : ℕ) : Finset (Site d L) :=
  Finset.univ.filter (fun x => ∀ i, (x i : ℕ) + R ≤ L)

/-- The site `x + u` of `Λ_L` (reduced mod `L`, which never wraps at an anchor). -/
def shift {R d L : ℕ} (x : Site d L) (u : Cell R d) : Site d L :=
  fun i => ⟨((x i : ℕ) + (u i : ℕ)) % L, Nat.mod_lt _ (Nat.zero_lt_of_lt (x i).isLt)⟩

/-- The restriction of a configuration of `Λ_L` to the translate `x + {0,…,R-1}^d`. -/
def restrictAt {q R d L : ℕ} (x : Site d L) (σ : Cfg q d L) : BoxCfg q R d :=
  fun u => σ (shift x u)

/-- `h_x`: the table `h` acting on the translate `x + {0,…,R-1}^d`, tensored with the identity on
the other sites of `Λ_L`. -/
def placed {q R d L : ℕ} (h : Table q R d) (x : Site d L) : Matrix (Cfg q d L) (Cfg q d L) ℂ :=
  Matrix.of fun σ τ =>
    if (∀ y : Site d L, (∀ u : Cell R d, shift x u ≠ y) → σ y = τ y)
    then h (restrictAt x σ) (restrictAt x τ) else 0

/-- Equation (2.1): `H_L(h) = ∑_{x : x+{0,…,R-1}^d ⊂ Λ_L} h_x` on the open cube. -/
def volumeHam (q R d L : ℕ) (h : Table q R d) : Matrix (Cfg q d L) (Cfg q d L) ℂ :=
  ∑ x ∈ anchors R d L, placed h x

/-! ## 2. Spectral conventions and the two promises (Section 2) -/

section Spectral

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Eigenvalues with multiplicity: the real parts of the roots of the characteristic polynomial.
For a Hermitian matrix this is the multiset of its eigenvalues (`EigsAreEigenvalues`). -/
def eigs (A : Matrix ι ι ℂ) : Multiset ℝ := A.charpoly.roots.map RCLike.re

/-- "Order eigenvalues with multiplicity as `E_0(L) ≤ E_1(L) ≤ ⋯`." -/
def sortedEigs (A : Matrix ι ι ℂ) : List ℝ := (eigs A).sort (· ≤ ·)

/-- `E_k`: the `k`-th eigenvalue in increasing order, with multiplicity (`0` past the end). -/
def eigAt (A : Matrix ι ι ℂ) (k : ℕ) : ℝ := (sortedEigs A).getD k 0

/-- `spec A` as a set of reals. -/
def specSet (A : Matrix ι ι ℂ) : Set ℝ := {x | x ∈ eigs A}

end Spectral

section Promises

variable {ι : ℕ → Type} [∀ L, Fintype (ι L)] [∀ L, DecidableEq (ι L)]

/-- The gapped promise: `∃ γ > 0 ∃ L₀ ∀ L ≥ L₀`, `E_0(L)` is simple and `Δ_L = E_1(L) - E_0(L) ≥ γ`. -/
def Gapped (H : ∀ L, Matrix (ι L) (ι L) ℂ) : Prop :=
  ∃ γ : ℝ, 0 < γ ∧ ∃ L₀ : ℕ, ∀ L ≥ L₀,
    (eigs (H L)).count (eigAt (H L) 0) = 1 ∧ γ ≤ eigAt (H L) 1 - eigAt (H L) 0

/-- The gapless promise: `∃ c > 0 ∀ ϑ > 0 ∃ L₀ ∀ L ≥ L₀`,
`sup_{e ∈ [E_0(L), E_0(L)+c]} dist(e, spec H_L) ≤ ϑ`. -/
def Gapless (H : ∀ L, Matrix (ι L) (ι L) ℂ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ ϑ : ℝ, 0 < ϑ → ∃ L₀ : ℕ, ∀ L ≥ L₀,
    ∀ e ∈ Set.Icc (eigAt (H L) 0) (eigAt (H L) 0 + c), Metric.infDist e (specSet (H L)) ≤ ϑ

end Promises

/-- A table is gapped on open cubes when the sequence `H_L(h)` meets the gapped promise. -/
def GappedOnCubes (q R d : ℕ) (h : Table q R d) : Prop := Gapped (fun L => volumeHam q R d L h)

/-- A table is gapless on open cubes when the sequence `H_L(h)` meets the gapless promise. -/
def GaplessOnCubes (q R d : ℕ) (h : Table q R d) : Prop := Gapless (fun L => volumeHam q R d L h)

/-- The three labels of Section 2 ("A table is *neither* if it meets neither promise"). -/
inductive SpecLabel
  | gapped
  | gapless
  | neither
  deriving DecidableEq

open Classical in
/-- The spectral label of a table on open cubes. -/
def specLabel (q R d : ℕ) (h : Table q R d) : SpecLabel :=
  if GappedOnCubes q R d h then .gapped else if GaplessOnCubes q R d h then .gapless else .neither

/-! ## 3. Index sets and decidable separators (Section 2) -/

/-- `G(V)` for a general volume procedure `Vol`. -/
def gappedSetVia {q R d : ℕ} {ι : ℕ → Type} [∀ L, Fintype (ι L)] [∀ L, DecidableEq (ι L)]
    (Vol : ∀ L, Table q R d → Matrix (ι L) (ι L) ℂ) (fam : ℕ → Table q R d) (V : Table q R d) :
    Set ℕ :=
  {n | Gapped (fun L => Vol L (fam n + V))}

/-- `𝓛(V)` for a general volume procedure `Vol`. -/
def gaplessSetVia {q R d : ℕ} {ι : ℕ → Type} [∀ L, Fintype (ι L)] [∀ L, DecidableEq (ι L)]
    (Vol : ∀ L, Table q R d → Matrix (ι L) (ι L) ℂ) (fam : ℕ → Table q R d) (V : Table q R d) :
    Set ℕ :=
  {n | Gapless (fun L => Vol L (fam n + V))}

/-- "For fixed `V`, write `G(V)` ... for the corresponding index sets of `h(n)+V`" (open cubes). -/
def gappedSet {q R d : ℕ} (fam : ℕ → Table q R d) (V : Table q R d) : Set ℕ :=
  {n | GappedOnCubes q R d (fam n + V)}

/-- `𝓛(V)`: the gapless index set of `h(n)+V` on open cubes. -/
def gaplessSet {q R d : ℕ} (fam : ℕ → Table q R d) (V : Table q R d) : Set ℕ :=
  {n | GaplessOnCubes q R d (fam n + V)}

/-- "A decidable separator is a total computable Boolean function equal to one on `G(V)` and
zero on `𝓛(V)`." -/
def IsSeparator (S : ℕ → Bool) (P Q : Set ℕ) : Prop :=
  Computable S ∧ (∀ n ∈ P, S n = true) ∧ (∀ n ∈ Q, S n = false)

/-- Existence of a decidable separator. -/
def HasDecidableSeparator (P Q : Set ℕ) : Prop := ∃ S : ℕ → Bool, IsSeparator S P Q

/-! ## 4. Computable families (Section 2) -/

/-- "A family `h(n)` is computable when its entries can be approximated uniformly from `n` and a
requested precision": dyadic approximations `a n k / 2^k` of the real and imaginary parts of
every entry, within `2^{-k}`, computable in `(n, k)`. Entries are read through a fixed
enumeration `e` of the basis. -/
def ComputableFamily {ι : Type} {D : ℕ} (e : ι ≃ Fin D) (h : ℕ → Matrix ι ι ℂ) : Prop :=
  ∃ a : ℕ → ℕ → (Fin D → Fin D → ℤ × ℤ), Computable₂ a ∧
    ∀ (n k : ℕ) (i j : Fin D),
      |(h n (e.symm i) (e.symm j)).re - ((a n k i j).1 : ℝ) / 2 ^ k| ≤ 1 / 2 ^ k ∧
      |(h n (e.symm i) (e.symm j)).im - ((a n k i j).2 : ℝ) / 2 ^ k| ≤ 1 / 2 ^ k

/-! ## 5. Rational tables and canonical coordinates (Section 9.1) -/

/-- A rational-coordinate table: every entry has rational real and imaginary parts. -/
def IsRationalTable {ι : Type} (h : Matrix ι ι ℂ) : Prop :=
  ∀ x y, ∃ a b : ℚ, h x y = (a : ℂ) + (b : ℂ) * Complex.I

/-- One canonical coordinate pair `(a, b)` at scale `N` (offset `N`): `(a-N)/N + i (b-N)/N`. -/
def coordVal (N : ℕ) (ab : ℕ × ℕ) : ℂ :=
  ⟨((ab.1 : ℝ) - N) / N, ((ab.2 : ℝ) - N) / N⟩

/-- The Hermitian matrix with canonical coordinates `rows` at scale `N`: entry `(i,j)`, `i < j`,
is read from `rows`, the diagonal keeps the real part, and `(j,i)` is the conjugate. -/
def ratEntry {Dm : ℕ} (N : ℕ) (rows : List (List (ℕ × ℕ))) (i j : Fin Dm) : ℂ :=
  if i < j then coordVal N ((rows.getD i []).getD j (N, N))
  else if i = j then ((((((rows.getD i []).getD i (N, N)).1 : ℝ) - N) / N : ℝ) : ℂ)
  else star (coordVal N ((rows.getD j []).getD i (N, N)))

/-- The rational Hermitian table with canonical coordinates `rows` at scale `N`, in the basis
enumerated by `e`. -/
def ratTable {ι : Type} {Dm : ℕ} (e : ι ≃ Fin Dm) (N : ℕ) (rows : List (List (ℕ × ℕ))) :
    Matrix ι ι ℂ :=
  Matrix.of fun x y => ratEntry N rows (e x) (e y)

/-! ## 6. The interface of Theorem 2.1 (`thm:seeds`) and of Section 9 -/

/-- The tolerance `δ_p = 1/(C_seed (1+p)^d_seed)` of equation (2.2), with `A = d_seed` and
`C = C_seed`. -/
def tol (A C p : ℕ) : ℝ := 1 / ((C : ℝ) * (1 + (p : ℝ)) ^ A)

/-- The data fixed by Theorem 2.1 and Section 9: `λ`, `A` (the paper's `d_seed`), `C` (the paper's
`C_seed`), the dyadic radius `r`, the seed
tables `T_p`, the list `(D_j)`, the seed encoding `p(e,U,v,w,z)` and the halting set of the fixed
interpreter. -/
structure SeedData (q R d : ℕ) where
  lam : ℚ
  A : ℕ
  C : ℕ
  r : ℚ
  T : ℕ → Table q R d
  D : ℕ → Table q R d
  seed : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
  halts : ℕ → Prop

/-- The column table `h(p,j) = λT_p - D_j` of equation (2.2). -/
def SeedData.col {q R d : ℕ} (S : SeedData q R d) (p j : ℕ) : Table q R d :=
  (S.lam : ℂ) • S.T p - S.D j

/-- **Theorem 2.1** (`thm:seeds`), the part used by the inseparability step, relative to a volume
procedure `Vol` (for the paper, `Vol = volumeHam q R 3`, see `InseparabilityThmA`):
* `λ > 0` rational, `A = d_seed` and `C = C_seed` positive integers, `‖λT_p‖ ≤ 1/2`, `T_p`
  Hermitian;
* `r < 1/8` is a positive dyadic rational;
* `(D_j)` enumerates all rational-coordinate Hermitian tables of norm `< 2r`;
* for Hermitian `V` with `‖V‖ < r` and `p ≥ 1`: if `‖V - D_j‖ < δ_p`, then `h(p,j) + V` is gapped
  when the fixed interpreter halts at seed `p`, and gapless otherwise.
The band-structure sentences of Theorem 2.1 (rank-`N` band, window, simple accepting level) are
how the paper establishes the two promises; the inseparability step uses only the promises. -/
def SeedsTheorem {q R d : ℕ} {ι : ℕ → Type} [∀ L, Fintype (ι L)] [∀ L, DecidableEq (ι L)]
    (Vol : ∀ L, Table q R d → Matrix (ι L) (ι L) ℂ) (S : SeedData q R d) : Prop :=
  0 < S.lam ∧ 0 < S.A ∧ 0 < S.C ∧
  (0 < S.r ∧ S.r < 1 / 8 ∧ ∃ a b : ℕ, S.r = (a : ℚ) / 2 ^ b) ∧
  (∀ p, 1 ≤ p → (S.T p).IsHermitian ∧ ‖(S.lam : ℂ) • S.T p‖ ≤ 1 / 2) ∧
  (∀ j, (S.D j).IsHermitian ∧ IsRationalTable (S.D j) ∧ ‖S.D j‖ < 2 * (S.r : ℝ)) ∧
  (∀ X : Table q R d, X.IsHermitian → IsRationalTable X → ‖X‖ < 2 * (S.r : ℝ) → ∃ j, S.D j = X) ∧
  (∀ (p j : ℕ) (V : Table q R d), 1 ≤ p → V.IsHermitian → ‖V‖ < (S.r : ℝ) →
    ‖V - S.D j‖ < tol S.A S.C p →
      (S.halts p → Gapped (fun L => Vol L (S.col p j + V))) ∧
      (¬ S.halts p → Gapless (fun L => Vol L (S.col p j + V))))

/-- "Their prime-exponent seed": `p(e,U,v,w,z) = c · P₀^e P₁^U P₂^v P₃^w P₄^z` for fixed distinct
primes `P_i` and a fixed positive factor `c` (the fixed registers of the interpreter). -/
def IsPrimeExponentSeed (seed : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∃ (c : ℕ) (P : Fin 5 → ℕ), 0 < c ∧ (∀ i, (P i).Prime) ∧ Function.Injective P ∧
    ∀ e U v w z, seed e U v w z = c * P 0 ^ e * P 1 ^ U * P 2 ^ v * P 3 ^ w * P 4 ^ z

/-- The fixed interpreter (Section 9.2, first paragraph; Lemma 3.1): it is universal ("general
programs and input data can be stored in these finitely many registers"), and at the seed
`p(e,U,v,w,z)` it "recovers `k = U²+v` and `i = wU+z`, and runs code `e` on `(e,k,i)`". -/
def InterpreterRuns (halts : ℕ → Prop) (seed : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∃ run : ℕ → ℕ →. ℕ,
    (∀ f : ℕ →. ℕ, Nat.Partrec f → ∃ e : ℕ, ∀ x, (run e x).Dom ↔ (f x).Dom) ∧
    ∀ e U v w z, 1 ≤ U →
      (halts (seed e U v w z) ↔ (run e (Nat.pair e (Nat.pair (U ^ 2 + v) (w * U + z)))).Dom)

/-- The interpreter and its seed encoding (machine-level facts of Sections 3 and 9). -/
def InterpreterSpec {q R d : ℕ} (S : SeedData q R d) : Prop :=
  IsPrimeExponentSeed S.seed ∧ InterpreterRuns S.halts S.seed

/-- Section 9.1: "Strict membership is decidable by positive definiteness of `2rI ± D_j`, using
exact rational leading principal minors (Sylvester's criterion). Indexing the list by canonical
rational coordinates makes a listed table's index computable from its coordinates; repetitions are
harmless." A computable map from
canonical coordinates to `some j` with `D_j` equal to that table, defined at least on every table
of norm `< 2r`. -/
def EffectiveIndex {q R d Dm : ℕ} (e : BoxCfg q R d ≃ Fin Dm) (S : SeedData q R d) : Prop :=
  ∃ idx : ℕ → List (List (ℕ × ℕ)) → Option ℕ, Computable₂ idx ∧
    ∀ (N : ℕ) (rows : List (List (ℕ × ℕ))), 0 < N →
      (∀ j, idx N rows = some j → S.D j = ratTable e N rows) ∧
      (‖ratTable e N rows‖ < 2 * (S.r : ℝ) → ∃ j, idx N rows = some j)

/-! ## 7. Statements -/

/-- Fidelity: the norm on tables is the operator norm of the action on `ℓ²`. -/
def TableNormIsOperatorNorm : Prop :=
  ∀ (q R d : ℕ) (A : Table q R d), ‖A‖ = ‖Matrix.toEuclideanCLM (n := BoxCfg q R d) (𝕜 := ℂ) A‖

/-- Fidelity: for a Hermitian matrix, `eigs` is the multiset of Mathlib's eigenvalues. -/
def EigsAreEigenvalues : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ) (hA : A.IsHermitian),
    eigs A = Multiset.map hA.eigenvalues Finset.univ.val

/-- Section 2: "We use the following two disjoint promises." -/
def PromisesDisjoint : Prop :=
  ∀ (ι : ℕ → Type) [∀ L, Fintype (ι L)] [∀ L, DecidableEq (ι L)]
    (H : ∀ L, Matrix (ι L) (ι L) ℂ), Gapped H → ¬ Gapless H

/-- **Proposition 11.1** (`prop:uniform`), main statement. "Let `𝒯` be a finite-dimensional table
space, or a fixed symmetry-invariant subspace, and let `h(n)` be a computable family in a bounded
subset of `𝒯`. Give interactions a label from a fixed finite set. If one `r > 0` satisfies
`label(h(n)+V) = label(h(n))` for every `n` and every `‖V‖ < r`, then all label sets are
decidable." Tables are `ι × ι` Hermitian matrices; the paper's `𝒯` is the real subspace `W`
below, which may be any real subspace. -/
def PropUniform : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (D : ℕ) (e : ι ≃ Fin D)
    (W : Submodule ℝ (Matrix ι ι ℂ)) (h : ℕ → Matrix ι ι ℂ)
    (Λ : Type) [Finite Λ] (label : Matrix ι ι ℂ → Λ),
    (∀ n, h n ∈ W ∧ (h n).IsHermitian) → ComputableFamily e h → (∃ B : ℝ, ∀ n, ‖h n‖ ≤ B) →
    (∃ r : ℝ, 0 < r ∧ ∀ (n : ℕ) (V : Matrix ι ι ℂ), V ∈ W → V.IsHermitian → ‖V‖ < r →
      label (h n + V) = label (h n)) →
    ∀ c : Λ, ComputablePred (fun n => label (h n) = c)

/-- **Proposition 11.1(a).** "An undecidable-gap family has members arbitrarily close to
interactions with a different label." (Labels: gapped, gapless, neither, on open cubes.) -/
def PropUniform_a : Prop :=
  ∀ (q R d Dm : ℕ) (e : BoxCfg q R d ≃ Fin Dm) (h : ℕ → Table q R d),
    (∀ n, (h n).IsHermitian) → ComputableFamily e h → (∃ B : ℝ, ∀ n, ‖h n‖ ≤ B) →
    ¬ HasDecidableSeparator (gappedSet h 0) (gaplessSet h 0) →
    ∀ r : ℝ, 0 < r → ∃ (n : ℕ) (V : Table q R d), V.IsHermitian ∧ ‖V‖ < r ∧
      specLabel q R d (h n + V) ≠ specLabel q R d (h n)

/-- **Proposition 11.1(b).** "In a family with the conclusion of Theorem A, the map `V ↦ G(V)` is
constant on no nonempty open subset of the perturbation ball." (Open: relatively open in the
Hermitian tables.) -/
def PropUniform_b : Prop :=
  ∀ (q R d Dm : ℕ) (e : BoxCfg q R d ≃ Fin Dm) (h : ℕ → Table q R d) (r : ℝ),
    (∀ n, (h n).IsHermitian) → ComputableFamily e h → (∃ B : ℝ, ∀ n, ‖h n‖ ≤ B) →
    (∀ V : Table q R d, V.IsHermitian → ‖V‖ < r →
      ¬ HasDecidableSeparator (gappedSet h V) (gaplessSet h V)) →
    ∀ O : Set (Table q R d), O.Nonempty → (∀ V ∈ O, V.IsHermitian ∧ ‖V‖ < r) →
      (∀ V₀ ∈ O, ∃ ρ : ℝ, 0 < ρ ∧ ∀ V : Table q R d, V.IsHermitian → ‖V - V₀‖ < ρ → V ∈ O) →
      ¬ ∃ G₀ : Set ℕ, ∀ V ∈ O, gappedSet h V = G₀

/-- **Inseparability step of Theorem A** (Section 9.2), for any volume procedure, CONDITIONAL on
Theorem 2.1 (`SeedsTheorem`), on the interpreter facts (`InterpreterSpec`) and on effective
strict membership (`EffectiveIndex`). The full family `fam` carries the column `(p,j)` at the
index `colIdx p j` ("an effective pairing of `p, j`"). For every Hermitian `V` with `‖V‖ < r`,
with any real coefficients, `G(V)` and `𝓛(V)` have no decidable separator. -/
def InseparabilityVia : Prop :=
  ∀ (q R d Dm : ℕ) (ι : ℕ → Type) [∀ L, Fintype (ι L)] [∀ L, DecidableEq (ι L)]
    (Vol : ∀ L, Table q R d → Matrix (ι L) (ι L) ℂ) (S : SeedData q R d)
    (e : BoxCfg q R d ≃ Fin Dm),
    SeedsTheorem Vol S → InterpreterSpec S → EffectiveIndex e S →
    ∀ (fam : ℕ → Table q R d) (colIdx : ℕ → ℕ → ℕ), Computable₂ colIdx →
      (∀ p j, 1 ≤ p → fam (colIdx p j) = S.col p j) →
      ∀ V : Table q R d, V.IsHermitian → ‖V‖ < (S.r : ℝ) →
        ¬ HasDecidableSeparator (gappedSetVia Vol fam V) (gaplessSetVia Vol fam V)

/-- **Inseparability step of Theorem A** on open three-dimensional cubes (the paper's volume map,
equation (2.1)), CONDITIONAL on Theorem 2.1, the interpreter facts and effective strict
membership. -/
def InseparabilityThmA : Prop :=
  ∀ (q R Dm : ℕ) (S : SeedData q R 3) (e : BoxCfg q R 3 ≃ Fin Dm),
    SeedsTheorem (fun L h => volumeHam q R 3 L h) S → InterpreterSpec S → EffectiveIndex e S →
    ∀ (fam : ℕ → Table q R 3) (colIdx : ℕ → ℕ → ℕ), Computable₂ colIdx →
      (∀ p j, 1 ≤ p → fam (colIdx p j) = S.col p j) →
      ∀ V : Table q R 3, V.IsHermitian → ‖V‖ < (S.r : ℝ) →
        ¬ HasDecidableSeparator (gappedSet fam V) (gaplessSet fam V)

/-- Non-vacuity of the conditional theorem: the hypotheses of `InseparabilityVia` are jointly
satisfiable (with an explicit volume procedure; see `RobustGap.Witness` for why the paper's volume
map cannot be used for a cheap witness). -/
def SeedsInterfaceSatisfiable : Prop :=
  ∃ (q R Dm : ℕ) (Vol : ∀ L : ℕ, Table q R 3 → Matrix (Fin (L + 2)) (Fin (L + 2)) ℂ)
    (S : SeedData q R 3) (e : BoxCfg q R 3 ≃ Fin Dm) (fam : ℕ → Table q R 3)
    (colIdx : ℕ → ℕ → ℕ),
    SeedsTheorem Vol S ∧ InterpreterSpec S ∧ EffectiveIndex e S ∧ Computable₂ colIdx ∧
      (∀ p j, 1 ≤ p → fam (colIdx p j) = S.col p j)

end

end RobustGap
