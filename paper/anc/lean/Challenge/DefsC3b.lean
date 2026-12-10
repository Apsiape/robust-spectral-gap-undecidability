import Mathlib.Computability.PartrecBasis
import Mathlib.Computability.StateTransition
import Mathlib.Data.Nat.Prime.Nth
import Challenge.DefsC3a

/-!
# Lean core for the robust spectral-gap paper, the interpreter (C3b): definitions and statements

`RobustGap.Defs` and `RobustGap.DefsC3a` state the machine-level facts of Sections 3 and 9 as the
named hypothesis `InterpreterSpec` (`IsPrimeExponentSeed S.seed ∧ InterpreterRuns S.halts S.seed`).
This file defines the paper's own machine, unbounded (the finite-square geometry of Lemma 3.1 is out
of scope), and states what is proved about it.

machine.tex, proof of Lemma 3.1 (`lem:forest`), first three paragraphs:

> Fix a universal finite-register interpreter with operations increment, conditional decrement and
> zero test. [...] Thus a fixed number of registers suffices.
>
> Encode these registers by distinct prime exponents in a positive counter `a`. Use another
> physical counter `b` as scratch. Choose a clock prime `c` larger than every register prime;
> distinctness suffices for the simulation, and the size is used for termination below. At
> every macro entry require `a>0` and `b=0`. A register increment multiplies `a` by `cℓ`, where `ℓ`
> is its prime. A successful decrement divides by `ℓ` and multiplies by `c`; a zero branch
> multiplies by `c`. Decoding ignores the clock prime.
>
> Here is a finite compilation into unit moves. To multiply by a fixed integer `m`, repeatedly
> decrement `a` once and increment `b` `m` times until `a=0`, then transfer `b` back into `a`.
> To test divisibility
> by `ℓ`, empty `a`, count the remainder modulo `ℓ` in the finite state, and accumulate the quotient
> in `b`. If the remainder is zero, transfer `b` to `a` in batches of `c`. Otherwise transfer in
> batches of `cℓ` and append `c` times the recorded remainder. This restores `c` times the old value
> and takes the zero branch. Every batch is split into unit moves using distinct intermediate
> states.

family.tex, Section 9.2:

> Reserve finitely many interpreted registers for a code `e` and four integers `U,v,w,z`. Their
> prime-exponent seed is denoted `p(e,U,v,w,z)`. The fixed interpreter recovers `k=U²+v` and
> `i=wU+z`, and runs code `e` on `(e,k,i)`.

Contents:
* `RegInstr`, `RegProg`, `regStep`, `RegHalts`: finite-register programs (increment; conditional
  decrement with a zero branch) and their halting semantics; a program halts when control leaves
  it. `seqP`, `loopP` and the small programs `incP`, `clearP`, `moveP`, `copyP` build programs.
* `CMInstr`, `cmStep`, `CMAccepts`: two-counter machines (unit moves of `a` and `b`, zero tests,
  finite control, accepting and rejecting stops).
* `GRole`, `godelProg`, `godelCode`: the paper's compilation of a register program into a
  two-counter machine (registers as prime exponents of `a`, scratch `b`, clock prime `c`, the
  printed macros compiled into unit moves by transfer loops).
* `kiPrelude`: the register program that computes `k = U²+v` and `i = wU+z` from the seed
  registers; `paperCore`: a fixed universal register program on `(e,k,i)`; `paperInterp`: the
  paper's interpreter (prelude, then core); `paperSeed`, `paperHalts`: the seed and the halting
  predicate of the compiled two-counter machine started at `(p, 0)`.
* Statements: `PaperSeedPrime`, `TwoCounterSimulates`, `TwoCounterFiniteControl`,
  `PreludeComputesKI`, `RegisterUniversal`, `PaperInterpreterRuns`, `InseparabilityThmA''`,
  `SeedsInterfaceSatisfiable''`.
-/

open scoped Matrix.Norms.L2Operator

namespace RobustGap

noncomputable section

/-! ## 1. Finite-register programs -/

/-- An instruction of a finite-register program: "increment" and "conditional decrement and zero
test". `inc r l` increments register `r` and goes to label `l`; `decjz r l lz` decrements register
`r` and goes to `l` if it is positive, and otherwise takes its zero branch `lz`. -/
inductive RegInstr where
  | inc (r l : ℕ)
  | decjz (r l lz : ℕ)

/-- A finite-register program: a finite list of instructions, labelled by position. Control
leaving the list (a label `≥` its length) is the halting state. -/
abbrev RegProg := List RegInstr

/-- One step of a register program on a configuration (label, registers); `none` when halted. -/
def regStep (P : RegProg) : ℕ × (ℕ → ℕ) → Option (ℕ × (ℕ → ℕ))
  | (pc, s) =>
    match P[pc]? with
    | none => none
    | some (.inc r l) => some (l, Function.update s r (s r + 1))
    | some (.decjz r l lz) =>
      if s r = 0 then some (lz, s) else some (l, Function.update s r (s r - 1))

/-- The program halts from registers `s`: started at label `0`, it reaches a halted configuration
after finitely many steps. -/
def RegHalts (P : RegProg) (s : ℕ → ℕ) : Prop :=
  ∃ c, StateTransition.Reaches (regStep P) (0, s) c ∧ regStep P c = none

/-- The register an instruction acts on. -/
def RegInstr.reg : RegInstr → ℕ
  | .inc r _ => r
  | .decjz r _ _ => r

/-- Relabel the jump targets of an instruction. -/
def RegInstr.mapLabel (f : ℕ → ℕ) : RegInstr → RegInstr
  | .inc r l => .inc r (f l)
  | .decjz r l lz => .decjz r (f l) (f lz)

/-- One more than the largest register index used: the program uses registers `< regBound P`. -/
def regBound (P : RegProg) : ℕ := P.foldr (fun i m => max (i.reg + 1) m) 0

/-- Label map for a block of length `n` placed at offset `o`: inner labels are shifted by `o`,
every exit label (`≥ n`) goes to `x`. -/
def relab (o x n l : ℕ) : ℕ := if l < n then o + l else x

/-- Place a program at offset `o`, with every exit sent to label `x`. -/
def place (o x : ℕ) (P : RegProg) : RegProg := P.map (RegInstr.mapLabel (relab o x P.length))

/-- Sequential composition: run `P`, then `Q`. -/
def seqP (P Q : RegProg) : RegProg :=
  place 0 P.length P ++ place P.length (P.length + Q.length) Q

/-- The loop "while register `r` is positive, decrement it and run `B`" (`B` non-empty). -/
def loopP (r : ℕ) (B : RegProg) : RegProg :=
  RegInstr.decjz r 1 (B.length + 1) :: place 1 0 B

/-- Increment register `r`. -/
def incP (r : ℕ) : RegProg := [RegInstr.inc r 1]

/-- Empty register `r`. -/
def clearP (r : ℕ) : RegProg := [RegInstr.decjz r 0 1]

/-- Transfer loop: add register `r` to register `t` and empty `r`. -/
def moveP (r t : ℕ) : RegProg := loopP r (incP t)

/-- Add register `r` to register `t`, keeping `r`, through the temporary register `u`. -/
def copyP (r t u : ℕ) : RegProg := seqP (loopP r (seqP (incP t) (incP u))) (moveP u r)

/-! ## 2. Two-counter machines -/

/-- An instruction of a two-counter machine with control states `Q`: unit moves of the counters
`a` and `b`, a unit decrement with a zero branch (the test of the face `a = 0` or `b = 0`), and
the accepting and rejecting stops. -/
inductive CMInstr (Q : Type) where
  | incA (q : Q)
  | incB (q : Q)
  | decA (q qz : Q)
  | decB (q qz : Q)
  | accept
  | reject

/-- The control states an instruction can pass control to. -/
def CMInstr.targets {Q : Type} : CMInstr Q → List Q
  | .incA q => [q]
  | .incB q => [q]
  | .decA q qz => [q, qz]
  | .decB q qz => [q, qz]
  | .accept => []
  | .reject => []

/-- One step of the two-counter machine `M` on a configuration `(q, a, b)`; `none` at a stop. -/
def cmStep {Q : Type} (M : Q → CMInstr Q) : Q × ℕ × ℕ → Option (Q × ℕ × ℕ)
  | (q, a, b) =>
    match M q with
    | .incA q' => some (q', a + 1, b)
    | .incB q' => some (q', a, b + 1)
    | .decA q' qz => if a = 0 then some (qz, a, b) else some (q', a - 1, b)
    | .decB q' qz => if b = 0 then some (qz, a, b) else some (q', a, b - 1)
    | .accept => none
    | .reject => none

/-- From control state `q₀` and counters `(a, b)` the machine reaches the accepting stop. -/
def CMAccepts {Q : Type} (M : Q → CMInstr Q) (q₀ : Q) (a b : ℕ) : Prop :=
  ∃ q a' b', StateTransition.Reaches (cmStep M) (q₀, a, b) (q, a', b') ∧ M q = CMInstr.accept

/-! ## 3. The Gödel two-counter compilation (proof of Lemma 3.1, paragraphs 2 and 3) -/

/-- The control states (roles) of the compiled machine. `pc` is the label of the register
instruction being simulated; `j` counts the unit moves of a batch; `ρ` is the remainder held in
the finite state. -/
inductive GRole where
  /-- macro entry: test `a > 0` (decrement; the zero branch rejects) -/
  | entry (pc : ℕ)
  /-- undo the test decrement -/
  | restore (pc : ℕ)
  /-- test `b = 0` (a positive `b` rejects), then start the macro -/
  | chkB (pc : ℕ)
  /-- multiplication: decrement `a`; at `a = 0` start the transfer back -/
  | mulDec (pc : ℕ)
  /-- multiplication: the `j`-th unit increment of `b` in the current batch -/
  | mulInc (pc j : ℕ)
  /-- transfer `b` back into `a`: decrement `b`; at `b = 0` go to the next macro -/
  | backDec (pc : ℕ)
  /-- transfer `b` back into `a`: increment `a` -/
  | backInc (pc : ℕ)
  /-- divisibility test: decrement `a`, remainder `ρ` in the finite state -/
  | divDec (pc ρ : ℕ)
  /-- divisibility test: accumulate the quotient in `b` -/
  | divInc (pc : ℕ)
  /-- remainder zero: transfer `b` to `a` in batches of `c`: decrement `b` -/
  | okDec (pc : ℕ)
  /-- remainder zero: the `j`-th unit increment of `a` in the batch -/
  | okInc (pc j : ℕ)
  /-- remainder `ρ ≠ 0`: transfer `b` to `a` in batches of `cℓ`: decrement `b` -/
  | zDec (pc ρ : ℕ)
  /-- remainder `ρ ≠ 0`: the `j`-th unit increment of `a` in the batch -/
  | zInc (pc ρ j : ℕ)
  /-- remainder `ρ ≠ 0`: append `c` times the remainder, `j`-th unit increment -/
  | zApp (pc ρ j : ℕ)
  /-- the accepting stop (the register program has halted) -/
  | accept
  /-- the rejecting stop (a macro entry with `a = 0` or `b ≠ 0`) -/
  | reject

/-- The role simulating register label `l`: its macro entry, or the accepting stop once control
has left the program. -/
def gotoRole (P : RegProg) (l : ℕ) : GRole := if l < P.length then GRole.entry l else GRole.accept

/-- **The compiled two-counter machine** of the register program `P`, with register primes `ℓ` and
clock prime `c`. Register increments multiply `a` by `cℓ` ("decrement `a` and increment `b` that
many times until `a = 0`, then transfer `b` back into `a`"). A conditional decrement tests
divisibility by `ℓ` ("empty `a`, count the remainder modulo `ℓ` in the finite state, and accumulate
the quotient in `b`"); remainder zero transfers `b` to `a` in batches of `c` (successful decrement);
otherwise it transfers in batches of `cℓ` and appends `c` times the remainder (zero branch). -/
def godelProg (P : RegProg) (ℓ : ℕ → ℕ) (c : ℕ) : GRole → CMInstr GRole
  | .entry pc => .decA (.restore pc) .reject
  | .restore pc => .incA (.chkB pc)
  | .chkB pc =>
    match P[pc]? with
    | some (.inc _ _) => .decB .reject (.mulDec pc)
    | some (.decjz _ _ _) => .decB .reject (.divDec pc 0)
    | none => .reject
  | .mulDec pc => .decA (.mulInc pc 0) (.backDec pc)
  | .mulInc pc j =>
    match P[pc]? with
    | some (.inc r _) => .incB (if j + 1 < c * ℓ r then .mulInc pc (j + 1) else .mulDec pc)
    | _ => .reject
  | .backDec pc =>
    match P[pc]? with
    | some (.inc _ l) => .decB (.backInc pc) (gotoRole P l)
    | _ => .reject
  | .backInc pc => .incA (.backDec pc)
  | .divDec pc ρ =>
    match P[pc]? with
    | some (.decjz r _ _) =>
      .decA (if ρ + 1 < ℓ r then .divDec pc (ρ + 1) else .divInc pc)
        (if ρ = 0 then .okDec pc else .zDec pc ρ)
    | _ => .reject
  | .divInc pc => .incB (.divDec pc 0)
  | .okDec pc =>
    match P[pc]? with
    | some (.decjz _ l _) => .decB (.okInc pc 0) (gotoRole P l)
    | _ => .reject
  | .okInc pc j => .incA (if j + 1 < c then .okInc pc (j + 1) else .okDec pc)
  | .zDec pc ρ => .decB (.zInc pc ρ 0) (.zApp pc ρ 0)
  | .zInc pc ρ j =>
    match P[pc]? with
    | some (.decjz r _ _) => .incA (if j + 1 < c * ℓ r then .zInc pc ρ (j + 1) else .zDec pc ρ)
    | _ => .reject
  | .zApp pc ρ j =>
    match P[pc]? with
    | some (.decjz _ _ lz) => .incA (if j + 1 < c * ρ then .zApp pc ρ (j + 1) else gotoRole P lz)
    | _ => .reject
  | .accept => .accept
  | .reject => .reject

/-- The Gödel code of the registers `< K`: `∏ ℓ_i ^ s_i` ("encode these registers by distinct prime
exponents in a positive counter `a`"). The clock prime is not part of it ("decoding ignores the
clock prime"). -/
def godelCode (ℓ : ℕ → ℕ) (K : ℕ) (s : ℕ → ℕ) : ℕ := ∏ i ∈ Finset.range K, ℓ i ^ s i

/-- The register primes: register `i` is stored in the exponent of the `i`-th prime
(`2, 3, 5, 7, 11, …`). -/
def regPrime (i : ℕ) : ℕ := Nat.nth Nat.Prime i

/-! ## 4. The paper's interpreter, seed and halting predicate (Section 9.2) -/

/-- The seed registers: `e, U, v, w, z` in registers `0, …, 4`, all others zero. -/
def seedRegs (e U v w z : ℕ) : ℕ → ℕ := fun j =>
  if j = 0 then e else if j = 1 then U else if j = 2 then v else if j = 3 then w
  else if j = 4 then z else 0

/-- The registers `e, k, i` in registers `0, 1, 2`, all others zero. -/
def regs3 (e k i : ℕ) : ℕ → ℕ := fun j => if j = 0 then e else if j = 1 then k else if j = 2 then i else 0

/-- The registers holding a vector of arguments in registers `0, …, n-1`, all others zero. -/
def vecRegs {n : ℕ} (v : List.Vector ℕ n) : ℕ → ℕ := fun j => if h : j < n then v.get ⟨j, h⟩ else 0

/-- **The prelude: "the fixed interpreter recovers `k = U²+v` and `i = wU+z`".** From the seed
registers it computes `k` into register 1 and `i` into register 2 (by transfer loops: `U·U` and
`w·U` as repeated additions), keeps `e` in register 0, and empties every other register. -/
def kiPrelude : RegProg :=
  seqP (copyP 1 5 6) <| seqP (loopP 5 (copyP 1 2 6)) <| seqP (loopP 3 (copyP 1 4 6)) <|
    seqP (clearP 1) <| seqP (moveP 2 1) (moveP 4 2)

/-- Code `e` run on input `x` (Mathlib's universal evaluator of partial recursive codes). -/
def univRun (e x : ℕ) : Part ℕ := Nat.Partrec.Code.eval (Denumerable.ofNat Nat.Partrec.Code e) x

/-- A register program that "runs code `e` on `(e,k,i)`": started with `e, k, i` in registers
`0, 1, 2` (all others zero), it halts iff code `e` halts on the triple `(e, k, i)`. -/
def IsUniversalCore (P : RegProg) : Prop :=
  ∀ e k i : ℕ, RegHalts P (regs3 e k i) ↔ (univRun e (Nat.pair e (Nat.pair k i))).Dom

/-- "Fix a universal finite-register interpreter": a fixed register program with the property
`IsUniversalCore` (one exists, `RegisterUniversal`). -/
def paperCore : RegProg := Classical.epsilon IsUniversalCore

/-- **The paper's interpreter**: the prelude, then the universal core. -/
def paperInterp : RegProg := seqP kiPrelude paperCore

/-- The clock prime: the first prime after every register prime of the interpreter. -/
def paperClock : ℕ := regPrime (regBound paperInterp)

/-- **The paper's two-counter machine**: the Gödel compilation of the interpreter. -/
def paperMachine : GRole → CMInstr GRole := godelProg paperInterp regPrime paperClock

/-- **The paper's seed** `p(e,U,v,w,z) = 2^e 3^U 5^v 7^w 11^z`: the Gödel code of the seed registers
(clock exponent zero). -/
def paperSeed (e U v w z : ℕ) : ℕ := 2 ^ e * 3 ^ U * 5 ^ v * 7 ^ w * 11 ^ z

/-- **The paper's halting predicate**: the two-counter machine started at `(p, 0)` in the start
role reaches the accepting stop. -/
def paperHalts (p : ℕ) : Prop := CMAccepts paperMachine (gotoRole paperInterp 0) p 0

/-! ## 5. Statements -/

/-- **The seed is a prime-exponent seed** (`IsPrimeExponentSeed` of `RobustGap.Defs`). -/
def PaperSeedPrime : Prop := IsPrimeExponentSeed paperSeed

/-- **The two-counter simulation** (proof of Lemma 3.1, paragraphs 2 and 3). For every register
program, distinct register primes and a clock prime larger than every register prime, the
compiled two-counter machine started in the start role at `(godel(s), 0)` reaches the accepting
stop iff the register program halts from `s`. -/
def TwoCounterSimulates : Prop :=
  ∀ (P : RegProg) (ℓ : ℕ → ℕ) (c : ℕ),
    (∀ i < regBound P, (ℓ i).Prime) → (∀ i < regBound P, ∀ j < regBound P, ℓ i = ℓ j → i = j) →
    c.Prime → (∀ i < regBound P, ℓ i < c) →
    ∀ s : ℕ → ℕ, RegHalts P s ↔
      CMAccepts (godelProg P ℓ c) (gotoRole P 0) (godelCode ℓ (regBound P) s) 0

/-- **Finite control** ("the rules use unit counter moves, finite control"): for every register
program and every choice of primes, the compiled machine uses finitely many control states: a
finite set of roles contains the start role and every role it can pass control to. -/
def TwoCounterFiniteControl : Prop :=
  ∀ (P : RegProg) (ℓ : ℕ → ℕ) (c : ℕ), ∃ F : Set GRole, F.Finite ∧ gotoRole P 0 ∈ F ∧
    ∀ q ∈ F, ∀ q' ∈ (godelProg P ℓ c q).targets, q' ∈ F

/-- **The interpreter computes `k` and `i` itself.** From the seed registers `(e, U, v, w, z)` the
prelude halts, at its exit, with `e, U²+v, wU+z` in registers `0, 1, 2` and every other register
empty (for all `e, U, v, w, z`). -/
def PreludeComputesKI : Prop :=
  ∀ e U v w z : ℕ, StateTransition.eval (regStep kiPrelude) (0, seedRegs e U v w z) =
    Part.some (kiPrelude.length, regs3 e (U ^ 2 + v) (w * U + z))

/-- **Register programs are universal** ("general programs and input data can be stored in these
finitely many registers"): every partial recursive function of `n` arguments has a register
program that, started with the arguments in registers `0, …, n-1`, halts exactly on its domain. -/
def RegisterUniversal : Prop :=
  ∀ (n : ℕ) (f : List.Vector ℕ n →. ℕ), Nat.Partrec' f →
    ∃ P : RegProg, ∀ v : List.Vector ℕ n, RegHalts P (vecRegs v) ↔ (f v).Dom

/-- **The paper's machine meets `InterpreterRuns`** (of `RobustGap.Defs`): it is universal, and at the seed
`p(e,U,v,w,z)` it halts iff code `e` halts on `(e, U²+v, wU+z)`. -/
def PaperInterpreterRuns : Prop := InterpreterRuns paperHalts paperSeed

/-- **Inseparability step of Theorem A** on open three-dimensional cubes (equation (2.1)), with the
paper's own list, seed and machine pinned: CONDITIONAL only on Theorem 2.1 (`SeedsTheorem`). -/
def InseparabilityThmA'' : Prop :=
  ∀ (q R Dm : ℕ) (S : SeedData q R 3) (e : BoxCfg q R 3 ≃ Fin Dm),
    S.D = paperList e S.r → S.seed = paperSeed → S.halts = paperHalts →
    SeedsTheorem (fun L h => volumeHam q R 3 L h) S →
    ∀ (fam : ℕ → Table q R 3) (colIdx : ℕ → ℕ → ℕ), Computable₂ colIdx →
      (∀ p j, 1 ≤ p → fam (colIdx p j) = S.col p j) →
      ∀ V : Table q R 3, V.IsHermitian → ‖V‖ < (S.r : ℝ) →
        ¬ HasDecidableSeparator (gappedSet fam V) (gaplessSet fam V)

/-- Non-vacuity of the new hypothesis set: the paper's list, seed and machine, Theorem 2.1 for them
(with an explicit volume procedure) and the family/pairing hypotheses hold at once. -/
def SeedsInterfaceSatisfiable'' : Prop :=
  ∃ (q R Dm : ℕ) (Vol : ∀ L : ℕ, Table q R 3 → Matrix (Fin (L + 2)) (Fin (L + 2)) ℂ)
    (S : SeedData q R 3) (e : BoxCfg q R 3 ≃ Fin Dm) (fam : ℕ → Table q R 3)
    (colIdx : ℕ → ℕ → ℕ),
    S.D = paperList e S.r ∧ S.seed = paperSeed ∧ S.halts = paperHalts ∧ SeedsTheorem Vol S ∧
      Computable₂ colIdx ∧ (∀ p j, 1 ≤ p → fam (colIdx p j) = S.col p j)

end

end RobustGap
