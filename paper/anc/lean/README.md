# Lean core: spectral-gap undecidability under small perturbations

This folder is the Lean 4 formalization that accompanies the paper *Undecidability of the spectral
gap survives every small translation-invariant perturbation of the same range in three dimensions*
by S. Douglas and N. Mghirbi ([version 3.0.1](https://doi.org/10.5281/zenodo.24994904)).
Theorem, section and equation numbers below refer to that version.

## What is verified

Lean 4 with Mathlib verifies Proposition 11.1 with its consequences (a) and (b), and the
inseparability step of Theorem A (Section 9.2) for the open-cube volume map (2.1): no Hermitian
perturbation V with ‖V‖ < r, computable or not, admits a decidable separator of G(V) and 𝓛(V).
Three objects are concrete definitions: the list of Section 9.1, the seed p(e,U,v,w,z), and the
machine of Lemma 3.1 (a universal register interpreter compiled into a two-counter machine with a
clock prime, unbounded). Every property the argument uses is proved: exact strict membership
(Sylvester's criterion); the effective index; the two-counter simulation; finite control;
universality; the computation of k = U²+v and i = wU+z. The spectral input, Theorem 2.1, is the
only named hypothesis, and a machine-checked instance shows that it is consistent with the pinned
definitions. Every proof uses only `propext`, `Classical.choice` and `Quot.sound`, and two
independent kernels replay it.

Not formalized here: the proof of Theorem 2.1 (the spectral and stability estimates), the
finite-square geometry of Lemma 3.1 (the machine on {0,…,N−1}², its two trees, drains, termination
from arbitrary states and acceptance at every large N), and the other results of the paper.

The headline is `RobustGap.inseparabilityThmA''`, whose statement is `RobustGap.InseparabilityThmA''`
in `RobustGap/DefsC3b.lean`:

```lean
def InseparabilityThmA'' : Prop :=
  ∀ (q R Dm : ℕ) (S : SeedData q R 3) (e : BoxCfg q R 3 ≃ Fin Dm),
    S.D = paperList e S.r → S.seed = paperSeed → S.halts = paperHalts →
    SeedsTheorem (fun L h => volumeHam q R 3 L h) S →
    ∀ (fam : ℕ → Table q R 3) (colIdx : ℕ → ℕ → ℕ), Computable₂ colIdx →
      (∀ p j, 1 ≤ p → fam (colIdx p j) = S.col p j) →
      ∀ V : Table q R 3, V.IsHermitian → ‖V‖ < (S.r : ℝ) →
        ¬ HasDecidableSeparator (gappedSet fam V) (gaplessSet fam V)
```

The three equations `S.D = paperList e S.r`, `S.seed = paperSeed` and `S.halts = paperHalts` are
not assumptions about the world: they fix the list, the seed and the machine to the definitions of
Section 9.1, Section 9.2 and Lemma 3.1. `SeedsTheorem` is Theorem 2.1, stated for the open-cube
volume map `volumeHam` and the gapped and gapless promises of Section 2, which are defined for
sequences of finite Hermitian matrices in `RobustGap/Defs.lean`. The universal core of the
interpreter is chosen with `Classical.epsilon` among register programs with the universality
property; such a program exists (`registerUniversal`), and every statement holds for any choice.
`seedsInterfaceSatisfiable''` exhibits data that satisfy every hypothesis of the headline at once,
with an explicit volume procedure in place of the open-cube map, so the conditional theorem is not
vacuous.

## Layout

- `RobustGap/`: the default library, 21 modules, no `sorry`.
  - Definitions and statements: `Defs` (Sections 2 and 9, Proposition 11.1, the inseparability
    step), `DefsC3a` (Section 9.1), `DefsC3b` (the interpreter of Lemma 3.1 and Section 9.2).
  - Proofs: `Analysis`, `C1` (Proposition 11.1), `Comp` and `Diag` (the diagonal algorithm),
    `C2` (the inseparability step from named hypotheses), `Witness` (non-vacuity), `Membership`,
    `MemTest` and `C3a` (exact strict membership, the paper's list and its index), `RegMachine`,
    `TwoCounter`, `FiniteControl`, `Universal` and `C3b` (the interpreter, the seed and the
    headline).
  - `Solution`: the 26 targets under the Challenge names, each with exactly the Challenge
    statement as its type.
  - `Audit`, `AuditC3a`, `AuditC3b`: statement checks and `#print axioms` for all 26 targets.
- `Challenge/` and `Challenge.lean`: the comparator challenge. `Challenge/` holds copies of the
  three definition modules (only their imports of each other are renamed) and `Challenge.lean`
  holds one `sorry` stub per target. They import only Mathlib and lie outside the default target.
- `comparator.json`: the configuration for `lake comparator` (challenge `Challenge`, solution
  `RobustGap.Solution`, the 26 targets, permitted axioms `propext`, `Quot.sound`,
  `Classical.choice`, nanoda as an additional kernel).
- `AXIOMS.txt`: the 26 targets with their statements and axioms.
- `RECEIPT.md`: the record of a build and audit from a fresh clone.
- `scripts/`: `gen_challenge.py` regenerates, or with `--check` verifies, the Challenge files,
  `targets.txt` and `comparator.json` from the definition modules; `compare_exports.py` compares
  the Challenge and Solution exports independently of the official comparator; `audit.sh` runs the
  axiom audit, the sorry count, the export comparison, `leanchecker` and nanoda; `targets.txt`
  lists the 26 targets.

Module names carry the labels of the four parts: C1 is Proposition 11.1; C2 is the inseparability
step of Theorem A from named hypotheses; C3a is Section 9.1 (exact strict membership, the paper's
list and its index); C3b is the interpreter of Lemma 3.1 and Section 9.2.

## Build

Requirements: [elan](https://github.com/leanprover/elan), which installs the toolchain
`leanprover/lean4:v4.35.0` named in `lean-toolchain`; git; network access for Mathlib and its build
cache; about 8 GiB of memory; and about 9 GB of free disk space (Mathlib, its dependencies and
their build cache in `.lake/`). From this folder:

```sh
export LEAN_NUM_THREADS=1
lake exe cache get
lake build
```

`lakefile.lean` requires Mathlib at commit `56a005855ea17e0b0958f73ec801ae140b0a1679`, and
`lake-manifest.json` pins Mathlib and its dependencies. The default target is the `RobustGap`
library. The package passes `-j1 -M6144` to every Lean process it starts. For every file that
imports Mathlib, Lake prints a note that the import is "designed for use with the module system";
these notes are informational, and the build has no other warnings.

## Audit

After the build, from this folder:

```sh
lake env lean -j1 -M6144 RobustGap/Audit.lean
lake env lean -j1 -M6144 RobustGap/AuditC3a.lean
lake env lean -j1 -M6144 RobustGap/AuditC3b.lean
lake build Challenge
lake comparator --config comparator.json
bash scripts/audit.sh
python3 -I -B scripts/gen_challenge.py --check
```

- Each of the 26 `#print axioms` lines must read `[propext, Classical.choice, Quot.sound]`.
- `lake build Challenge` builds the statement template; as intended, it warns
  ``declaration uses `sorry` `` once for each of the 26 targets.
- `lake comparator` checks that every target in `RobustGap.Solution` has the Challenge statement,
  uses only the permitted axioms, and is accepted by Lean's kernel and by nanoda. It needs
  bubblewrap (`bwrap`); see `lake help comparator`.
- `scripts/audit.sh` repeats the checks without the comparator: the axiom lines of all 26 targets,
  a `sorry` count of `RobustGap/` (must be 0), exports of `Challenge` and `RobustGap.Solution`
  with the toolchain's `leanexport`, a structural comparison of the two exports
  (`scripts/compare_exports.py`), and kernel replay of the Solution export by
  `leanchecker --from-export` and by nanoda. Set `AUDIT_BWRAP` to a `bwrap` executable to run the
  exports in a read-only, network-free sandbox. Its outputs go to `.lake/audit/`.
- `scripts/gen_challenge.py --check` confirms that the Challenge files are exact mirrors of the
  definition modules.

Run one Lean process at a time. `RECEIPT.md` lists every command of a fresh-clone run with its exit
code, the axioms, the export hashes and both kernel verdicts.

Current manuscript: *Spectral-gap undecidability does not require fine-tuning*. Robustness to shared perturbations on open lattices in one, two and three dimensions.

The accompanying 3D field re-check report has SHA-256 `f8998469ac374e0159a4c15a9aaefdaf615868af4bcdf52a4b7eb6aefbe2ca94`.
