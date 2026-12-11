# Lean core for robust spectral-gap inseparability on open squares

This folder formalizes the computable-shift reduction in Section 18 of *Spectral-gap undecidability does not require fine-tuning*. The stencil is fixed at (3 × 3), and the open-square Hamiltonian sums all fully contained translates.

**Shift scope.** The released 3D theorem covers every small Hermitian shift, including noncomputable ones. The planar theorem covers every **computable** Hermitian shift of operator norm strictly less than `1/16`. The index map depends on the shift and uses a computable name for it.

## What is verified

The headline is `PlanarGap.inseparabilityFromLocalTable` in `PlanarGap/Theorem.lean`. For the fixed base-rule input, it gives one bounded, uniformly rational family. It constructs the seed table and its exact encoding within Lean, then forms the family by subtracting the rational countershift listed at each column. For each shift in scope, Lean proves the existence of a total computable index map. It sends positive halting programs to the gapped set and positive nonhalting programs to the strongly gapless set. A decidable separator for those sets would decide halting.

- **Physical seeds.** `physicalSeed_verified` constructs a primitive recursive coordinate code for each scaled table. Each entry uses fixed natural counts for the stencil terms and an explicit common denominator for the program-dependent selector, bonus, wall and hopping weights. Lean proves that the denominator is positive, the offset cannot truncate, decoding gives exactly the physical table, and the table is Hermitian. A single computably specified dyadic exponent, fixed from the local rule and collar strength, makes every scaled seed have operator norm at most `1/2`. The headline uses these results directly.
- **Countershifts.** `computableCountershift` selects a sufficiently precise rational Hermitian approximation from the shift's operator-norm Cauchy name and computes its index in the released rational list. The strict residual margin uses the explicit selector size and the fixed tolerance exponents in Section 18. The listed countershifts have norm below `1/8`. Consequently every table in the constructed family has norm below `5/8`.
- **Controller core.** A fixed finite-register program is chosen from the released compiler's universality theorem. Lean proves that the bounded terminal answer converges to the pinned halting predicate. It also checks register projection, the abstract tap that selects a positive program, floor division of lengths, mixed-radix tap bounds, and the per-antidiagonal selector cost bound in Section 13.2. The outer local table defines the collar, selector, beam, answer transport, wall penalties and centered hopping in terms of the base letter rule.
- **Consistency.** `namedInputsConsistent` verifies the named interfaces in an abstract model. The histogram model has a singleton alphabet. The spectral model has disjoint rational seed neighborhoods and explicit finite diagonal matrices with an isolated band of the specified rank and a dense energy mesh. The volume procedure is a parameter, as in the released 3D consistency check.

## Named inputs

`HistogramInput` states the arbitrary-fault histogram estimate of Theorem 14.1 for the supplied letter rule and its local failure counter. `StabilityInput` states the separation and rank of the lowest band under a permitted residual. `TwoWallBandInput` states density in a finite-volume interval above the actual ground. The local-table theorem feeds the histogram estimate to stability and uses stability and the two-wall density estimate to obtain the spectral promises.

## Not formalized

- The microscopic balanced base letter predicates, allocation and execution of the self-simulating verifier tableau, and the proof that legal finite-board words implement the register projection, tap, and corner answer in Sections 12–13. The base letter rule is an explicit finite input to the table definition and headline.
- The proofs of the histogram, stability and two-wall estimates, including spectral flow and the argument for the interval in the two-wall spectrum.

[Statement mismatches](STATEMENT-MISMATCHES.md)

## Build and audit

- `PlanarGap/Definitions.lean` holds the definitions shared with the comparator. `PhysicalSeed` and `SeedEncoding` contain the seed proofs, `Countershift` and `Reduction` contain the effective reduction, and `Theorem` exposes the headline.
- `RobustGap/` reuses the dimension-generic definitions, rational lists, exact norm tests, and finite-register compiler proofs from the released 3D source.
- `Challenge.lean` is the generated comparator template outside the default library. `PlanarGap/Solution.lean` imports the proofs, and `PlanarGap/Audit.lean` prints their axioms.

Build with Lean v4.35.0 and Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`.

```sh
export LEAN_NUM_THREADS=1
lake exe cache get
lake build
python3 -I -B scripts/gen_challenge.py --check
lake comparator --config comparator.json
bash scripts/audit.sh
```

The Lake package supplies `-j1 -M6144`. Run one Lean command at a time. The independent audit exports the same named proofs to Lean's `leanchecker` and nanoda. Set `AUDIT_BWRAP` to a compatible bubblewrap binary to run the exports in a read-only, network-free sandbox. [Receipt](RECEIPT.md)

Current manuscript: *Spectral-gap undecidability does not require fine-tuning*. Robustness to shared perturbations on open lattices in one, two and three dimensions.

The accompanying 3D field re-check report has SHA-256 `f8998469ac374e0159a4c15a9aaefdaf615868af4bcdf52a4b7eb6aefbe2ca94`.
