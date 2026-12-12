# Lean implications for Theorems I and J

The two results are conditional. Lean proves that a total computable separator leads to a contradiction in each case. It checks the finite arithmetic used by both arguments. The construction of the physical models and their spectral estimates remain hypotheses. [STATEMENT-MISMATCHES.md](STATEMENT-MISMATCHES.md) spells out each interface.

| Result | Lean declaration | Scope |
|---|---|---|
| Theorem I, open cubes | [Additions.spectral_radius_readout](Additions/Bidiagonal.lean) | One computable family with a 3 × 3 × 3 stencil, J ≤ 452000, inseparable for each fixed Hermitian field with uniform bound strictly below 452000 / 2⁶⁴ |
| Theorem J, rings | [Additions.ordered_rings](Additions/RingOrder.lean) | One computable enumeration of all rational Hermitian tables of norm < 1, inseparable at every fixed Hermitian shift of norm < 1/8 |

Both results use the operator norm. [RobustGap/Defs.lean](RobustGap/Defs.lean) counts eigenvalues with multiplicity. The gapped promise requires eventual simplicity and a uniform positive gap. The dense-window promise requires a whole interval above the ground energy to be approximated at every sufficiently large length. A separator is a total computable function to Bool, true on the first promise and false on the second. Its behavior elsewhere is unrestricted.

## Open cubes

* [PriceOrder](Additions/PriceOrder.lean) enumerates common denominators starting at one, then numerators, with 1 ≤ u ≤ 101/100 and |θ| ≤ 1/8192. [Order](Additions/Order.lean) retains the first occurrence and proves both directions of effective indexing. Bisection uses the simpler paired codes internally.
* [Radius](Additions/Radius.lean) specializes the material family from Theorem H to (A + θF)/u, where A includes the shift. Multiplying the anchored volume by u recovers the raw terms with the same field multiplied by u. The field depends only on the anchor and stays fixed across queries and sizes. Given the energy enclosure, Lean checks the row totals and derives J ≤ 452000. It proves the field comparisons for physical scales up to 101/100 and complex scales of modulus at most 4. For J > 0 this gives a normalized radius of at least 2⁻⁶⁴.
* [Queries](LocalField/Queries.lean) keeps a midpoint root as an endpoint for either answer at a tie. The error at depth k is at most twice the cap divided by 2ᵏ. [Readout](LocalField/Readout.lean) computes the rational interpolation weights and controls the amplification of sampling errors. [Contour](LocalField/Contour.lean) integrates on the circle of radius 3 and proves a truncation bound of 2⁻¹³ (101/199)ⁿ⁺¹ at the stated cap. For precision k, use n+1 = 2(k+1) nodes and bisection depth k+2 plus a computable upper bound on the sum of absolute interpolation weights. Each source of error then contributes at most 2⁻⁽ᵏ⁺¹⁾.
* [Counts](Additions/Counts.lean) counts the hits of powers of three in the requested pair of binary bins. The even requests use the full octave. [Stations](Additions/Stations.lean) uses the first accepting time of the exact two-counter tape for the odd request, including time zero. [Ordinary](Additions/Ordinary.lean) supplies an effective geometric tail for the ordinary sum.
* [Bidiagonal](Additions/Bidiagonal.lean) computes the two-term determinant recurrence for the shifted Gram matrix over rational codes. The test for all positive leading minors gives a comparison with the smallest singular value under CleanSpectrum. Bisection on [−1,1] at depth k+1 then gives a rational approximation to every clean splitting with error at most 2⁻ᵏ. No approximation oracle is supplied.
* [Clean](Additions/Clean.lean) derives the optional tail below Δ/4 from the two-sided splitting bounds. It reads two bits per station, first whether b ≥ 1 and then whether b ≥ 2. Subtracting the first copy before the second comparison implements the 3Δ/2 threshold when that copy was present. This recovers the multiplicities even when they depend on halting times. The first bit at each station decides [physicalBlankHalts](LocalField/TapeUniversality.lean), which is impossible.

## Rings

* [Tables](Additions/Tables.lean) uses a modular shift at every site, including translates across the seam. [Height](Additions/Height.lean) and [RingOrder](Additions/RingOrder.lean) enumerate by rational height. A factorial grid represents all denominators up to the current height. The primitive recursive test checks for a denominator within that bound. Since entries have modulus below one this suffices for the numerator bound. The enumeration scans real and imaginary coordinates in row order and ignores the redundant lower triangle. The first-occurrence rule gives each valid matrix exactly one index. The strict norm test uses the two rational positive-definiteness tests from [MemTest](RobustGap/MemTest.lean).
* [Growth](Additions/Growth.lean) uses u₁ = 10 and uₙ₊₁ = 16(n+n₀)ᴮ uₙ. At level j put p = uⱼ₊₁ᵃ. The tolerance is λ / 2^(p^E). A fixed precision offset c makes N = 2^(c+p^E) fine enough for both approximations. The proof bounds the full grid by (2N+1)^(2D²) for matrix size D, and proves this is less than 2^K eventually for K = 2^(j³).
* [Shift](Additions/Shift.lean) computes the query for a sampled center minus a net point. It proves that the offset-coordinate subtraction is exact and the query lies inside the unit ball. [Rings](Additions/Rings.lean) proves that a single net point works simultaneously for every j⁴-bit program at that level. The algorithm enumerates the whole net without an oracle for V, so V may be noncomputable.
* [Programs](Additions/Programs.lean) uses two self-delimiting binary headers, a j³-bit position and zero padding. The program list and every answer row are computable. A partial recursive program takes a position and halts exactly when the corresponding bit of the first missing row is one. Applying its own code as the code argument makes the matched row equal the missing row. The contradiction allows a different putative separator at each fixed V.
* [Repair](Additions/Repair.lean) isolates the counting argument in §40.2.2. A path can leave the block. The bound charges visits to a global edge using the filling count for the original exterior. A second lemma gives the interval-averaging bound for the initial charge on a ring. Both statements expose the combinatorial estimates that the physical argument must still supply.

Theorem J uses the strict radius 1/8. Corollary 43.1 extends it to the open unit ball by an additional argument outside this core. The two results share a total of 152 targets. Appendix A.4 states the hypotheses for each.

## Reproduction

The project pins Lean 4.35.0 and the nine dependencies in the Lake manifest. The local libraries include all required RobustGap and LocalField modules. Use the pinned Linux toolchain with its bundled leanexport, leanchecker and nanoda_bin, bubblewrap, Python 3 and a populated Mathlib cache. Run the following from the project root. Preserve executable permissions on the shell scripts or restore them as shown.

```sh
chmod +x scripts/gated-bwrap.sh
export LEAN_NUM_THREADS=1
lake exe cache get
bash scripts/accept.sh
sha256sum -c SOURCE.sha256
```

The script checks the generators, builds the proof and Challenge libraries, audits the axioms, compares both exports, replays the Solution export with Lean and nanoda, and runs the official Lake comparator. It records available memory before each phase. The [receipt](RECEIPT.md) records the pins, export digests and distribution manifest.

The default library builds the proofs and the generated aliases in [Solution](Additions/Solution.lean). The separate [Challenge](Challenge.lean) has intentional comparison stubs. The targets and configuration are generated from the theorem signatures. This is an integrity and kernel check of the stated interfaces. It cannot establish that the hypotheses hold for the proposed physical constructions.
