# Lean core for robust spectral-gap inseparability on open chains

The headline is `ChainGap.inseparabilityFromLocalTable` in `ChainGap/Theorem.lean`. It uses the four-site open-chain translate sum, the CPW promises with a simple gapped ground state, and paired indices `(k,j)` from (10.2). For each Hermitian shift of norm below `1/2` given by a computable norm-Cauchy name, it provides a total computable, shift-dependent index map. The map sends halting inputs to the gapped set and nonhalting inputs to the dense-window gapless set. A decidable separator would decide blank-input halting.

## Verified

- The chain's unary-prefix and fixed-width instruction format has undecidable blank-input halting. The proof compiles the released finite two-counter machine into that format, installs initial counters by a computable instruction prefix, and verifies the two simulations and the eventual result of bounded execution.
- The seed uses the literal program words and a sparse four-site column reader. Its input-dependent coefficients are the selector weights and the closed-end line projection. Lean verifies the affine coefficient expansion, primitive-recursive exact coordinate code, positive common denominator and nontruncating offset. The canonical Hermitian seed uses a single scale and has operator norm at most `1/2`. The local dimension is represented as `2 + 8 * 2^688384`.
- Lean proves symmetry of the pad and selector terms and verifies the simulator reader's support, radix packing, and installation. It proves that paired-Hadamard amplitudes transpose correctly under a decoded matching. The decoded clock edits have individual reversal proofs for entry, the two chooser edges, exit, birth, acquisition, both turn directions and both sweep directions. The slot proofs cover port and tape exchanges, the parked bit and the stripped Hadamard action.
- `scripts/gen_compiler_certificate.py` takes the unpacked instructions from the fixed Python lowerer. It emits 200 small page checks against the literal ROM, including repacking for opcode 9. An assembling proof and `compilerQuery_agrees` establish execution agreement for every input and the same query fuel. The generator also locates all 99 source shifts and checks each emitted instruction fragment. `shiftFragment_executes` proves the shift's result under the word-range assumptions.
- `scripts/gen_source_certificate.py` transcribes the 42 definitions of `data/level_rule.py` into a structured Lean program. Lean lowers its 350 top-level statement fragments and checks their instruction addresses, fresh-register checkpoints and emitted words against the installed ROM. The proof `ruleQuery_agrees` gives the same result on every query, including literal self-lookup.
- The separate integer evaluator `evaluateProgram` runs the structured program with Python integer and short-circuit semantics. Generated production-width examples check every nonzero request, including both endpoints of each active example and all four head-bit assignments at a Hadamard turn.
- `PackedLayout.lean` proves the decode-encode round trips for level-one sites and packed windows, the bound on a guarded splice, and preservation of every field disjoint from the two Hadamard bits. The generated 14-class interface assembles the actual query obligations. `inseparabilityFromRawTable` states the headline for the scaled raw seed under those matching obligations and the named spectral inputs.
- The emitted `get` definition agrees with the source's integer semantics on all inputs satisfying the word-range conditions. Lean checks all 20 ROM instructions for that definition and proves the explicit fuel, return address, returned field and preserved registers.
- The countershift list reuses the released exact norm test. Lean constructs the shift-dependent index directly from a sufficiently precise approximation. The entire padded family has norm below `3/2`.
- The finite proofs cover the disability graph and its vertex-cover bound, the reach arithmetic of §6, the corrected two-region slot indices, port restoration, pair alignment and the two-output identity in §5.4, the determinant estimate and price arithmetic in (7.1), the site charges and six-unit scalar shift in §7, word, history and sweep bounds, and the arithmetic expression lowering.
- `chainInputsSatisfiable` gives a joint abstract instance using a scalar local table, disjoint seed neighborhoods, and finite diagonal matrices. Its gapped spectra have a simple ground state. Its other spectra are increasingly fine meshes starting at the ground.

## Named hypotheses

`ChainInputs` takes the register contraction, selective gap, and phase compression interfaces. The relative form statement includes the unitary and scalar energy shift, the two form inequalities against the reference, and the gapped-branch transfer. The dense field of ChainInputs supplies the dense-window transfer of Lemma 3.4. The effective majorant for choosing the radius in §10.1 is a parameter. Lean checks the dyadic radius calculation from that majorant.

## Proof boundary

The named analytic inputs cover Theorem 3.3, Lemmas 3.4 and 4.1, the register analysis in §§5.5–6.4, and the effective short-interval majorant in §10.1. The selector determinant proof uses a cleared determinant and a positive eigenvalue list. The finite operator proofs work in aligned coordinates.

The source certificate takes option (b) for the word semantics in §5.4.4. `WordVM.Source.ruleQuery` runs the Lean lowering of the structured rule with the paper's word width and fuel. Opcode 9 reads the image generated by that same Lean lowering. `simulatorQuery_agrees_source` identifies the query used in `rawEntry` with this semantics at level 1, request `3 + 100 * (width - 1) + colour`, parameter zero and the packed window as the column. The equality is unconditional on the column. The unqualified equality with ordinary Python integer evaluation is false. At level 1, request 1, parameter 0 and label `2^11014140`, Python's idle descriptor equals `2^11014144`. Lean proves that the word result is strictly smaller for this input, and that no recursion-depth budget gives equality. The label exceeds all four-site packed columns. The equality on the packed domain, including sufficient fuel, remains open.

Full raw Hermiticity still requires `LevelOneMoveChecks` for the actual packed descriptors. The decoded proofs establish the clock and bit edits under the stated legality and transport conditions. Applying them to every active result of the certified word rule still requires the connection between its packed outputs and those conditions. The headline uses the Hermitian table read from the ordered triangle, whose agreement with the raw table is conditional on raw Hermiticity.

## Build and audit

Use Lean v4.35.0 and Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`.

```sh
export LEAN_NUM_THREADS=1
lake exe cache get
lake build
python3 -I -B scripts/check_table.py
python3 -I -B scripts/gen_compiler_certificate.py --check
python3 -I -B scripts/gen_source_certificate.py --check
python3 -I -B scripts/gen_level_one_examples.py --check
python3 -I -B scripts/gen_get_certificate.py --check
python3 -I -B scripts/gen_match_assembly.py --check
python3 -I -B scripts/check_integer_overflow.py
python3 -I -B scripts/gen_challenge.py --check
lake comparator --config comparator.json
bash scripts/audit.sh
sha256sum -c SOURCE.sha256
```

Set `COMPARATOR_BWRAP` and `AUDIT_BWRAP` to the bubblewrap executable if it is outside the shell path. The generated challenge and solution wrap the same statement declarations. The solution export includes their transitive proof dependencies and is independently replayed by Lean and nanoda. [Verification receipt](RECEIPT.md)
