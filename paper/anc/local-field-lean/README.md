# Lean core for site-dependent fields on anchored open cubes

The conditional headline is `LocalField.everyLocalField`, with statement `LocalField.EveryLocalField` in [Spectral.lean](LocalField/Spectral.lean). The existential formulation is `LocalField.boundedComputableRobustFamily`. Both use the constants from the standalone proof.

## Verified

- A field has type `(Fin 3 → ℕ) → Table d R 3`. In volume `L`, `anchoredVolume` evaluates that same function at the lower corners of the translates that fit in `{0,…,L−1}³`. There is one field binder outside all volume and family-index queries. `InBall` requires a uniform upper norm bound strictly below the radius. For bounded fields it is equivalent to the strict supremum inequality.
- The finite-entry approximation theorem computes dyadic approximants from fixed rational coefficient tables. The family combines the three material terms as `(λ/u) • (A + T + q • F)`. Lean verifies the physically rescaled volume identity with the common assignment `V/λ`. Pairing gives an effective query index for the rational scale and price codes.
- The extractor uses only an ordinary computable Bool-valued separator. It bisects in closed intervals, retains the root on either answer at a tie, and evaluates Lagrange interpolants using computable rational weights. Lean proves the contour remainder on `|z| = 4`, with factor `(3/5)^(n+1)`, from holomorphy and the bound on `|z| < 5`. The rational error budget includes amplification of sampling errors by the weights. The clean-value decoder uses effective strict cuts to recover the entire halting language of the released universal core.
- The moving-input obstruction applies to any Hermitian centre `W`, including a noncomputable one. A constant field equal to the difference of two close tables identifies their volumes. The finite-precision argument from the cubic release proves decidability when the gapped set is constant throughout the sup-norm ball.
- The 3,281-row ROM is checked against the three emitted job graphs. On an admitted prime-seven seed, the common unit-walk prefix reaches cleanup with exactly the bounded ROM's halting counter. A run with no bounded ROM halt reaches the N stop. Lean checks the retained prime valuations, removal of the clock and work factors, and the three Y columns `(2^T - j) * 2^ell` from the paper's residue conditions. The source-data check compares the ROM, all three complete job graphs and all 109 unit tables with the pinned JSON.
- The emitted ROM acts on the prime-register file as specified, including the clock update and both decrement branches. `registerAccepts_exact` relates its unbounded execution from the prime-seven seed to register-file acceptance.
- The source fetch, repeated division by two, and opcode dispatch agree with the exact tape decoder. The verified unit-role certificate checker proves termination for MUL, DIV and FLOOR on every finite square, including arbitrary coordinates and internal entry roles. FLOOR returns the floor quotient with zero scratch on normal inputs.
- The higher-level register source is lowered to the exact emitted ROM. Each of its 112 instructions has a kernel-checked fragment lemma in [SourceROMGenerated.lean](LocalField/SourceROMGenerated.lean). `printerROM_source` assembles the fragments and proves equivalence of acceptance and output valuations from the actual seed.
- The seed exponent recovers the exact station index and length. The cursor chooses the least exponent satisfying the CRT and size conditions, and the emitted optional interpreter halts exactly when the selected tape halts. The station proofs give the correct bounded output and synchronized eventual columns for all three jobs. See [StationCorrespondence.lean](LocalField/StationCorrespondence.lean).
- All 19 bank bindings and 167 nonstation macro rows are checked against the pinned table. The count, bin, move and transfer proofs derive the pure-power seed marks from their source parity. The projection and price proofs give the exact rear and front placements, including finite-volume behavior. See [BankSeedRouting.lean](LocalField/BankSeedRouting.lean) and [BankPointPlacement.lean](LocalField/BankPointPlacement.lean).
- The 13 nonstation graphs and all three station jobs terminate from every emitted role in the square, including malformed register contents. The proofs cover the bin scan, partial arithmetic batches, all station cleanup exchanges, and both drains. Every component containing an emitted vertex in the square is a tree with a unique designated stop. See [BankComponents.lean](LocalField/BankComponents.lean) and [StationJobTermination.lean](LocalField/StationJobTermination.lean).
- Every fixed logical box shares a cutoff after which the ideal point bits, authorized Y occupations, source and comparison signs, domain tests and unit instructions agree at all larger sizes. Variable N occupations leave the box along their prescribed faces. See [BankInstructions.lean](LocalField/BankInstructions.lean).
- The three-projection incidence count proves the Hamming inequality from the demand cover. The tier inequalities and weighted debit identity give the cascade's one-sixteenth bound from the per-tier error counts.
- The D generator identities force the cut kernel into the required Pauli tensor line. Lean verifies the Bell-label character and fusion ranks four and one for the common and separate transported factors.

## Inputs to the conditional theorem

`PerturbationExpansion` supplies the holomorphic bounded price root and the increasing real branch contrast for each fixed field. `LongDistanceExchange` supplies the strict spectral sign implications and the field-independent clean value with effective halting cuts. Both are hypotheses. `interfacesSatisfiable` gives an affine branch and an explicit diagonal matrix sequence with a growing spectral grid, using the same arbitrary field type and the same undecidable clean language. Its volume procedure is a mathematical model of the interfaces.

The headline takes the Hermitian norm bound and the computability of the concrete material family. The separate approximation theorem discharges computability once the exact rational table coordinates are supplied. The exact rational physical tables and the identification of the logical printer with the packed quantum operators remain open, along with the full-space bounds, block expansion and exchange estimates. The exact-tape statement `LocalField.printedFieldInseparability` uses the clean series (33.2) and proves the rational cuts from its approximation and tail estimates. `physicalBlankHalts_reduction` is a computable many-one reduction from the released `blankCodeHalts`. `physicalBlankHalts_undecidable` discharges the tape premise in the exact-tape headline. See [STATEMENT-MISMATCHES.md](STATEMENT-MISMATCHES.md) for the mapping to all numbered lemmas and the status of the re-check.

## Build and audit

Lean v4.35.0 and Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679` are pinned. Install the dependency build cache, then run the following from the project directory with the Lean toolchain and bubblewrap on PATH.

```sh
export LEAN_NUM_THREADS=1
PAPER_TABLE=../local-field/table.run.json
lake exe cache get
lake build
python3 -I -B scripts/gen_challenge.py --check
python3 -I -B scripts/gen_source_rom.py "$PAPER_TABLE" --check
python3 -I -B scripts/gen_banks.py "$PAPER_TABLE" --check
lake build Challenge
AUDIT_BWRAP="$(command -v bwrap)" bash scripts/audit.sh
lake comparator --config comparator.json
python3 -I -B scripts/check_printer.py "$PAPER_TABLE"
sha256sum -c SOURCE.sha256
```

The default library contains the proofs. The generated Challenge has intentional stubs, one per comparator target. The standalone audit exports the Challenge and Solution, compares their signatures and checks the Solution export with Lean and nanoda. The acceptance runs and source hashes are in [RECEIPT.md](RECEIPT.md).
