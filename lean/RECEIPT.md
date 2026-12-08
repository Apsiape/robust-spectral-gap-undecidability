# Clean-clone receipt

A build and audit of this folder from a fresh clone, exactly as an outside checker would run it.

- **Date** (from `date`): 7 December 2026, 22:42 to 22:52 PST (8 December 2026, 06:42 to 06:52 UTC).
- **Cloned commit:** `528f474c6420c165fae95cf209c13c8e6637b3cd` (branch `v2.1-arxiv`), by `git clone`
  from a git bundle of this repository. The clone held no build artifacts before the build.
  The clone was then fast-forwarded to `4a2db5e80fdb040f485f2ec88135a671635e672b`, which changes
  only `lean/README.md` and `lean/scripts/audit.sh`, and the audit script was run again.
- **Toolchain:** `leanprover/lean4:v4.35.0`: Lean (version 4.35.0, x86_64-unknown-linux-gnu, commit
  `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`, Release); Lake version 5.0.0-src+eb6cafb. Linux
  x86_64. The release toolchain was used as a plain directory rather than through elan. Its `lean`
  was wrapped to add `-j1 -M6144` and to run one compilation at a time.
- **Mathlib:** `56a005855ea17e0b0958f73ec801ae140b0a1679`, required in `lakefile.lean` and pinned in
  `lake-manifest.json` (sha256 `11b02bab06a315566868ae1912f6713b3be71e592eeb26c40ebfb1064331fd6f`).
  The manifest also pins plausible `dfa4f381`, LeanSearchClient `d6b4c7be`, importGraph `a41f0e9a`,
  proofwidgets `df72b022`, aesop `4a174c49`, Qq `dce0ad79`, batteries `66e46918` and Cli `c24fe607`.
  Lake generated it in an earlier fresh-clone build of `e8620c0298f1eae163704c084b924928eea06062`
  (`lake exe cache get` exit 0, `lake build` exit 0). It was committed unchanged in
  `07f4b56b80b3150ee793884cfd2e2035e29f3163`, and the build below left it unchanged.

## Commands

Run in `lean/` of the clone, in this order.

| Command | Exit | Result |
|---|---|---|
| `git clone -b v2.1-arxiv <bundle> repo` | 0 | commit `528f474c` |
| `lake exe cache get` | 0 | 81 s; 9031 Mathlib build files downloaded and decompressed |
| `lake build` | 0 | 62 s; "Build completed successfully (2781 jobs)"; the 21 `RobustGap` modules compiled; no error, no `sorry` warning; tracked files unchanged |
| `AUDIT_BWRAP=<bwrap> bash scripts/audit.sh` | 0 | 158 s; `AUDIT PASS` |
| `lake comparator --config comparator.json` | 0 | 75 s; "nanoda kernel accepts the solution", "Lean default kernel accepts the solution", "Your solution is okay!" |
| `python3 -I -B scripts/gen_challenge.py --check` | 0 | `CHECK PASS` |
| `git merge --ff-only <4a2db5e8>` | 0 | changes `lean/README.md` and `lean/scripts/audit.sh` only |
| `lake build` | 0 | 10 s; nothing recompiled |
| `AUDIT_BWRAP=<bwrap> bash scripts/audit.sh` | 0 | 159 s; `AUDIT PASS` (steps below) |

The steps of the second `scripts/audit.sh` run:

| Step | Exit | Result |
|---|---|---|
| `lake env lean -j1 -M6144 RobustGap/Audit.lean` | 0 | 9 axiom lines |
| `lake env lean -j1 -M6144 RobustGap/AuditC3a.lean` | 0 | 9 axiom lines |
| `lake env lean -j1 -M6144 RobustGap/AuditC3b.lean` | 0 | 8 axiom lines |
| axiom check | pass | 26 of 26 targets exactly `[propext, Classical.choice, Quot.sound]` |
| `sorry` count of `RobustGap/*.lean` (21 files, comments included) | pass | 0 |
| `lake build Challenge` | 0 | 26 intended `declaration uses sorry` warnings, one per target |
| `leanexport Challenge` (bubblewrap sandbox: read-only, no network) | 0 | 202001403 bytes |
| `leanexport RobustGap.Solution` (same sandbox) | 0 | 237341083 bytes |
| `python3 -I -B scripts/compare_exports.py` | 0 | 35830 Challenge and 39379 Solution declarations; all 35803 non-target Challenge declarations structurally identical in the Solution; all 26 target signatures equal; Solution axioms `Classical.choice`, `Quot.sound`, `propext` |
| `leanchecker --from-export Solution.ndjson` | 0 | "Lean default kernel accepts the solution" |
| `nanoda_bin` (permitted axioms `propext`, `Classical.choice`, `Quot.sound`; any other axiom is a hard error) | 0 | accepted |

## Sorry count

Default library `RobustGap` (21 modules): 0 occurrences of `sorry` in the sources, 0 `sorry`
warnings in the build. The only `sorry`s are the 26 stubs of `Challenge.lean`, outside the default
target.

## Axioms

```
'RobustGap.tableNormIsOperatorNorm' depends on axioms: [propext, Classical.choice, Quot.sound]
'RobustGap.eigsAreEigenvalues' depends on axioms: [propext, Classical.choice, Quot.sound]
'RobustGap.promisesDisjoint' depends on axioms: [propext, Classical.choice, Quot.sound]
'RobustGap.propUniform' depends on axioms: [propext, Classical.choice, Quot.sound]
'RobustGap.propUniform_a' depends on axioms: [propext, Classical.choice, Quot.sound]
'RobustGap.propUniform_b' depends on axioms: [propext, Classical.choice, Quot.sound]
'RobustGap.inseparabilityVia' depends on axioms: [propext, Classical.choice, Quot.sound]
'RobustGap.inseparabilityThmA' depends on axioms: [propext, Classical.choice, Quot.sound]
'RobustGap.seedsInterfaceSatisfiable' depends on axioms: [propext, Classical.choice, Quot.sound]
'RobustGap.normLtIffPosDef' depends on axioms: [propext, Classical.choice, Quot.sound]
'RobustGap.sylvesterCriterion' depends on axioms: [propext, Classical.choice, Quot.sound]
'RobustGap.strictMembershipByMinors' depends on axioms: [propext, Classical.choice, Quot.sound]
'RobustGap.strictMembershipDecidable' depends on axioms: [propext, Classical.choice, Quot.sound]
'RobustGap.paperListClauses' depends on axioms: [propext, Classical.choice, Quot.sound]
'RobustGap.paperListEffective' depends on axioms: [propext, Classical.choice, Quot.sound]
'RobustGap.inseparabilityVia'' depends on axioms: [propext, Classical.choice, Quot.sound]
'RobustGap.inseparabilityThmA'' depends on axioms: [propext, Classical.choice, Quot.sound]
'RobustGap.seedsInterfaceSatisfiable'' depends on axioms: [propext, Classical.choice, Quot.sound]
'RobustGap.paperSeedPrime' depends on axioms: [propext, Classical.choice, Quot.sound]
'RobustGap.twoCounterSimulates' depends on axioms: [propext, Classical.choice, Quot.sound]
'RobustGap.twoCounterFiniteControl' depends on axioms: [propext, Classical.choice, Quot.sound]
'RobustGap.preludeComputesKI' depends on axioms: [propext, Classical.choice, Quot.sound]
'RobustGap.registerUniversal' depends on axioms: [propext, Classical.choice, Quot.sound]
'RobustGap.paperInterpreterRuns' depends on axioms: [propext, Classical.choice, Quot.sound]
'RobustGap.inseparabilityThmA''' depends on axioms: [propext, Classical.choice, Quot.sound]
'RobustGap.seedsInterfaceSatisfiable''' depends on axioms: [propext, Classical.choice, Quot.sound]
```

`AXIOMS.txt` lists the same 26 targets with the same axioms.

## Export hashes (sha256)

- `Challenge`: `762063d8ee83b5e35d45e8aaf23e8812abf0b2c651f11be575dd0faa061ba48d` (202001403 bytes)
- `RobustGap.Solution`: `371c619d3eef99b5253b1a858a4b172f589c64fe50ac2c2fce83166930efab53` (237341083 bytes)

Both exports are byte-identical to the exports of a direct `lean` build of the same sources against
a prebuilt Mathlib at the same commit.

## Kernel verdicts

- Lean's default kernel accepts the Solution export (`leanchecker --from-export`, and again inside
  `lake comparator`).
- nanoda 0.4.19 accepts the Solution export with permitted axioms `propext`, `Classical.choice` and
  `Quot.sound` (`scripts/audit.sh`, and again inside `lake comparator`).
