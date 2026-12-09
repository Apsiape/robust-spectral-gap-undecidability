# Clean-clone receipt

A build and audit of this folder from a fresh clone, exactly as an outside checker would run it.

- **Date** (from `date`): 8 December 2026, 13:00 to 13:07 PST (21:00 to 21:07 UTC).
- **Cloned commit:** `a2d2109267e5b9e5685e505edb99f954e279e362`, by `git clone` from a git bundle of this repository.
  The clone held no build artifacts before the build.
- **Source identity that survives a squash.** The tree of `lean/` at the cloned commit is
  `48d2216a0a4580c8dc6535e685dda361586cfb26` (`git rev-parse <commit>:lean`). That tree contains the previous text of
  this receipt; the commit that adds this text changes no other file under `lean/`. On any later commit, the other 36
  files of `lean/` are the ones built here exactly when

  ```sh
  git ls-tree -r HEAD lean | grep -v 'lean/RECEIPT.md$' | sha256sum
  ```

  prints `98e639b323bfae1a3ee910fd0c518ab09a03d6718165e782aaf1dc5db8e784ac`. The objects at the cloned commit:

  | Path | Git object |
  |---|---|
  | `lean/RobustGap/` | `eb13220cf23f70e058c1fc7518a5041fb1afbb50` |
  | `lean/Challenge/` | `5ed66938fc9d03d96c444fae881716a2ef17b276` |
  | `lean/scripts/` | `efc5494b39ad29c2d4b268fb05f0c821a9d6e213` |
  | `lean/Challenge.lean` | `4d29964dd15b4d3e01a3576be773cc6791a6419e` |
  | `lean/lakefile.lean` | `56c712837f2c83caf12d75f115fc83e96480be5d` |
  | `lean/lean-toolchain` | `a6aff065db2882c535684f8c5bcd4f16e9a23915` |
  | `lean/lake-manifest.json` | `f2093455b8eb573efd1c4c2f04b1fa4ecb0a55ca` |
  | `lean/comparator.json` | `ebb2d3cdd6256c4065978d012aeb113093e56d2f` |
  | `lean/AXIOMS.txt` | `e9319153e2e731619bc52e89f048d0ca5d032360` |
  | `lean/README.md` | `98ed8d034c67b5ca87569a81f45bd6942a01a20c` |
  | `lean/.gitignore` | `01f8cdb637da2370fa79960e25efa59dd8cffd6d` |

- **Toolchain:** `leanprover/lean4:v4.35.0`: Lean (version 4.35.0, x86_64-unknown-linux-gnu, commit
  `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`, Release); Lake version 5.0.0-src+eb6cafb. Linux x86_64. The release
  toolchain was used as a plain directory rather than through elan. Its `lean` was wrapped to add `-j1 -M6144` and to
  run one compilation at a time.
- **Mathlib:** `56a005855ea17e0b0958f73ec801ae140b0a1679`, required in `lakefile.lean` and pinned in
  `lake-manifest.json` (sha256 `11b02bab06a315566868ae1912f6713b3be71e592eeb26c40ebfb1064331fd6f`, unchanged by the
  build). The manifest also pins plausible `dfa4f381`, LeanSearchClient `d6b4c7be`, importGraph `a41f0e9a`,
  proofwidgets `df72b022`, aesop `4a174c49`, Qq `dce0ad79`, batteries `66e46918` and Cli `c24fe607`.

## Commands

Run in `lean/` of the clone, in this order.

| Command | Exit | Result |
|---|---|---|
| `git clone -b <branch> <bundle> repo` | 0 | commit `a2d2109` |
| `lake exe cache get` | 0 | 84 s; 9031 Mathlib build files downloaded and decompressed |
| `lake build` | 0 | 61 s; "Build completed successfully (2781 jobs)"; the 21 `RobustGap` modules compiled; no error, no `sorry` warning, no warning other than the module-system notes; tracked files unchanged |
| `AUDIT_BWRAP=<bwrap> bash scripts/audit.sh` | 0 | 152 s; `AUDIT PASS` (steps below) |
| `lake comparator --config comparator.json` | 0 | 73 s; "nanoda kernel accepts the solution", "Lean default kernel accepts the solution", "Your solution is okay!" |
| `python3 -I -B scripts/gen_challenge.py --check` | 0 | `CHECK PASS`: the Challenge files, targets and comparator config are generated |

Tracked files were unchanged after the audit, and no untracked file outside `.lake/` appeared.

The steps of the `scripts/audit.sh` run:

| Step | Exit | Result |
|---|---|---|
| `lake env lean -j1 -M6144 RobustGap/Audit.lean` | 0 | axiom lines of the `RobustGap.Defs` targets |
| `lake env lean -j1 -M6144 RobustGap/AuditC3a.lean` | 0 | axiom lines of the `RobustGap.DefsC3a` targets |
| `lake env lean -j1 -M6144 RobustGap/AuditC3b.lean` | 0 | axiom lines of the `RobustGap.DefsC3b` targets |
| axiom check | pass | 26 axiom lines; 26 of 26 targets exactly `[propext, Classical.choice, Quot.sound]` |
| `sorry` count of `RobustGap/*.lean` (21 files, comments included) | pass | 0 |
| `lake build Challenge` | 0 | 26 intended `declaration uses sorry` warnings, one per target |
| `leanexport Challenge` (bubblewrap sandbox: read-only, no network) | 0 | 202001403 bytes |
| `leanexport RobustGap.Solution` (same sandbox) | 0 | 237341083 bytes |
| `python3 -I -B scripts/compare_exports.py` | 0 | 35830 Challenge and 39379 Solution declarations; all 35803 non-target Challenge declarations structurally identical in the Solution; all 26 target signatures equal; Solution axioms `Classical.choice`, `Quot.sound`, `propext` |
| `leanchecker --from-export Solution.ndjson` | 0 | "Lean default kernel accepts the solution" |
| `nanoda_bin` (permitted axioms `propext`, `Classical.choice`, `Quot.sound`; any other axiom is a hard error) | 0 | accepted |

## Sorry count

Default library `RobustGap` (21 modules): 0 occurrences of `sorry` in the sources, 0 `sorry` warnings in the build.
The only `sorry`s are the 26 stubs of `Challenge.lean`, outside the default target.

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

## Kernel verdicts

- Lean's default kernel accepts the Solution export (`leanchecker --from-export`, and again inside
  `lake comparator`).
- nanoda accepts the Solution export with permitted axioms `propext`, `Classical.choice` and `Quot.sound`
  (`scripts/audit.sh`, and again inside `lake comparator`).
