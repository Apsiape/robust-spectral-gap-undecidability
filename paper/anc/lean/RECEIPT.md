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

Companion 3D field re-check report SHA-256: `f8998469ac374e0159a4c15a9aaefdaf615868af4bcdf52a4b7eb6aefbe2ca94`.

## Distribution manifest

37 shipped files, excluding this receipt. SHA-256 of the following UTF-8 list with final LF is `5ae1ce36f174f724747895b5a1fe38080d37c931143699cff3309aad304a87c3`.

```text
fde850d24186b6e99c8c0debd641fb3ab85198b109eb66f71a1fea02bd6ea1b3  .gitignore
cad48c45afbe36a6a73664049f912ce20c44a7192cf31827c552b15b36500372  AXIOMS.txt
c9022ab9a767e7c22eb2fe92d19910a5cd2f774f2e3d47fb7cf0febac3efc76b  Challenge.lean
acf9d7c5f2b399cb76d7430844ebc010ff7ad00aca88ddf08e7db827245d614e  Challenge/Defs.lean
44cc704dcf6d50cd791532c35e598e7c4479308a6a3ed7fae0474d176457564d  Challenge/DefsC3a.lean
338b726100789e13587bddfe579423afd9a39ca743b99382713830a579b22502  Challenge/DefsC3b.lean
314f07cc5891b8ff738f1a183e1b5d9bd22cdc4c1a7d413ed9da4e43ca450272  README.md
7b7af7a3f68506076baa6ee1bba92e5827eb75d9e970843e9795d5f79ae8d36f  RobustGap/Analysis.lean
3a83ff6cf90a98be65c3b2be0759d1204bf734402d6f5dda1cce26535b68b3d1  RobustGap/Audit.lean
ebdfabed0257161012b0673234a6259cd3c0146124a3518a5a0c24a91d5256ab  RobustGap/AuditC3a.lean
fdc88381ee1849848d70195f95a21ba0dfa477c7cd50ae72725c96f1800453c1  RobustGap/AuditC3b.lean
3c8d61de35081800e4a797fdcf91426cf044231370a7cf6a94682d960cad5b5b  RobustGap/C1.lean
075ca9e2710c75926ad42622e34abb4f5a3b62f782c72c34b2300dc0608fb06a  RobustGap/C2.lean
6fd53b6db0d2b02a860fff2a509b011c9bd22ada9acb2d74042aac0afd2649ca  RobustGap/C3a.lean
1d33ea23623888ce96f9482455fd694d7cc1d38c76a67bfbf467feec9b1eba0e  RobustGap/C3b.lean
3770e85e8e48c9c5070bfe80d34d130d1680f4e6779159322494784614e0d914  RobustGap/Comp.lean
acf9d7c5f2b399cb76d7430844ebc010ff7ad00aca88ddf08e7db827245d614e  RobustGap/Defs.lean
4ca8a844839885f7301b35e33ad09190377d5e522798af2b4d41e25f1ae0cde4  RobustGap/DefsC3a.lean
7d3b85c8efa173164ddc6f1380e8c38d90ccb0bc538c4792173216715677646c  RobustGap/DefsC3b.lean
88c974b1c3de2391f5a0f6ecabd3366b8bfd11a176c1dd04996802f4e28827b9  RobustGap/Diag.lean
deb15c5c2bc6978eb54e58a2a8c69269e7af008608fe4ce65341c95da3b6067b  RobustGap/FiniteControl.lean
3b895cf0623fb269b3c5dfaa9eb46510f690dd1dfa4f7f2837c29588898d6918  RobustGap/MemTest.lean
7cce9c4f84590ac5c19f041672fad8150e2bc60103ba2f810703c2e239206339  RobustGap/Membership.lean
c31020de36f5ee104c1f1311c788abea1dac11e4351136d898511eb1f5dfab14  RobustGap/RegMachine.lean
27ebc54c3a5168400853213024405c9999ed628d02a3945c5310a69057c9c342  RobustGap/Solution.lean
00a00403c39d1355b33d483af0a21980ffdf650dfa012c2ea8e9c36c04e1f65d  RobustGap/TwoCounter.lean
9c01054057602dc4768803b1ba19c963cb1a2fe737fd43a76aa63871bf301c6e  RobustGap/Universal.lean
7e61295e75d7dbdafdde4bea5277f015eace6c690930ec5b2371f580d4463d92  RobustGap/Witness.lean
992540ef71c4a7e90548f9bf87116e3ed9c6b59566d4579ce17a9a7ee96a0c34  STATEMENT-MISMATCHES.md
1f2ef1a72d3dbe2fdf39261c797f07cc8995ea3fd8a119da70f03fdd9eae1330  comparator.json
11b02bab06a315566868ae1912f6713b3be71e592eeb26c40ebfb1064331fd6f  lake-manifest.json
ef6c22ecc891bf42e44b219040398408a7ae2db68684b42a16499632c2755b6e  lakefile.lean
ca5f1f601d34c49079e38d7e7041eb0f2a9c227fbc1df0f404820069a052330c  lean-toolchain
f188a0836f0a96c94bc4d30f0d4c1f8f4d332bf0beac1a5014debf072f157031  scripts/audit.sh
a82e8674a77120fe53cb8cba15e5456acb8c04de9b85c6a02bc96234bf215ff8  scripts/compare_exports.py
1737cca6385269f130cb7ce45e1aaafdafce14aae388b264a30f3c85fdb8b4b4  scripts/gen_challenge.py
ad5876fd6764a2a959ff75081633f101874370e25929375a8ca35b041daf2677  scripts/targets.txt
```
