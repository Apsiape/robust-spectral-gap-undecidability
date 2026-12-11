# Verification receipt for the shipped planar Lean core

This run certifies the planar Lean source shipped with *Spectral-gap undecidability is not fine-tuned* at `paper/anc/planar-lean/`. It covers the 43 named targets in `scripts/targets.txt`. The README describes the scope of the formalization and the computable-shift restriction.

## Run and pins

The build and acceptance checks ran December 10, 2026, from 17:24:09 to 17:29:08 PST in a fresh checkout. Lean was v4.35.0 at commit `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`, with Lake 5.0.0-src+eb6cafb. Mathlib was pinned at `56a005855ea17e0b0958f73ec801ae140b0a1679`. The dependency manifest hash was `11b02bab06a315566868ae1912f6713b3be71e592eeb26c40ebfb1064331fd6f`.

The fresh tree contained no project build outputs. Its dependency cache was copied with `cp -a --no-preserve=links --reflink=auto` and used as local Lake packages. The source and destination Mathlib root oleans had distinct inodes and link count 1. The run used `LEAN_NUM_THREADS=1` and `-j1 -M6144` for project elaboration. The independent audit used bubblewrap 0.9.0 for read-only, network-free exports.

## Acceptance

| Check | Exit | Result |
|---|---:|---|
| `lake build` | 0 | PASS. 2,788 jobs completed. |
| `python3 -I -B scripts/gen_challenge.py --check` | 0 | PASS. The generated statements, comparator configuration, target list, and audit match the source. |
| `lake build Challenge` | 0 | PASS. 2,768 jobs and 43 intentional stub warnings. |
| Axiom audit | 0 | PASS. All 43 targets passed the allow-list. The new report is byte-identical to the shipped `AXIOMS.txt`. |
| Independent structural comparison | 0 | PASS. Matched 43 target signatures and 31,543 non-target Challenge declarations. |
| Independent `leanchecker --from-export` replay | 0 | PASS. Lean's kernel accepted the solution export. |
| Independent nanoda replay | 0 | PASS. Nanoda accepted the same solution export with unpermitted axioms treated as hard errors. |
| `AUDIT_BWRAP=<bwrap> bash scripts/audit.sh` | 0 | PASS. The standalone audit completed all generation, axiom, export, comparison, and replay checks. |
| `lake comparator --config comparator.json` | 0 | PASS. Both kernels accepted the solution. The comparator reported “Your solution is okay!” |

The Solution export contains only `propext`, `Classical.choice` and `Quot.sound` as axioms. Of the 43 target reports, 39 list all three, three list `propext` and `Quot.sound`, and one lists `propext` alone. The independent export evidence is below.

| Export | Bytes | SHA-256 |
|---|---:|---|
| Challenge | 164,807,442 | `8b97ccf7abf3beadd35c5cc49a5617d217790f5ea85a712965a1029c6d207724` |
| Solution | 230,044,388 | `e744f7f07b99c196a048d10ce81398ffcbe08847c122a033e3298109fd5b5220` |

## Shipped source manifest

All 43 shipped files were copied byte for byte and verified before and after acceptance. The staged input manifest has SHA-256 `a579854ed20afffa1a2a6bb62f74e50ea6068fea087539130cc0bf15c717f440`. The only publication edits after acceptance were the README locator and title corrections and this receipt.

The following sorted SHA-256 manifest covers the 42 shipped files other than this self-referential receipt. It includes the refreshed README and the exact files used as build and audit inputs. SHA-256 of the manifest, including its final newline, is `822b818fa98bde29eedab7b58526a1729de167769dcc9e77a3ba9dd415e7ec92`.

```text
fde850d24186b6e99c8c0debd641fb3ab85198b109eb66f71a1fea02bd6ea1b3  .gitignore
3ff99b22b289774b61c0c35531f2cf7cf886a2fa47066334cedd9c44701258eb  AXIOMS.txt
2fe0730f415597bf6f4fb5f47a02c35f08c66a9c1f4f7c9e8072faed68743b44  Challenge.lean
ec04ae0e06bdb28a4880e44fe0b0d874ebb7078a7796a14f3ea95f08645fa79b  PlanarGap/Audit.lean
330c874fe2b4f5d23ad3fcc132465f98caccf435d27262ae7fa9647ea0e875d3  PlanarGap/Consistency.lean
e8267cedcf98ca0fde7acfccf82e719c6dbd015fabef82f8e990ab29ac75411a  PlanarGap/Controller.lean
5b6a12b10a108bfcb7a304abc248053116a38f2fd1d7fdde99eb611e88e16496  PlanarGap/Countershift.lean
5daac5c0ca753460cd0bb0db0319e18be42c3705dd01f2d90aad4c42f364d5ae  PlanarGap/Definitions.lean
d10640fd21afc984e6386040899b4702d6b12191c99e31c379ac715b5ad4a1c2  PlanarGap/Histogram.lean
83c6a2e754b6b6089d05641dddca48c6a4265dfb68056f007dfd34a6ab086f4d  PlanarGap/Layout.lean
acc987088dffb39b748bb85d5d6e5ca6c713e0230d8539ecdef405e3169e17d8  PlanarGap/Machine.lean
d42c0855d086b40bb68d528241a7a2075361d08bb50a32f1fca446d3e598ff29  PlanarGap/PhysicalSeed.lean
3a81fb072945e10daafba9f68feef478436d9d16b8f431f11469e11b31db0ad5  PlanarGap/Reduction.lean
e43049dd4fd2e01f68fae1b5da43ff876022a88e99e8f1c9bb261e77cf09cf43  PlanarGap/SeedEncoding.lean
d91867d91e58c85006684df16d42406f3d1e8b1855d603457bff0d2a00596930  PlanarGap/Selector.lean
668a338832a42ea01542be614e49f2118abb132233c6f9887ac5e40e63420b1d  PlanarGap/Solution.lean
69a4689b83a6cbf5e5434c826c098b4b32968d72d45d4ae294c3010ed7dffd45  PlanarGap/SpectralInputs.lean
8838708560065e34a002f206a8eddf8d58bd961bd63091b2698580b4bdd2f4d7  PlanarGap/Theorem.lean
0f65c7cd37e408924bec15da137eb7b74379fcd386311877dfaa3ec0f0de8e7e  README.md
7b7af7a3f68506076baa6ee1bba92e5827eb75d9e970843e9795d5f79ae8d36f  RobustGap/Analysis.lean
075ca9e2710c75926ad42622e34abb4f5a3b62f782c72c34b2300dc0608fb06a  RobustGap/C2.lean
6fd53b6db0d2b02a860fff2a509b011c9bd22ada9acb2d74042aac0afd2649ca  RobustGap/C3a.lean
3770e85e8e48c9c5070bfe80d34d130d1680f4e6779159322494784614e0d914  RobustGap/Comp.lean
acf9d7c5f2b399cb76d7430844ebc010ff7ad00aca88ddf08e7db827245d614e  RobustGap/Defs.lean
4ca8a844839885f7301b35e33ad09190377d5e522798af2b4d41e25f1ae0cde4  RobustGap/DefsC3a.lean
7d3b85c8efa173164ddc6f1380e8c38d90ccb0bc538c4792173216715677646c  RobustGap/DefsC3b.lean
88c974b1c3de2391f5a0f6ecabd3366b8bfd11a176c1dd04996802f4e28827b9  RobustGap/Diag.lean
3b895cf0623fb269b3c5dfaa9eb46510f690dd1dfa4f7f2837c29588898d6918  RobustGap/MemTest.lean
7cce9c4f84590ac5c19f041672fad8150e2bc60103ba2f810703c2e239206339  RobustGap/Membership.lean
c31020de36f5ee104c1f1311c788abea1dac11e4351136d898511eb1f5dfab14  RobustGap/RegMachine.lean
9c01054057602dc4768803b1ba19c963cb1a2fe737fd43a76aa63871bf301c6e  RobustGap/Universal.lean
7e61295e75d7dbdafdde4bea5277f015eace6c690930ec5b2371f580d4463d92  RobustGap/Witness.lean
3bf9010204d76381e3581b5401fb5ed4320fac2ebb2cd5e3fd747dafb2d55472  STATEMENT-MISMATCHES.md
6fef202add169d237b51a38d82a7ac530ade6aae32494099320027605d40e969  comparator.json
11b02bab06a315566868ae1912f6713b3be71e592eeb26c40ebfb1064331fd6f  lake-manifest.json
b476f6ccbda7295366a0be5e331541fc3552e8b7b3ca8b2e5f1e5b96b55981e1  lakefile.lean
ca5f1f601d34c49079e38d7e7041eb0f2a9c227fbc1df0f404820069a052330c  lean-toolchain
5dcfc9138c3d0d0898de301b333353f9c3df6990231bf2c1f33a00c5b83522d0  scripts/audit.sh
11a36f7032ba4a8af716fbdc9a8364e3a066e71c216f71fb2a97656e596901d6  scripts/check_axioms.py
a82e8674a77120fe53cb8cba15e5456acb8c04de9b85c6a02bc96234bf215ff8  scripts/compare_exports.py
487960721a226104567cc2d86ca682aabed55145b5cd27c4dd05e4dac8521861  scripts/gen_challenge.py
25afefb4d343481e4738a482b2e3e49f56a71d725c5982b5dca3fdabcb0a8f85  scripts/targets.txt
```
