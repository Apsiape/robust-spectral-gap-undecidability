# Verification receipt

This run covers the revised open-square core, including the exact scaled-seed encoding, the uniform norm bound, and the headline that discharges both properties. The 43 target names are in `scripts/targets.txt`. The README lists the microscopic verifier and its finite-board correctness under “Not formalized.”

**Run.** December 10, 2026, 13:09–13:13 PST. Lean v4.35.0, commit `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`. Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. The pinned manifest SHA-256 is `11b02bab06a315566868ae1912f6713b3be71e592eeb26c40ebfb1064331fd6f`.

| Check | Exit | Result |
|---|---:|---|
| `lake build` | 0 | PASS, 2,788 jobs. Lake issued its module-system notes for imports from Mathlib. |
| `python3 -I -B scripts/gen_challenge.py --check` | 0 | PASS. The challenge, configuration, target list, and audit match the proof statements. |
| `lake build Challenge` | 0 | PASS, 2,768 jobs and 43 intentional stub warnings. |
| `lake comparator --config comparator.json` | 0 | PASS. Lean and nanoda accepted the solution, and the comparator printed “Your solution is okay!” |
| `AUDIT_BWRAP=<bwrap> bash scripts/audit.sh` | 0 | PASS. Axiom audit, sandboxed exports, structural signature comparison, and independent Lean and nanoda replays. |

The build and audit used `LEAN_NUM_THREADS=1` and `-j1 -M6144` for project elaboration. The standalone Lean checker printed “Lean default kernel accepts the solution.” Standalone nanoda exited 0 with unpermitted axioms configured as hard errors. Both standalone kernels replayed the same export. The comparator also ran both kernels and reported acceptance from each.

| Export | Bytes | SHA-256 |
|---|---:|---|
| Challenge | 164,807,442 | `8b97ccf7abf3beadd35c5cc49a5617d217790f5ea85a712965a1029c6d207724` |
| Solution | 230,044,388 | `e744f7f07b99c196a048d10ce81398ffcbe08847c122a033e3298109fd5b5220` |

The independent comparison matched 43 target signatures and 31,543 non-target Challenge declarations. The solution export has only `propext`, `Classical.choice` and `Quot.sound` as axioms. Of the 43 target reports, 39 list all three, three list `propext` and `Quot.sound`, and one lists `propext` alone. The reports are in `AXIOMS.txt`. The placeholders are the 43 stubs in `Challenge.lean`, outside the default library.

The manuscript locators in the bundled comments use the numbering of the accompanying manuscript. The receipt records the run before those locator edits.
