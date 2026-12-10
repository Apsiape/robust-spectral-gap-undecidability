"""Generate (or check) the Challenge files, scripts/targets.txt and comparator.json from the definitions.

Rule: every definition module `RobustGap/<M>.lean` (M = Defs, DefsC3a, DefsC3b) gets a mirrored copy
`Challenge/<M>.lean` in which the one `import RobustGap.<X>` of a definition module becomes
`import Challenge.<X>`; nothing else changes. Auxiliary proof lemmas are named per module
(`<decl>._proof_<i>`, e.g. the `Nat.AtLeastTwo 2` proof inside a real numeral `2`), so mirroring the
modules one for one makes every Challenge declaration elaborate exactly as in the Solution.
* Challenge/Defs.lean    = RobustGap/Defs.lean (byte-identical; it imports Mathlib only);
* Challenge/DefsC3a.lean = RobustGap/DefsC3a.lean with `import RobustGap.Defs` replaced by
  `import Challenge.Defs`;
* Challenge/DefsC3b.lean = RobustGap/DefsC3b.lean with `import RobustGap.DefsC3a` replaced by
  `import Challenge.DefsC3a`;
* Challenge.lean = `import Challenge.DefsC3b` and one `theorem <name> : <Statement> := sorry` stub per
  comparator target (imports and stubs only).
All Challenge modules import Mathlib only (and each other).

usage (from the lean/ folder):
  python3 -I -B scripts/gen_challenge.py           write the generated files
  python3 -I -B scripts/gen_challenge.py --check   only compare; exit 1 if any file differs
"""
import json
import os
import sys

TARGETS = [
    # RobustGap.Defs: fidelity, Proposition 11.1 (C1), the inseparability step (C2), non-vacuity
    ("tableNormIsOperatorNorm", "TableNormIsOperatorNorm"),
    ("eigsAreEigenvalues", "EigsAreEigenvalues"),
    ("promisesDisjoint", "PromisesDisjoint"),
    ("propUniform", "PropUniform"),
    ("propUniform_a", "PropUniform_a"),
    ("propUniform_b", "PropUniform_b"),
    ("inseparabilityVia", "InseparabilityVia"),
    ("inseparabilityThmA", "InseparabilityThmA"),
    ("seedsInterfaceSatisfiable", "SeedsInterfaceSatisfiable"),
    # RobustGap.DefsC3a: Section 9.1 (C3a)
    ("normLtIffPosDef", "NormLtIffPosDef"),
    ("sylvesterCriterion", "SylvesterCriterion"),
    ("strictMembershipByMinors", "StrictMembershipByMinors"),
    ("strictMembershipDecidable", "StrictMembershipDecidable"),
    ("paperListClauses", "PaperListClauses"),
    ("paperListEffective", "PaperListEffective"),
    ("inseparabilityVia'", "InseparabilityVia'"),
    ("inseparabilityThmA'", "InseparabilityThmA'"),
    ("seedsInterfaceSatisfiable'", "SeedsInterfaceSatisfiable'"),
    # RobustGap.DefsC3b: the interpreter of Lemma 3.1 and Section 9.2 (C3b)
    ("paperSeedPrime", "PaperSeedPrime"),
    ("twoCounterSimulates", "TwoCounterSimulates"),
    ("twoCounterFiniteControl", "TwoCounterFiniteControl"),
    ("preludeComputesKI", "PreludeComputesKI"),
    ("registerUniversal", "RegisterUniversal"),
    ("paperInterpreterRuns", "PaperInterpreterRuns"),
    ("inseparabilityThmA''", "InseparabilityThmA''"),
    ("seedsInterfaceSatisfiable''", "SeedsInterfaceSatisfiable''"),
]

# (definition module, the one import to rename, or None)
MIRRORS = [
    ("Defs", None),
    ("DefsC3a", ("import RobustGap.Defs\n", "import Challenge.Defs\n")),
    ("DefsC3b", ("import RobustGap.DefsC3a\n", "import Challenge.DefsC3a\n")),
]

HEADER = """import Challenge.DefsC3b

/-!
# Lean core for the robust spectral-gap paper: challenge (comparator format)

The definitions and statements are in `Challenge.Defs`, `Challenge.DefsC3a` and `Challenge.DefsC3b`,
copies of `RobustGap.Defs`, `RobustGap.DefsC3a` and `RobustGap.DefsC3b` (only their imports of each
other are renamed). This file holds one `sorry` stub per comparator target.
-/

namespace RobustGap

"""

TAIL = "\nend RobustGap\n"


def generated(base):
    """Return {relative path: bytes} of every generated file."""
    out = {}
    for mod, rewrite in MIRRORS:
        src = open(os.path.join(base, "RobustGap", mod + ".lean"), "rb").read()
        if rewrite is not None:
            old, new = rewrite[0].encode("utf-8"), rewrite[1].encode("utf-8")
            assert src.count(old) == 1, (mod, "expected exactly one import to rename")
            src = src.replace(old, new, 1)
        assert b"import RobustGap." not in src, (mod, "a RobustGap import is left")
        out[os.path.join("Challenge", mod + ".lean")] = src
    stubs = "".join(f"theorem {n} : {s} := sorry\n" for n, s in TARGETS)
    out["Challenge.lean"] = (HEADER + stubs + TAIL).encode("utf-8")
    out[os.path.join("scripts", "targets.txt")] = "".join(f"RobustGap.{n}\n" for n, _ in TARGETS).encode("utf-8")
    comparator = {
        "challenge_module": "Challenge",
        "solution_module": "RobustGap.Solution",
        "theorem_names": [f"RobustGap.{n}" for n, _ in TARGETS],
        "permitted_axioms": ["propext", "Quot.sound", "Classical.choice"],
        "external_kernels": {"nanoda": ["nanoda_bin"]},
    }
    out["comparator.json"] = (json.dumps(comparator, indent=2) + "\n").encode("utf-8")
    return out


def main():
    base = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
    check = "--check" in sys.argv[1:]
    differ = []
    for rel, data in generated(base).items():
        path = os.path.join(base, rel)
        if check:
            try:
                same = open(path, "rb").read() == data
            except OSError:
                same = False
            print(("same    " if same else "DIFFERS ") + rel.replace(os.sep, "/"))
            if not same:
                differ.append(rel)
        else:
            with open(path, "wb") as f:
                f.write(data)
            print("wrote   " + rel.replace(os.sep, "/"))
    print(f"targets: {len(TARGETS)}")
    if check:
        print("CHECK FAIL" if differ else "CHECK PASS: the Challenge files, targets and comparator config are generated")
        sys.exit(1 if differ else 0)


if __name__ == "__main__":
    main()
