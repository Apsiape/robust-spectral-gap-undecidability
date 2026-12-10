#!/usr/bin/env python3
"""Regenerate the challenge stubs and the audit list from the proof signatures."""

import argparse
import json
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parent.parent
TARGETS = {
    "Machine": (
        "interpreter_spec", "stoppedWithin_sound", "stoppedWithin_complete",
        "terminalAnswer_correct", "terminalAnswer_eventually", "haltingUndecidable",
    ),
    "Controller": ("register_selects", "register_answer", "threshold_primrec",
                   "selectorGapDen_primrec", "sizeParam_primrec"),
    "Layout": ("levelSide_step", "level_terminates", "address_in_macro", "answer_in_macro"),
    "Selector": ("selectorGap_eq", "selector_excess"),
    "Countershift": ("computableCountershift",),
    "Reduction": ("decode_checked", "familyExact", "familyBound", "noSeparatorOfReduction",
                  "indexReduction", "openSquareInseparability"),
    "Histogram": ("observationPeriod_polynomial", "histogramConsistency"),
    "PhysicalSeed": (
        "bareTable_hermitian", "bareTable_entryValue", "entryDenominator_pos",
        "seedDenominator_pos", "seedNumerators_le", "seedValue_eq_fraction",
        "bareSeed_norm_bound", "physicalScale_large", "scaledSeed_hermitian",
        "scaledSeed_norm_bound",
    ),
    "SeedEncoding": ("seedCoordinates_primrec", "seedCoordinates_realizes", "physicalSeed_verified"),
    "SpectralInputs": ("seedSpectraOfBandInputs",),
    "Consistency": ("namedInputsConsistent",),
    "Theorem": ("inseparabilityFromSpectralInputs", "inseparabilityFromLocalTable"),
}


def signature(source, name):
    pattern = rf"^theorem {re.escape(name)}(?=[\s{{(])(.+?) :=(?= by\b|\n)"
    match = re.search(pattern, source, re.MULTILINE | re.DOTALL)
    if match is None:
        raise ValueError(f"Missing theorem {name}")
    return f"theorem {name}{match[1]} := by sorry"


def generated_files():
    stubs = [
        "import PlanarGap.Definitions",
        "",
        "/-! Generated comparator statements. Run scripts/gen_challenge.py to regenerate. -/",
        "namespace PlanarGap",
        "open RobustGap Nat.Partrec.Code",
        "open scoped Matrix.Norms.L2Operator",
        "noncomputable section",
        "variable {q D : ℕ} {ι : ℕ → Type} [∀ L, Fintype (ι L)] [∀ L, DecidableEq (ι L)]",
        "",
    ]
    names = []
    for module, targets in TARGETS.items():
        source = (ROOT / "PlanarGap" / f"{module}.lean").read_text(encoding="utf-8")
        for name in targets:
            stubs.extend((signature(source, name), ""))
            names.append(f"PlanarGap.{name}")
    stubs.extend(("end", "end PlanarGap", ""))
    config = {
        "challenge_module": "Challenge",
        "solution_module": "PlanarGap.Solution",
        "theorem_names": names,
        "permitted_axioms": ["propext", "Quot.sound", "Classical.choice"],
        "external_kernels": {"nanoda": ["nanoda_bin"]},
    }
    imports = [f"import PlanarGap.{name}" for name in TARGETS]
    return {
        "Challenge.lean": "\n".join(stubs),
        "PlanarGap/Solution.lean": "\n".join(imports) + "\n",
        "PlanarGap/Audit.lean": "import PlanarGap.Solution\n\n" +
        "".join(f"#print axioms {name}\n" for name in names),
        "scripts/targets.txt": "\n".join(names) + "\n",
        "comparator.json": json.dumps(config, indent=2) + "\n",
    }


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    for path, content in generated_files().items():
        file = ROOT / path
        if args.check:
            if file.read_text(encoding="utf-8") != content:
                raise SystemExit(f"CHECK FAIL: {path} is out of date")
        else:
            file.write_text(content, encoding="utf-8", newline="\n")
    if args.check:
        print("CHECK PASS: the comparator statements, configuration, targets and audit are current")


if __name__ == "__main__":
    main()
