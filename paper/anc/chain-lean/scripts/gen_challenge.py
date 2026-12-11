#!/usr/bin/env python3
"""Generate statement wrappers and the audit target list."""
import argparse
import json
import re
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
TARGETS = {
    "Finite": (
        "vertexCover", "disabilityCover", "eighteenGroups", "eighteenContraction",
        "checkSlot", "processingSlot", "slotRestoresPorts", "alignmentClean",
        "blockIdentity", "padField", "determinantBound", "wordWidthBound", "localDimension_value",
    ),
    "Budgets": ("historyBudget", "instructionBudget", "volumeBudgetBound"),
    "Expressions": ("divRemLoop_correct", "expressionLowering"),
    "SizeBounds": ("blockFits", "wordFits", "nextWidth", "period_primrec"),
    "WordVM": (
        "leftLoop_correct", "rightLoop_correct", "multiplyLoop_correct",
        "quotientLoop_invariant", "comparisonBit",
        "literalROM_size", "literalROM_wellFormed", "step_preserves_reserved", "run_add",
    ),
    "RegisterFile": ("fileStep_agrees", "runFile_agrees"),
    "CompilerExecution": (
        "compilerFetch_agrees", "compilerLookup_agrees", "compilerStep_agrees",
        "compilerRun_agrees", "compilerQuery_agrees",
    ),
    "CheckedSource": ("sourceImage_agrees",),
    "SourceSemantics": ("ruleQuery_agrees",),
    "LevelOneSource": ("simulatorQuery_agrees_source", "levelOne_move_checks_iff_source"),
    "LevelOneExamples": ("levelOneIntegerExamples",),
    "SlotActions": (
        "slotGate_involutive", "gateAtSlot_preservesPass", "actData_involutive",
        "actHadamard_fiber", "parkSwap_involutive",
    ),
    "SourceMoves": (
        "withGuard_reverses", "enter_reverses", "chooserEven_reverses", "chooserOdd_reverses",
        "acquisitionStart", "exit_reverses", "birth_reverses", "acquisitionGroup", "acquire_reverses",
        "oddTurn_reverses", "evenTurn_reverses", "sweepLeft_reverses", "sweepRight_reverses",
    ),
    "CompilerShift": ("shiftBlock_executes", "shiftFragment_executes", "shiftFragment_state"),
    "PackedLayout": (
        "fieldGet_bits", "fieldEncode_bound", "fieldDecode_encode", "fieldEncode_decode",
        "packedColumn_roundTrip", "packedSite_roundTrip", "splicePackedWindow_bound",
        "fieldGet_writeHeadPair_disjoint", "packedDescriptor_wordRange",
    ),
    "DescriptorEncoding": ("moveWord_reads", "packedMatching_of_decoded"),
    "LevelOneClassChecks": ("levelOneMoveChecks_of_classes", "levelOneMoveChecks_iff_classes"),
    "CompilerGet": ("getFragment_executes",),
    "CheckedGet": ("getFragment_checked",),
    "SourceEvaluation": ("evaluateProgram_fuel_mono", "evaluateSourceGet"),
    "GetterCorrespondence": ("sourceGet_executes",),
    "WordRange": ("query_wordRange",),
    "IntegerOverflow": (
        "overflow_source_result", "overflow_word_bound", "overflow_outside_packed",
        "integer_correspondence_unrestricted_false",
    ),
    "RawHeadline": (
        "scaledSeed_hermitian_of_raw", "canonicalSeed_eq_scaledSeed_of_move_checks",
        "inseparabilityFromRawTable",
    ),
    "CheckedCompilerImage": ("shiftSites_checked",),
    "Selector": ("clearingRightLine", "determinantExponent", "selectorGap"),
    "LocalAlgebra": ("factorCommutes", "factorCommutesWord", "padWrongSites", "padShift"),
    "Machine": ("boundedHalt_eventually",),
    "Numbering": ("decodePrefix", "digitList_reads", "assemble_reads", "assemble_primrec"),
    "Simulation": ("numericSimulation", "blankProgram_accepts"),
    "Undecidable": ("haltingUndecidable",),
    "Affine": ("coefficients_realize",),
    "WindowEncoding": ("pack_digit", "pack_install"),
    "HeadPair": ("headPairAmplitude_symmetric", "read_writeHeadPair", "write_writeHeadPair"),
    "PackedMatching": ("packedOffEntry_symmetric",),
    "QueryLifting": ("queryEntry_symmetric_from_matching", "rawTable_hermitian_from_move_checks"),
    "RendererSymmetry": ("lineEntry_symmetric", "padEntry_symmetric", "unitEntry_symmetric",
        "pairEntry_symmetric", "rawTable_hermitian_from_queries",
        "queryEntry_symmetric_of_frame", "rawEntry_symmetric_of_frame", "install_eq_iff_pack_eq"),
    "SeedBounds": ("rawEntry_bound", "scaledSeed_norm"),
    "SeedEncoding": (
        "weights_fraction", "seedCoordinates_realize", "seedCoordinates_primrec",
        "canonicalSeed_hermitian", "canonicalSeed_norm",
    ),
    "Radii": ("radiusPrecision_computable", "radiusMargin"),
    "Reduction": (
        "computableCountershift", "decode_checked", "familyExact", "familyBound",
        "noSeparatorOfReduction", "indexReduction", "openChainInseparability",
    ),
    "SpectralInputs": ("seedSpectraOfInputs",),
    "Theorem": ("chainInputsSatisfiable", "inseparabilityFromLocalTable"),
}


DIRECT = {
    "historyBudget": "exact ChainGap.historyBudget n",
    "instructionBudget": "exact ChainGap.instructionBudget n",
    "slotRestoresPorts": "exact ChainGap.slotRestoresPorts left middle right gate x",
    "alignmentClean": "exact ChainGap.alignmentClean partner hinv x side",
    "getFragment_executes": "exact ChainGap.WordVM.getFragment_executes W fragment r hzero input offset width",
    "sourceGet_executes": "exact ChainGap.WordVM.Source.sourceGet_executes W r zero input offset width",
    "inseparabilityFromRawTable":
        "exact ChainGap.inseparabilityFromRawTable e C majorant effective frame reference matching spectral",
    "inseparabilityFromLocalTable":
        "exact ChainGap.inseparabilityFromLocalTable e C majorant effective frame reference spectral",
}


def declaration(source, name):
    match = re.search(
        rf"^theorem {re.escape(name)}(?=[\s{{(])(.+?) :=(?= (?:by|rfl)\b|\n)",
        source, re.MULTILINE | re.DOTALL,
    )
    if match is None:
        raise ValueError(f"Missing statement for {name}")
    return "theorem " + name + match[1]


def generated():
    common = [f"import ChainGap.{name}" for name in TARGETS]
    common.extend([
        "",
        "/-! Generated statement wrappers. Run scripts/gen_challenge.py to regenerate. -/",
        "namespace ChainGap.Audited",
        "open ChainGap ChainGap.WordVM ChainGap.WordVM.CompilerIR RobustGap StateTransition",
        "open ChainGap.WordVM.Source (lowerImage frames pieces ruleQuery levelOneExampleClaims evaluate evaluateProgram overflowingLabel)",
        "open ChainGap.SourceMoves",
        "open scoped Matrix.Norms.L2Operator Kronecker",
        "noncomputable section",
        "variable {q D : ℕ} {ι : ℕ → Type} [∀ L, Fintype (ι L)] [∀ L, DecidableEq (ι L)]",
        "variable {α β J : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]",
        "",
    ])
    solution = common.copy()
    challenge = common.copy()
    qualified = []
    for module, targets in TARGETS.items():
        source = (ROOT / "ChainGap" / f"{module}.lean").read_text(encoding="utf-8")
        for name in targets:
            statement = declaration(source, name)
            proof_ns = "ChainGap"
            if module in {"WordVM", "Expressions", "RegisterFile", "CompilerExecution", "CompilerShift", "CompilerGet", "CheckedGet", "WordRange"}:
                proof_ns = "ChainGap.WordVM"
            elif module == "CheckedCompilerImage":
                proof_ns = "ChainGap.WordVM.CompilerIR"
            elif module in {"CheckedSource", "SourceSemantics", "LevelOneExamples", "SourceEvaluation", "GetterCorrespondence", "IntegerOverflow"}:
                proof_ns = "ChainGap.WordVM.Source"
            elif module in {"SourceMoves", "SlotActions"}:
                proof_ns = "ChainGap.SourceMoves"
            proof = DIRECT.get(name, f"apply {proof_ns}.{name} <;> assumption")
            solution.extend([f"{statement} := by {proof}", ""])
            challenge.extend([f"{statement} := by sorry", ""])
            qualified.append(f"ChainGap.Audited.{name}")
    for file in (solution, challenge):
        file.extend(["end", "end ChainGap.Audited", ""])
    return {
        "ChainGap/Solution.lean": "\n".join(solution),
        "Challenge.lean": "\n".join(challenge),
        "ChainGap/Audit.lean": "import ChainGap.Solution\n\n" +
            "".join(f"#print axioms {name}\n" for name in qualified),
        "scripts/targets.txt": "\n".join(qualified) + "\n",
        "comparator.json": json.dumps({
            "challenge_module": "Challenge",
            "solution_module": "ChainGap.Solution",
            "theorem_names": qualified,
            "permitted_axioms": ["propext", "Quot.sound", "Classical.choice"],
            "external_kernels": {"nanoda": ["nanoda_bin"]},
        }, indent=2) + "\n",
    }


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    for path, text in generated().items():
        file = ROOT / path
        if args.check:
            if file.read_text(encoding="utf-8") != text:
                raise SystemExit(f"CHECK FAIL: {path} is out of date")
        else:
            file.write_text(text, encoding="utf-8", newline="\n")
    if args.check:
        print("CHECK PASS: the comparator statements, configuration, targets and audit are current")


if __name__ == "__main__":
    main()
