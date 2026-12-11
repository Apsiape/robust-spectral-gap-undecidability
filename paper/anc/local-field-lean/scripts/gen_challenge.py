#!/usr/bin/env python3
"""Generate the comparator stubs, proof aliases and axiom target list."""

import argparse
import json
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parent.parent
TARGETS = {
    "Fields": ["anchoredVolume_constant"],
    "Moving": ["movingInput"],
    "Queries": ["computable_cell", "cell_brackets", "approxRoot_error"],
    "Material": ["physicalRescale", "paperCap_eq", "paperRadius_positive", "paperRadius_dyadic"],
    "Readout": ["computable_lagrangeWeight", "computable_of_separator"],
    "Interpolation": ["lagrangeWeight_eq_basis", "lagrangeRemainder_affine"],
    "Contour": ["lagrangeRemainder_of_holomorphic"],
    "Decoder": ["decodedBits", "blankCodeHalts_undecidable", "cleanValue_noncomputable"],
    "StationMachine": ["tapeHead_cons", "tapeTail_cons", "romStep_grows", "boundedRom_sound",
                       "boundedRom_eventually", "stationTriple_progression"],
    "StationROM": ["printer_capacity"],
    "StationArithmetic": ["unitMul_realizes", "unitDiv_realizes", "unitFloor_realizes"],
    "StationJob": ["jobDispatch_exact"],
    "StationPrinter": ["printerPrefix_realizes", "printerPrefix_fault"],
    "StationResidues": ["stationProjection_residues"],
    "StationCleanup": ["stationJob_realizes", "stationJob_sound", "stationJob_at_halt", "stationJob_eventually"],
    "DCharacter": ["dCharacter_kernel", "dBell_character", "dFusion_ranks"],
    "StationTermination": ["checkUnitRows_terminates", "unitMul_terminates", "unitDivision_terminates"],
    "StationBounds": ["threeProjection_hamming", "ordinaryTier_bound", "comparisonTier_bound",
                      "cascade_debits", "cascade_tier_bound"],
    "SourceTape": ["peelTapeCell_exact", "sourceFetch_exact", "sourceInstruction_exact", "sourceTapeHalts_iff"],
    "StationRegisters": ["registerNext_exact", "stationSeed_registerView", "registerAccepts_exact"],
    "SourceROM": ["printerROM_source"],
    "StationSelection": ["seedExponent_brackets", "recoverSeedIndex", "seedExponent_strictMono",
                         "leastExponent_spec", "leastExponent_le", "cursor_tier_bounds"],
    "StationSourceSelection": ["sourceSelection_reaches"],
    "StationSourceTape": ["sourceInterpreter_success"],
    "StationCorrespondence": ["stationROM_selection", "stationJob_selected_sound",
                              "stationJob_selected_eventually", "station_selected_at_capacity"],
    "BankSpecification": ["axes_inverse", "faultSite_recedes", "copyFace_locations", "comparison_no_fault_occupation"],
    "BankRowsGenerated": ["bankBindings_exact", "bankRouting_exact", "bank_targets_present"],
    "BankWalks": ["direct_realizes", "takeY_realizes", "transfer_walks_terminate", "projection_walks_terminate"],
    "BankProjectionWalks": ["plus_realizes", "minus_realizes", "plus_overflow", "minus_overflow", "seed_transfer"],
    "BankCounting": ["count_report", "move_report", "count_walks_terminate", "move_walks_terminate"],
    "BankTermination": ["bin_scan_terminates", "bin_walks_terminate", "routing_walks_terminate"],
    "StationJobTermination": ["job_prefix_roles_terminate", "station_job_walks_terminate", "station_full_walks_terminate", "station_walks_reach_drains"],
    "BankInstructions": ["bank_instructions_settle", "ideal_bank_data_settles"],
    "BankCompression": ["bin_prefix", "scan_first_change"],
    "PurePowerRouting": ["bin_mark_exact", "bin_report", "move_report_exact"],
    "BankSettling": ["stageExponent_increases", "column_strictMono", "no_mixed_front_progression", "job_columns_settle", "idealFront_exact", "front_points_settle", "moving_faults_absent"],
    "RearProjections": ["rear_column_injective", "rear_progression_exact"],
    "BankSeedRouting": ["count_bit_exact", "bin_sources_exact", "bin_contribution_exact", "bin_contribution_unique", "move_contribution_exact", "move_contribution_unique", "rear_list_exact", "rear_points_exact", "seed_contribution_exact", "seed_contribution_unique", "routed_seed_exact", "routed_seed_eventually", "routed_front_settles"],
    "BankParity": ["parity_single_source", "comparison_minimum"],
    "BankLocalData": ["seed_columns_settle", "local_guards_settle", "source_domains_settle", "routed_Y_settles", "routed_box_settles", "ideal_printer_local_settles"],
    "BankForest": ["terminal_component_exact", "rooted_functional_tree", "terminating_functional_acyclic",
        "terminal_component_tree", "terminal_tree_unique"],
    "BankComponents": ["routing_terminal_forest", "station_terminal_forest", "routing_walks_reach_drains"],
    "BankPointPlacement": ["finite_front_list_exact", "finite_front_points_exact",
                          "rear_point_placement", "front_point_placement"],
    "TapeCompiler": ["instructionAt_tape", "encode_instruction_roundtrip"],
    "TapeUniversality": ["physicalBlankHalts_reduction", "physicalBlankHalts_undecidable"],
    "EffectiveTable": ["rounded_error", "computable_material"],
    "DigitSeries": ["seriesCut_error"],
    "PhysicalReadout": ["printedFieldInseparability"],
    "Spectral": ["inseparabilityVia", "everyLocalField", "boundedComputableRobustFamily"],
    "Consistency": ["interfacesSatisfiable"],
}
PREFIX = """import LocalField.Consistency
import LocalField.Moving
import LocalField.PhysicalReadout
import LocalField.TapeCompiler
import LocalField.TapeUniversality
import LocalField.StationPrinter
import LocalField.StationCleanup
import LocalField.DCharacter
import LocalField.StationTermination
import LocalField.StationBounds
import LocalField.SourceTape
import LocalField.StationRegisters
import LocalField.SourceROM
import LocalField.StationSelection
import LocalField.StationCorrespondence

import LocalField.BankSpecification
import LocalField.BankRowsGenerated
import LocalField.BankWalks
import LocalField.BankProjectionWalks
import LocalField.BankCounting
import LocalField.BankTermination
import LocalField.StationJobTermination
import LocalField.BankInstructions
import LocalField.BankCompression
import LocalField.PurePowerRouting
import LocalField.BankSettling

import LocalField.RearProjections
import LocalField.BankSeedRouting
import LocalField.BankParity
import LocalField.BankLocalData

import LocalField.BankForest
import LocalField.BankComponents
import LocalField.BankPointPlacement

open scoped BigOperators Matrix.Norms.L2Operator
open RobustGap LocalField.StationSelection LocalField.StationSource LocalField.Lowering LocalField.Banks
open Polynomial
open LocalField.Lowering.Registers (code tapePC a b output)

namespace LocalField.Certified

noncomputable section
"""

def declaration(source, name):
    match = re.search(rf"^theorem {name}\b(.*?)\s* :=", source, re.M | re.S)
    if match is None:
        raise ValueError(f"missing theorem {name}")
    return f"theorem {name}{match[1]}"

DIRECT_PROOFS = {
    "axes_inverse": "LocalField.Banks.axes_inverse axes M h",
    "faultSite_recedes": "LocalField.Banks.faultSite_recedes bank M column p h",
    "copyFace_locations": "LocalField.Banks.copyFace_locations M column",
    "comparison_no_fault_occupation": "LocalField.Banks.comparison_no_fault_occupation j M column",
    "bankBindings_exact": "LocalField.Banks.bankBindings_exact b",
    "bankRouting_exact": "LocalField.Banks.bankRouting_exact g",
    "direct_realizes": "LocalField.Banks.direct_realizes M a",
    "takeY_realizes": "LocalField.Banks.takeY_realizes M a b",
    "plus_realizes": "LocalField.Banks.plus_realizes M a b j fit",
    "minus_realizes": "LocalField.Banks.minus_realizes M a b j fit",
    "seed_transfer": "LocalField.Banks.seed_transfer M power cap",
    "count_report": "LocalField.Banks.count_report M u hu cap",
    "move_report": "LocalField.Banks.move_report M u j hu cap",
    "count_walks_terminate": "LocalField.Banks.count_walks_terminate M s ha hb valid",
    "move_walks_terminate": "LocalField.Banks.move_walks_terminate M j s ha hb valid",
    "bin_scan_terminates": "LocalField.Banks.bin_scan_terminates M pc a b r ha hb lo hi valid",
    "bin_walks_terminate": "LocalField.Banks.bin_walks_terminate M s ha hb valid",
    "routing_walks_terminate": "LocalField.Banks.routing_walks_terminate graph M s nonstation ha hb valid",
    "job_prefix_roles_terminate": "LocalField.job_prefix_roles_terminate rom closed suffix M address a b r inside ha hb valid cleanup",
    "station_job_walks_terminate": "LocalField.station_job_walks_terminate variant M s ha hb valid",
    "station_full_walks_terminate": "LocalField.station_full_walks_terminate variant M s ha hb valid",
    "station_walks_reach_drains": "LocalField.station_walks_reach_drains variant M s ha hb valid vertex",
    "routing_walks_reach_drains": "LocalField.Banks.routing_walks_reach_drains graph M s nonstation ha hb valid vertex",
    "bank_targets_present": "LocalField.Banks.bank_targets_present g",
    "bank_instructions_settle": "LocalField.Banks.bank_instructions_settle bank role box hm hn",
    "ideal_bank_data_settles": "LocalField.Banks.ideal_bank_data_settles faults authorized n",
    "bin_prefix": "LocalField.Banks.bin_prefix M u i hu sat",
    "scan_first_change": "LocalField.Banks.scan_first_change M u target hu lower fit skip hit",
    "bin_mark_exact": "LocalField.Banks.bin_mark_exact M u hu",
    "bin_report": "LocalField.Banks.bin_report M i eligible",
    "move_report_exact": "LocalField.Banks.move_report_exact M i j eligible",
    "stageExponent_increases": "LocalField.Banks.stageExponent_increases i",
    "column_strictMono": "LocalField.Banks.column_strictMono j",
    "no_mixed_front_progression": "LocalField.Banks.no_mixed_front_progression i j k h",
    "job_columns_settle": "LocalField.Banks.job_columns_settle seedMark seeds n",
    "idealFront_exact": "LocalField.Banks.idealFront_exact x y",
    "front_points_settle": "LocalField.Banks.front_points_settle seedMark seeds n",
    "moving_faults_absent": "LocalField.Banks.moving_faults_absent bits authorized far b p inside",
    "rear_column_injective": "LocalField.Banks.rear_column_injective M j hi hk eq",
    "rear_progression_exact": "LocalField.Banks.rear_progression_exact M i j k hi hj hk eq",
    "count_bit_exact": "LocalField.Banks.count_bit_exact M u hu",
    "bin_sources_exact": "LocalField.Banks.bin_sources_exact M u",
    "bin_contribution_exact": "LocalField.Banks.bin_contribution_exact M u v",
    "bin_contribution_unique": "LocalField.Banks.bin_contribution_unique a b",
    "move_contribution_exact": "LocalField.Banks.move_contribution_exact M j v x",
    "move_contribution_unique": "LocalField.Banks.move_contribution_unique a b",
    "rear_list_exact": "LocalField.Banks.rear_list_exact M j x",
    "rear_points_exact": "LocalField.Banks.rear_points_exact M x y",
    "seed_contribution_exact": "LocalField.Banks.seed_contribution_exact M x y seed",
    "seed_contribution_unique": "LocalField.Banks.seed_contribution_unique left right",
    "routed_seed_exact": "LocalField.Banks.routed_seed_exact M seed",
    "routed_seed_eventually": "LocalField.Banks.routed_seed_eventually i hi",
    "routed_front_settles": "LocalField.Banks.routed_front_settles n",
    "parity_single_source": "LocalField.Banks.parity_single_source sources unique",
    "comparison_minimum": "LocalField.Banks.comparison_minimum project intended observed failed injective unique charge price",
    "seed_columns_settle": "LocalField.Banks.seed_columns_settle n",
    "local_guards_settle": "LocalField.Banks.local_guards_settle axes test j far far' inside",
    "source_domains_settle": "LocalField.Banks.source_domains_settle bank far far' inside",
    "routed_Y_settles": "LocalField.Banks.routed_Y_settles yes normal n",
    "routed_box_settles": "LocalField.Banks.routed_box_settles yes faults normal authFault n",
    "ideal_printer_local_settles": "LocalField.Banks.ideal_printer_local_settles n",
    "station_selected_at_capacity": "LocalField.station_selected_at_capacity i M hM halted",
    "transfer_walks_terminate": "LocalField.Banks.transfer_walks_terminate M s",
    "projection_walks_terminate": "LocalField.Banks.projection_walks_terminate M j s",
    "plus_overflow": "LocalField.Banks.plus_overflow M a b j inside outside",
    "minus_overflow": "LocalField.Banks.minus_overflow M a b j outside",
    "terminal_component_exact": "LocalField.Banks.terminal_component_exact stop x",
    "rooted_functional_tree": "LocalField.Banks.rooted_functional_tree step root stop reaches",
    "terminal_component_tree": "LocalField.Banks.terminal_component_tree step root stop",
    "terminating_functional_acyclic": "LocalField.Banks.terminating_functional_acyclic step terminates",
    "terminal_tree_unique": "LocalField.Banks.terminal_tree_unique step s termination",
    "routing_terminal_forest": "LocalField.Banks.routing_terminal_forest graph M s nonstation ha hb valid",
    "station_terminal_forest": "LocalField.Banks.station_terminal_forest variant M s ha hb valid",
    "finite_front_list_exact": "LocalField.Banks.finite_front_list_exact M j x",
    "finite_front_points_exact": "LocalField.Banks.finite_front_points_exact M x y",
    "rear_point_placement": "LocalField.Banks.rear_point_placement M observed failed charge price",
    "front_point_placement": "LocalField.Banks.front_point_placement M observed failed charge price",
    "sourceSelection_reaches": "LocalField.StationSource.sourceSelection_reaches i",
    "sourceInterpreter_success": "LocalField.StationSource.sourceInterpreter_success s fixed P",
    "stationROM_selection": "LocalField.stationROM_selection i P",
    "stationJob_selected_sound": "LocalField.stationJob_selected_sound i M col j hM run",
    "stationJob_selected_eventually": "LocalField.stationJob_selected_eventually i h",
    "printerROM_source": "LocalField.printerROM_source l P",
    "seedExponent_brackets": "LocalField.StationSelection.seedExponent_brackets i hi",
    "recoverSeedIndex": "LocalField.StationSelection.recoverSeedIndex i j hi hj",
    "seedExponent_strictMono": "LocalField.StationSelection.seedExponent_strictMono",
    "leastExponent_spec": "LocalField.StationSelection.leastExponent_spec n lower",
    "leastExponent_le": "LocalField.StationSelection.leastExponent_le h",
    "cursor_tier_bounds": "LocalField.StationSelection.cursor_tier_bounds i",
    "registerNext_exact": "LocalField.registerNext_exact s hs",
    "stationSeed_registerView": "LocalField.stationSeed_registerView l",
    "registerAccepts_exact": "LocalField.registerAccepts_exact l",
    "stationJob_realizes":
        "LocalField.stationJob_realizes M l T ell variant e hM hT ready halt fit",
    "stationJob_eventually":
        "LocalField.stationJob_eventually l t run halt outT outEll hT he h5 h7",
    "stationJob_at_halt":
        "LocalField.stationJob_at_halt M l variant t hM run halt outT outEll hT he h5 h7",
}

def outputs():
    challenge, solution, names = [], [], []
    for module, targets in TARGETS.items():
        source = (ROOT / "LocalField" / f"{module}.lean").read_text(encoding="utf-8")
        for name in targets:
            sig = declaration(source, name)
            if name == "sourceInterpreter_success":
                sig = sig.replace("t ell", "t LocalField.Lowering.Registers.ell").replace(
                    "s ell", "s LocalField.Lowering.Registers.ell"
                )
            challenge.append(f"{sig} := by sorry")
            if name in DIRECT_PROOFS:
                solution.append(f"{sig} :=\n  {DIRECT_PROOFS[name]}")
            else:
                solution.append(f"{sig} := by\n  apply @LocalField.{name}\n  all_goals assumption")
            names.append(f"LocalField.Certified.{name}")
    audit = "import LocalField.Solution\n\n" + "".join(f"#print axioms {n}\n" for n in names)
    config = {
        "challenge_module": "Challenge",
        "solution_module": "LocalField.Solution",
        "theorem_names": names,
        "permitted_axioms": ["propext", "Quot.sound", "Classical.choice"],
        "external_kernels": {"nanoda": ["nanoda_bin"]},
    }
    footer = "\n\nend\n\nend LocalField.Certified\n"
    return {
        "Challenge.lean": PREFIX + "\n" + "\n\n".join(challenge) + footer,
        "LocalField/Solution.lean": PREFIX + "\n" + "\n\n".join(solution) + footer,
        "LocalField/Audit.lean": audit,
        "comparator.json": json.dumps(config, indent=2) + "\n",
        "scripts/targets.txt": "\n".join(names) + "\n",
    }

def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--check", action="store_true")
    check = parser.parse_args().check
    for relative, expected in outputs().items():
        path = ROOT / relative
        if check:
            if not path.exists() or path.read_bytes() != expected.encode("utf-8"):
                raise SystemExit(f"{relative} differs from the generated file")
        else:
            path.write_bytes(expected.encode("utf-8"))

if __name__ == "__main__":
    main()
