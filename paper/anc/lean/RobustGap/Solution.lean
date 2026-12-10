import RobustGap.Analysis
import RobustGap.C1
import RobustGap.C2
import RobustGap.Witness
import RobustGap.C3a
import RobustGap.C3b
import RobustGap.FiniteControl

/-!
# Lean core for the robust spectral-gap paper: solution

Every theorem named in `Challenge.lean` is proved here (from the proof files), in namespace
`RobustGap`, with exactly the Challenge statement as its type.

* Fidelity: `tableNormIsOperatorNorm`, `eigsAreEigenvalues`, `promisesDisjoint`.
* C1, Proposition 11.1: `propUniform` (main statement), `propUniform_a`, `propUniform_b`.
* C2, the inseparability step of Theorem A, CONDITIONAL on Theorem 2.1 (`SeedsTheorem`), on
  `InterpreterSpec` and on `EffectiveIndex` (named hypotheses): `inseparabilityVia` (any volume
  procedure), `inseparabilityThmA` (the open-cube volume map of equation (2.1)).
* Non-vacuity of the conditional theorem: `seedsInterfaceSatisfiable`.
* C3a, Section 9.1: `normLtIffPosDef`, `sylvesterCriterion`,
  `strictMembershipByMinors`, `strictMembershipDecidable`, `paperListClauses`,
  `paperListEffective`; the inseparability step with `EffectiveIndex` discharged for the paper's
  list, CONDITIONAL only on `SeedsTheorem` and `InterpreterSpec`: `inseparabilityVia'`,
  `inseparabilityThmA'`; non-vacuity of the new hypothesis set: `seedsInterfaceSatisfiable'`.
* C3b, the interpreter of Lemma 3.1 and Section 9.2: `paperSeedPrime`,
  `twoCounterSimulates`, `twoCounterFiniteControl`, `preludeComputesKI`, `registerUniversal`,
  `paperInterpreterRuns`; the inseparability step with the paper's list, seed and machine pinned,
  CONDITIONAL only on `SeedsTheorem`: `inseparabilityThmA''`; non-vacuity:
  `seedsInterfaceSatisfiable''`.
-/

open scoped Matrix.Norms.L2Operator

namespace RobustGap

theorem tableNormIsOperatorNorm : TableNormIsOperatorNorm := fun _ _ _ A => Matrix.cstar_norm_def A

theorem eigsAreEigenvalues : EigsAreEigenvalues := by
  intro ι _ _ A hA
  exact eigs_eq_eigenvalues A hA

theorem promisesDisjoint : PromisesDisjoint := by
  intro ι _ _ H hg
  exact promises_disjoint H hg

theorem propUniform : PropUniform := propUniform_proof

theorem propUniform_a : PropUniform_a := propUniform_a_proof

theorem propUniform_b : PropUniform_b := propUniform_b_proof

theorem inseparabilityVia : InseparabilityVia := inseparabilityVia_proof

theorem inseparabilityThmA : InseparabilityThmA := inseparabilityThmA_proof

theorem seedsInterfaceSatisfiable : SeedsInterfaceSatisfiable := seedsInterfaceSatisfiable_proof

theorem normLtIffPosDef : NormLtIffPosDef := fun _ _ _ _ _ hX ht => norm_lt_iff_posDef hX ht

theorem sylvesterCriterion : SylvesterCriterion := posDef_iff_leadingMinors

theorem strictMembershipByMinors : StrictMembershipByMinors := strictMembershipByMinors_proof

theorem strictMembershipDecidable : StrictMembershipDecidable := strictMembershipDecidable_proof

theorem paperListClauses : PaperListClauses := paperListClauses_proof

theorem paperListEffective : PaperListEffective := paperListEffective_proof

theorem inseparabilityVia' : InseparabilityVia' := inseparabilityVia'_proof

theorem inseparabilityThmA' : InseparabilityThmA' := inseparabilityThmA'_proof

theorem seedsInterfaceSatisfiable' : SeedsInterfaceSatisfiable' := seedsInterfaceSatisfiable'_proof

theorem paperSeedPrime : PaperSeedPrime := paperSeedPrime_proof

theorem twoCounterSimulates : TwoCounterSimulates := twoCounterSimulates_proof

theorem twoCounterFiniteControl : TwoCounterFiniteControl := twoCounterFiniteControl_proof

theorem preludeComputesKI : PreludeComputesKI := preludeComputesKI_proof

theorem registerUniversal : RegisterUniversal := registerUniversal_proof

theorem paperInterpreterRuns : PaperInterpreterRuns := paperInterpreterRuns_proof

theorem inseparabilityThmA'' : InseparabilityThmA'' := inseparabilityThmA''_proof

theorem seedsInterfaceSatisfiable'' : SeedsInterfaceSatisfiable'' :=
  seedsInterfaceSatisfiable''_proof

end RobustGap
