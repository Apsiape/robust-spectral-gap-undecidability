import Lake
open Lake DSL

-- Lean core for "Undecidability of the spectral gap survives every small translation-invariant
-- perturbation of the same range in three dimensions": the logic layer (Proposition 11.1 and the
-- inseparability step of Theorem A, conditional on Theorem 2.1) and the machine layer (the
-- interpreter of Lemma 3.1 and Section 9.2, unbounded). Mathlib is pinned by exact revision and
-- Lean by lean-toolchain. See README.md.

package RobustGap where
  -- one elaboration thread and a memory cap per Lean process
  moreLeanArgs := #["-j1", "-M6144"]

require mathlib from git "https://github.com/leanprover-community/mathlib4" @ "56a005855ea17e0b0958f73ec801ae140b0a1679"

/-- The finished, sorry-free development (the default target). -/
@[default_target]
lean_lib RobustGap where
  roots := #[`RobustGap.Defs, `RobustGap.Analysis, `RobustGap.C1, `RobustGap.Comp, `RobustGap.Diag, `RobustGap.C2,
    `RobustGap.Witness, `RobustGap.DefsC3a, `RobustGap.Membership, `RobustGap.MemTest, `RobustGap.C3a,
    `RobustGap.DefsC3b, `RobustGap.RegMachine, `RobustGap.TwoCounter, `RobustGap.FiniteControl,
    `RobustGap.Universal, `RobustGap.C3b, `RobustGap.Solution, `RobustGap.Audit, `RobustGap.AuditC3a, `RobustGap.AuditC3b]

/-- The comparator statement template (contains `sorry` by design; not a default target). -/
lean_lib Challenge where
  roots := #[`Challenge.Defs, `Challenge.DefsC3a, `Challenge.DefsC3b, `Challenge]
