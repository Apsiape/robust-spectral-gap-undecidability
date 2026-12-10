import Lake
open Lake DSL

package PlanarGap where
  moreLeanArgs := #["-j1", "-M6144"]

require mathlib from git "https://github.com/leanprover-community/mathlib4" @ "56a005855ea17e0b0958f73ec801ae140b0a1679"

lean_lib RobustGap where
  globs := #[.submodules `RobustGap]

@[default_target]
lean_lib PlanarGap where
  globs := #[.submodules `PlanarGap]

/-- Comparator stubs are outside the default library. -/
lean_lib Challenge
