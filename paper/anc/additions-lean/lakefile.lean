import Lake
open Lake DSL

package Additions where
  moreLeanArgs := #["-j1", "-M6144"]

require mathlib from git "https://github.com/leanprover-community/mathlib4" @ "56a005855ea17e0b0958f73ec801ae140b0a1679"

lean_lib RobustGap
lean_lib LocalField

@[default_target]
lean_lib Additions where
  globs := #[.submodules `Additions]

/-- Comparator stubs are excluded from the default build. -/
lean_lib Challenge

