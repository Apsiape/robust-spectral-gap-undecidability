import Lake
open Lake DSL

package LocalField where
  moreLeanArgs := #["-j1", "-M6144"]

require mathlib from git "https://github.com/leanprover-community/mathlib4" @ "56a005855ea17e0b0958f73ec801ae140b0a1679"

lean_lib RobustGap

@[default_target]
lean_lib LocalField where
  globs := #[.submodules `LocalField]

/-- Comparator stubs are excluded from the default build. -/
lean_lib Challenge

