import ChainGap.QueryLifting
import ChainGap.SourceSemantics

namespace ChainGap

/-- The simulator query at a fitting window is the structured source's
word-level rule, with the paper's request numbering and fixed parameter. -/
theorem simulatorQuery_agrees_source (width colour column : ℕ) :
    simulatorQuery width colour column =
      WordVM.Source.ruleQuery 1 (3 + 100 * (width - 1) + colour) 0 column := by
  exact (WordVM.Source.ruleQuery_agrees 1 _ 0 column).symm

/-- The remaining matching problem can be stated against the structured
source semantics with no reference to the separate Python lowerer. -/
theorem levelOne_move_checks_iff_source :
    LevelOneMoveChecks ↔
      ∀ (u : Fin 4) (colour : Fin 7), colour.val < colourCount (u.val + 1) →
        PackedMatching (25 * 43024)
          (WordVM.Source.ruleQuery 1 (3 + 100 * (u.val + 1 - 1) + colour.val) 0)
          (· < simulatorDimension ^ (u.val + 1)) := by
  have same (width colour : ℕ) : simulatorQuery width colour =
      WordVM.Source.ruleQuery 1 (3 + 100 * (width - 1) + colour) 0 := by
    funext column
    exact simulatorQuery_agrees_source width colour column
  simp only [LevelOneMoveChecks, same]

end ChainGap
