import RobustGap.Solution

/-! Axiom audit and statement check of the Section 9.1 targets (C3a): each `example` re-checks that
the proved theorem has exactly the Challenge statement as its type; `#print axioms` lists the axioms
of every target declared in `RobustGap.DefsC3a`. The targets of `RobustGap.Defs` are audited in
`RobustGap.Audit`. -/

namespace RobustGap

example : NormLtIffPosDef := normLtIffPosDef
example : SylvesterCriterion := sylvesterCriterion
example : StrictMembershipByMinors := strictMembershipByMinors
example : StrictMembershipDecidable := strictMembershipDecidable
example : PaperListClauses := paperListClauses
example : PaperListEffective := paperListEffective
example : InseparabilityVia' := inseparabilityVia'
example : InseparabilityThmA' := inseparabilityThmA'
example : SeedsInterfaceSatisfiable' := seedsInterfaceSatisfiable'

#print axioms normLtIffPosDef
#print axioms sylvesterCriterion
#print axioms strictMembershipByMinors
#print axioms strictMembershipDecidable
#print axioms paperListClauses
#print axioms paperListEffective
#print axioms inseparabilityVia'
#print axioms inseparabilityThmA'
#print axioms seedsInterfaceSatisfiable'

end RobustGap
