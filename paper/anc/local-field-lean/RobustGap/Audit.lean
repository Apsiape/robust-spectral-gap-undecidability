import RobustGap.Solution

/-! Axiom audit and statement check: each `example` re-checks that the proved theorem has exactly
the Challenge statement as its type; `#print axioms` lists the axioms of every headline. -/

namespace RobustGap

example : TableNormIsOperatorNorm := tableNormIsOperatorNorm
example : EigsAreEigenvalues := eigsAreEigenvalues
example : PromisesDisjoint := promisesDisjoint
example : PropUniform := propUniform
example : PropUniform_a := propUniform_a
example : PropUniform_b := propUniform_b
example : InseparabilityVia := inseparabilityVia
example : InseparabilityThmA := inseparabilityThmA
example : SeedsInterfaceSatisfiable := seedsInterfaceSatisfiable

#print axioms tableNormIsOperatorNorm
#print axioms eigsAreEigenvalues
#print axioms promisesDisjoint
#print axioms propUniform
#print axioms propUniform_a
#print axioms propUniform_b
#print axioms inseparabilityVia
#print axioms inseparabilityThmA
#print axioms seedsInterfaceSatisfiable

end RobustGap
