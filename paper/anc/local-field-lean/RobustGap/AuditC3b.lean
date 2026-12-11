import RobustGap.Solution

/-!
# Audit of the interpreter targets (C3b)

Statement checks and axioms of the eight targets declared in `RobustGap.DefsC3b`.
-/

namespace RobustGap

example : PaperSeedPrime = IsPrimeExponentSeed paperSeed := rfl
example : PaperInterpreterRuns = InterpreterRuns paperHalts paperSeed := rfl
example : paperHalts = fun p => CMAccepts paperMachine (gotoRole paperInterp 0) p 0 := rfl
example : paperMachine = godelProg paperInterp regPrime paperClock := rfl
example : paperInterp = seqP kiPrelude paperCore := rfl
example : paperSeed 1 2 3 4 5 = 2 ^ 1 * 3 ^ 2 * 5 ^ 3 * 7 ^ 4 * 11 ^ 5 := rfl

#print axioms paperSeedPrime
#print axioms twoCounterSimulates
#print axioms twoCounterFiniteControl
#print axioms preludeComputesKI
#print axioms registerUniversal
#print axioms paperInterpreterRuns
#print axioms inseparabilityThmA''
#print axioms seedsInterfaceSatisfiable''

end RobustGap
