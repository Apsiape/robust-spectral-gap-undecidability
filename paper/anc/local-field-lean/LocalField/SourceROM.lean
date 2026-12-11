import LocalField.SourceROMGenerated

namespace LocalField

open Lowering

set_option maxRecDepth 6000

def sourceSeed (l : ℕ) : SourceState := (0, fun p => if p = Registers.input then l else 0)

private theorem missingSource (i : ℕ) (h : sourceProgram[i]? = none) :
    printerROM[sourceEntry i]? = none := by
  have hi := Array.getElem?_eq_none_iff.mp h
  have hn : sourceEntries[i]? = none := Array.getElem?_eq_none_iff.mpr (by
    change 112 ≤ i at hi ⊢
    exact hi)
  have entry : sourceEntry i = 3281 := by simp [sourceEntry, hn]
  rw [← printerLookup_exact, entry]
  rfl

private theorem source_seed_view (l : ℕ) :
    view (fun p => if primeOperand p = 7 then l else 0) = (sourceSeed l).2 := by
  funext p
  have eq : primeOperand (User.reg p) = 7 ↔ p = Registers.input := by
    constructor
    · intro h
      apply Fin.ext
      change p.val + 2 = 7 at h
      change p.val = 5
      omega
    · rintro rfl
      rfl
  simp [view, sourceSeed, eq]

/-- From any prime-seven seed, the emitted ROM and the pinned register source
have the same halting outputs, including the valuations at primes 2 and 19. -/
theorem printerROM_source (l : ℕ) (P : Lowering.UserFile → Prop) :
    (∃ t, UnitReaches (romNext printerROM) (stationSeed l) t ∧
        printerROM[t.pc]? = some .halt ∧
        P (fun p => t.counter.factorization (primeOperand (Lowering.User.reg p)))) ↔
    ∃ s, StateTransition.Reaches Lowering.sourceNext (sourceSeed l) s ∧
      Lowering.SourceHalted Lowering.sourceProgram s ∧ P s.2 := by
  let registers : File := fun p => if primeOperand p = 7 then l else 0
  have ready : Ready registers := by
    simp [Ready, registers, show primeOperand G ≠ 7 by decide, show primeOperand H ≠ 7 by decide]
  have entry : sourceEntry 0 = 0 := rfl
  have sourceEq : (0, view registers) = sourceSeed l := by
    exact Prod.ext rfl (source_seed_view l)
  have simulation := program_accepts_iff printerROM sourceProgram sourceEntry
    sourceLayout missingSource 0 registers ready P
  rw [entry, sourceEq] at simulation
  have projected := rom_reaches_halt_iff l (fun s => P (view s))
  exact projected.trans simulation.symm

end LocalField

