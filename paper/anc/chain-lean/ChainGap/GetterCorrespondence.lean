import ChainGap.CheckedGet
import ChainGap.SourceEvaluation

namespace ChainGap.WordVM.Source

attribute [local irreducible] run

/-- The emitted getter and the integer semantics of the transcribed
getter return the same field. The proof also specifies the cost of
executing the emitted getter and its return address. -/
theorem sourceGet_executes (W : ℕ) (r : ℕ → ℕ)
    (zero : r 1 = 0) (input : r 24 < 2 ^ W) (offset : r 25 < 2 ^ W)
    (width : r 26 < W) :
    let s := run W (getFuel (r 25) (r 26)) ⟨123, r⟩
    s.pc = r 27 % 65536 ∧
      evaluate (fun i => if i < 0 ∨ 65536 ≤ i then 0 else Int.ofNat (rom i.toNat))
        frames pieces 32 4 [r 24, r 25, r 26] = some (Int.ofNat (s.reg 23)) := by
  obtain ⟨returned, value, _⟩ := getFragment_executes W getFragment_checked r zero input offset width
  exact ⟨returned, (evaluateSourceGet (r 24) (r 25) (r 26)).trans
    (by rw [fieldGet_bits, value])⟩

end ChainGap.WordVM.Source
