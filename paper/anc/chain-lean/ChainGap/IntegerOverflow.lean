import ChainGap.SourceEvaluation
import ChainGap.WordRange
import ChainGap.Physical

/-! The integer and word evaluations cannot agree on all natural-number
inputs. This witness starts with word-sized registers and exceeds the
result word during the four-bit idle-descriptor shift. -/
namespace ChainGap.WordVM.Source

attribute [local irreducible] query evaluateProgram

def overflowingLabel : ℕ := 2 ^ (256 * fieldWidth 1 - 4)

private theorem levelOneWordWidth : 256 * fieldWidth 1 = 11014144 := by
  decide

theorem overflow_source_result :
    evaluateProgram 512 1 1 0 overflowingLabel = some (Int.ofNat (2 ^ (256 * fieldWidth 1))) := by
  decide +kernel

theorem overflow_word_bound : query 1 1 0 overflowingLabel < 2 ^ (256 * fieldWidth 1) := by
  apply query_wordRange
  · rw [levelOneWordWidth]
    decide
  · rw [levelOneWordWidth]
    exact one_lt_pow₀ (by decide) (by decide)
  · rw [levelOneWordWidth]
    exact one_lt_pow₀ (by decide) (by decide)
  · exact Nat.two_pow_pos _
  · unfold overflowingLabel
    rw [levelOneWordWidth]
    exact Nat.pow_lt_pow_right (by decide) (by decide)

theorem overflow_outside_packed (width : ℕ) (hwidth : width ≤ 4) :
    simulatorDimension ^ width ≤ overflowingLabel := by
  unfold simulatorDimension overflowingLabel
  rw [← pow_mul, levelOneWordWidth]
  apply Nat.pow_le_pow_right (by decide)
  unfold siteWidth
  omega

/-- No depth budget changes the successful Python result on this input. -/
theorem integer_correspondence_unrestricted_false (fuel : ℕ) :
    evaluateProgram fuel 1 1 0 overflowingLabel ≠
      some (Int.ofNat (query 1 1 0 overflowingLabel)) := by
  intro same
  have low := evaluateProgram_fuel_mono (Nat.le_max_left fuel 512) same
  have high := evaluateProgram_fuel_mono (Nat.le_max_right fuel 512) overflow_source_result
  have result := Int.ofNat.inj (Option.some.inj (low.symm.trans high))
  exact (Nat.ne_of_lt overflow_word_bound) result

end ChainGap.WordVM.Source
