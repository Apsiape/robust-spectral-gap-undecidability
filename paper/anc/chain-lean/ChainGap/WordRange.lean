import ChainGap.WordVM

namespace ChainGap.WordVM

attribute [local irreducible] rom run

/-- The literal ROM instructions and all runtime registers fit in one
word when the four inputs have that property. -/
def RegistersFit (W : ℕ) (s : State) : Prop := ∀ r, s.reg r < 2 ^ W

theorem wordResult_fits (W a b : ℕ) (op : Instruction) (large : 244 ≤ W)
    (ha : a < 2 ^ W) (hb : b < 2 ^ W) : wordResult W a b op < 2 ^ W := by
  unfold wordResult
  dsimp only
  split
  · exact Nat.mod_lt _ (Nat.two_pow_pos W)
  · exact Nat.xor_lt_two_pow ha hb
  · exact Nat.and_lt_two_pow _ hb
  · exact Nat.mod_lt _ (Nat.two_pow_pos W)
  · exact Nat.mod_lt _ (Nat.two_pow_pos W)
  · exact Nat.mod_lt _ (Nat.two_pow_pos W)
  · exact (Nat.div_le_self _ _).trans_lt ha
  · exact (Nat.div_le_self _ _).trans_lt ha
  · have h : rom a < 2 ^ 244 := (literalROM_wellFormed a).1
    exact h.trans_le (Nat.pow_le_pow_right (by decide) large)
  · exact Nat.two_pow_pos W

theorem step_preserves_wordRange (W : ℕ) (large : 244 ≤ W) {s t : State}
    (bounded : RegistersFit W s) (execution : step W s = some t) :
    RegistersFit W t := by
  unfold step at execution
  dsimp only at execution
  split at execution
  · contradiction
  · split at execution
    · injection execution with same
      subst t
      exact bounded
    · split at execution
      · injection execution with same
        subst t
        exact bounded
      · injection execution with same
        subst t
        intro r
        dsimp only
        by_cases dest : r = (decode (rom s.pc)).dest
        · rw [dest, Function.update_self]
          exact wordResult_fits _ _ _ _ large (bounded _) (bounded _)
        · rw [Function.update_of_ne dest]
          exact bounded _

theorem run_preserves_wordRange (W fuel : ℕ) (large : 244 ≤ W) (s : State)
    (bounded : RegistersFit W s) : RegistersFit W (run W fuel s) := by
  induction fuel generalizing s with
  | zero => simpa only [run] using bounded
  | succ fuel ih =>
    rw [run]
    cases h : step W s with
    | none => exact bounded
    | some t => exact ih t (step_preserves_wordRange W large bounded h)

private theorem queryWith_wordRange
    (execute : ℕ → ℕ → State → State)
    (preserves : ∀ W fuel, 244 ≤ W → ∀ s, RegistersFit W s → RegistersFit W (execute W fuel s))
    (level name param label : ℕ)
    (large : 244 ≤ 256 * fieldWidth level)
    (hl : level < 2 ^ (256 * fieldWidth level)) (hn : name < 2 ^ (256 * fieldWidth level))
    (hp : param < 2 ^ (256 * fieldWidth level)) (hx : label < 2 ^ (256 * fieldWidth level)) :
    queryWith execute level name param label < 2 ^ (256 * fieldWidth level) := by
  have bounded : RegistersFit (256 * fieldWidth level) (initial level name param label) := by
    intro r
    change (match r with | 3 => level | 4 => name | 5 => param | 6 => label | _ => 0) < _
    split
    · exact hl
    · exact hn
    · exact hp
    · exact hx
    · exact Nat.two_pow_pos _
  exact preserves (256 * fieldWidth level) ((level + 2 ^ 20) ^ 128) large
    (initial level name param label) bounded 2

theorem query_wordRange (level name param label : ℕ)
    (large : 244 ≤ 256 * fieldWidth level)
    (hl : level < 2 ^ (256 * fieldWidth level)) (hn : name < 2 ^ (256 * fieldWidth level))
    (hp : param < 2 ^ (256 * fieldWidth level)) (hx : label < 2 ^ (256 * fieldWidth level)) :
    query level name param label < 2 ^ (256 * fieldWidth level) := by
  exact queryWith_wordRange run run_preserves_wordRange level name param label large hl hn hp hx

end ChainGap.WordVM
