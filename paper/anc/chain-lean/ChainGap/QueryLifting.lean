import ChainGap.PackedMatching
import ChainGap.RendererSymmetry

namespace ChainGap
open RobustGap

def simulatorQuery (u colour : ℕ) : ℕ → ℕ :=
  WordVM.query 1 (3 + 100 * (u - 1) + colour) 0

private theorem queryGuard_data (r c : Word) {i u : ℕ} (fit : i + u ≤ 4)
    (frame : SameQueryFrame i u r c) :
    (List.range u).any (fun j =>
      if h : i + j < 4 then !(isData (c ⟨i+j,h⟩)) else true) = false := by
  apply List.any_eq_false.mpr
  intro j hj
  have hju := List.mem_range.mp hj
  have hij : i + j < 4 := by omega
  have hhere : i ≤ i+j ∧ i+j < i+u := by omega
  have hs := frame ⟨i+j,hij⟩
  rw [ite_eq_left hhere] at hs
  simp only [dite_eq_left hij, isData, decide_eq_true hs.2.1, Bool.not_true, Bool.false_eq_true]
  exact False.elim

private theorem queryEntry_packedOff (r c : Word) (i u colour : ℕ) (off : r ≠ c)
    (fit : i + u ≤ 4) (usable : colour < colourCount u) (frame : SameQueryFrame i u r c)
    (M : PackedMatching (25 * 43024) (simulatorQuery u colour) (· < simulatorDimension ^ u)) :
    queryEntry r c i u colour =
      packedOffEntry (25 * 43024) (simulatorQuery u colour) (pack r i u) (pack c i u) /
        ((5 - u : ℕ) : ℚ) := by
  let f := simulatorQuery u colour
  let X := pack c i u
  let Y := packedPartner f X
  let o := 25 * 43024
  have excluded : ¬ (i + u > 4 ∨ colour ≥ colourCount u ∨
      (List.range u).any (fun j => if h : i + j < 4 then !(isData (c ⟨i+j,h⟩)) else true)) := by
    simp only [queryGuard_data r c fit frame, Bool.false_eq_true, or_false, not_or]
    exact ⟨by omega, by omega⟩
  unfold queryEntry
  rw [ite_eq_right excluded]
  dsimp only
  simp only [deltaEntry, off, ite_false, zero_add]
  change (if active (f X) then
    if packedHadamard f X then
      ∑ x : Fin 2, ∑ y : Fin 2,
        if r = install c i u (writeHeadPair o Y (x, y)) then
          headPairAmplitude (x,y) (readHeadPair o Y) else 0
    else if r = install c i u Y then -1/2 else 0
    else 0) / ((5 - u : ℕ) : ℚ) = packedOffEntry o f (pack r i u) X / ((5 - u : ℕ) : ℚ)
  apply congrArg (fun a : ℚ => a / ((5 - u : ℕ) : ℚ))
  unfold packedOffEntry
  by_cases hactive : active (f X)
  · have hy : Y < simulatorDimension ^ u := (M.reverse X (pack_lt c i u) hactive).1
    rw [ite_eq_left hactive, ite_eq_left hactive]
    by_cases hh : packedHadamard f X
    · rw [ite_eq_left hh, ite_eq_left hh, Fintype.sum_prod_type]
      have hH : o + 3 < siteWidth * u :=
        M.head_fits (fun _ h => (pow_mul 2 siteWidth u).symm ▸ h) (pack_lt c i u) hactive hh
      have hb (p : HeadPair) : writeHeadPair o Y p < simulatorDimension ^ u := by
        have base : (2 : ℕ) ^ (siteWidth * u) = simulatorDimension ^ u := pow_mul _ _ _
        rw [← base] at hy ⊢
        exact writeHeadPair_lt _ _ _ _ hy hH
      apply Finset.sum_congr rfl
      intro x _
      apply Finset.sum_congr rfl
      intro y _
      exact if_congr (install_eq_iff_pack_eq _ _ _ _ _ fit (hb (x,y)) frame) rfl rfl
    · rw [ite_eq_right hh, ite_eq_right hh]
      exact if_congr (install_eq_iff_pack_eq _ _ _ _ _ fit hy frame) rfl rfl
  · rw [ite_eq_right hactive, ite_eq_right hactive]

theorem queryEntry_symmetric_from_matching (r c : Word) (i u colour : ℕ)
    (matching : colour < colourCount u →
      PackedMatching (25 * 43024) (simulatorQuery u colour) (· < simulatorDimension ^ u)) :
    queryEntry r c i u colour = queryEntry c r i u colour := by
  by_cases fit : i + u ≤ 4
  · by_cases usable : colour < colourCount u
    · by_cases off : r = c
      · subst r
        rfl
      · by_cases frame : SameQueryFrame i u r c
        · rw [queryEntry_packedOff _ _ _ _ _ off fit usable frame (matching usable),
            queryEntry_packedOff _ _ _ _ _ (Ne.symm off) fit usable (sameQueryFrame_symm frame)
              (matching usable)]
          rw [packedOffEntry_symmetric _ _ _ (matching usable) _ _ (pack_lt r i u) (pack_lt c i u)]
        · exact queryEntry_symmetric_of_frame _ _ _ _ _ frame
    · simp only [queryEntry, show colour ≥ colourCount u by omega, true_or, or_true, ite_true]
  · simp only [queryEntry, show i + u > 4 by omega, true_or, ite_true]

/-- Guards and coefficients of the emitted four-site table have already
been accounted for. The remaining certificate concerns the actual
descriptors returned by the level-one program. -/
def LevelOneMoveChecks : Prop :=
  ∀ (u : Fin 4) (colour : Fin 7), colour.val < colourCount (u.val + 1) →
    let f := simulatorQuery (u.val + 1) colour.val
    PackedMatching (25 * 43024) f (· < simulatorDimension ^ (u.val + 1))

theorem rawTable_hermitian_from_move_checks (k : ℕ) (checks : LevelOneMoveChecks) :
    (rawTable k).IsHermitian := by
  apply rawTable_hermitian_from_queries k
  intro r c u i colour
  exact queryEntry_symmetric_from_matching _ _ _ _ _
    (checks u colour)

end ChainGap
