import PlanarGap.Countershift
import PlanarGap.Definitions

/-! Section 9 for scaled rational seed tables on the fixed open-square stencil. -/
namespace PlanarGap
open RobustGap
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {q D : ℕ}

theorem checkedCoordinates_primrec (D : ℕ) : Primrec (checkedCoordinates D) := by
  have c := Primrec.ofNat Coordinates
  have positive : Primrec (fun j => decide (0 < (Denumerable.ofNat Coordinates j).1)) :=
    (Primrec.nat_lt.comp (Primrec.const 0) (Primrec.fst.comp c)).decide
  have member := (memTest_primrec radius D).comp (Primrec.fst.comp c) (Primrec.snd.comp c)
  exact Primrec.cond (Primrec.and.comp positive member) c (Primrec.const (1, []))

theorem decode_zero (e : BoxCfg q 3 2 ≃ Fin D) : decodeTable e (1, []) = 0 := by
  ext x y
  simp only [decodeTable, ratTable, Matrix.of_apply, ratEntry, List.getD_nil]
  split_ifs <;> simp [coordVal] <;> rfl

theorem decode_checked (e : BoxCfg q 3 2 ≃ Fin D) (j : ℕ) :
    decodeTable e (checkedCoordinates D j) = paperList e radius j := by
  obtain ⟨⟨N, rows⟩, rfl⟩ : ∃ x : Coordinates, Encodable.encode x = j :=
    ⟨_, Denumerable.encode_ofNat j⟩
  rw [paperList_encode]
  by_cases hN : 0 < N
  · have hm := memTest_correct e (by norm_num : 0 < radius) hN rows
    by_cases ht : memTest radius D N rows = true
    · have hlt : 0 < N ∧ ‖ratTable e N rows‖ < 2 * (radius : ℝ) := ⟨hN, hm.mp ht⟩
      simp only [checkedCoordinates, Denumerable.ofNat_encode, decide_eq_true hN, ht,
        Bool.true_and, Bool.cond_true, ite_eq_left hlt, decodeTable]
    · have hf := Bool.eq_false_iff.mpr ht
      have hnlt : ¬ (0 < N ∧ ‖ratTable e N rows‖ < 2 * (radius : ℝ)) :=
        fun h => ht (hm.mpr h.2)
      simp only [checkedCoordinates, Denumerable.ofNat_encode, hf, Bool.and_false,
        Bool.cond_false, ite_eq_right hnlt, decode_zero]
  · have hN0 : N = 0 := by omega
    subst N
    simp [checkedCoordinates, Denumerable.ofNat_encode, decode_zero]

theorem familyExact (e : BoxCfg q 3 2 ≃ Fin D) (seed : ℕ → Coordinates) (hc : Computable seed) :
    ExactFamily e (family e (decodeTable e ∘ seed)) := by
  refine ⟨fun n => (seed n.unpair.1, checkedCoordinates D n.unpair.2), ?_, ?_⟩
  · exact (hc.comp (Primrec.fst.comp Primrec.unpair).to_comp).pair
      ((checkedCoordinates_primrec D).to_comp.comp (Primrec.snd.comp Primrec.unpair).to_comp)
  · intro n
    simp [family, decode_checked]

theorem familyBound (e : BoxCfg q 3 2 ≃ Fin D) (T : ℕ → SquareTable q)
    (hT : ∀ p, (T p).IsHermitian ∧ ‖T p‖ ≤ 1 / 2) (n : ℕ) :
    (family e T n).IsHermitian ∧ ‖family e T n‖ < 5 / 8 := by
  obtain ⟨hH, -, hD⟩ := paperList_mem e (by norm_num : 0 < radius) n.unpair.2
  obtain ⟨hTH, hTN⟩ := hT n.unpair.1
  refine ⟨hTH.sub hH, ?_⟩
  have h := norm_sub_le (T n.unpair.1) (paperList e radius n.unpair.2)
  unfold family
  norm_num [radius] at hD
  linarith

theorem noSeparatorOfReduction {ι : ℕ → Type} [∀ L, Fintype (ι L)] [∀ L, DecidableEq (ι L)]
    (Vol : ∀ L, SquareTable q → Matrix (ι L) (ι L) ℂ) (F : ℕ → SquareTable q)
    (V : SquareTable q) (index : ℕ → ℕ) (h : IndexReduction Vol F V index) :
    ¬ HasDecidableSeparator (gappedSetVia Vol F V) (gaplessSetVia Vol F V) := by
  rintro ⟨S, hS, hg, hl⟩
  classical
  apply haltingUndecidable
  apply Computable.computablePred
  have hpos : Computable (fun p : ℕ => decide (0 < p)) :=
    (Primrec.nat_lt.comp (Primrec.const 0) Primrec.id).decide.to_comp
  have algorithm : Computable (fun p => decide (0 < p) && S (index p)) :=
    Primrec.and.to_comp.comp hpos (hS.comp h.1)
  refine algorithm.of_eq fun p => ?_
  by_cases hp : 0 < p
  · rcases h.2 p hp with ⟨hy, hn⟩
    by_cases hh : halts p
    · simp [hp, hh, hg _ (hy hh)]
    · simp [hp, hh, hl _ (hn hh)]
  · simp [halts, hp]

theorem indexReduction {ι : ℕ → Type} [∀ L, Fintype (ι L)] [∀ L, DecidableEq (ι L)]
    (Vol : ∀ L, SquareTable q → Matrix (ι L) (ι L) ℂ) (e : BoxCfg q 3 2 ≃ Fin D)
    (T : ℕ → SquareTable q) (C₀ scale c d : ℕ) (spectra : SeedSpectra Vol T C₀ scale c d)
    (V : SquareTable q) (hV : V.IsHermitian) (name : HasTableName e V)
    (small : ‖V‖ < (radius : ℝ)) :
    ∃ index, IndexReduction Vol (family e T) V index := by
  obtain ⟨col, hc, close⟩ := computableCountershift e V name small C₀ scale c d
  let index p := Nat.pair p (col p)
  refine ⟨index, Primrec₂.natPair.to_comp.comp Computable.id hc, fun p hp => ?_⟩
  let Dp := paperList e radius (col p)
  have hD : Dp.IsHermitian := (paperList_mem e (by norm_num : 0 < radius) (col p)).1
  have eqShift : family e T (index p) + V = T p + (V - Dp) := by
    simp only [family, index, Nat.unpair_pair, Dp]
    abel
  obtain ⟨yes, no⟩ := spectra p hp (V - Dp) (hV.sub hD) (close p)
  exact ⟨fun hh => show Gapped (fun L => Vol L (family e T (index p) + V)) from
      by simpa only [eqShift] using yes hh,
    fun hh => show Gapless (fun L => Vol L (family e T (index p) + V)) from
      by simpa only [eqShift] using no hh⟩

/-- Conditional open-square reduction. A single family works in the whole common ball
and its reduction map is chosen after a name for the shift is given. -/
theorem openSquareInseparability (e : BoxCfg q 3 2 ≃ Fin D) (seed : ℕ → Coordinates)
    (hc : Computable seed) (C₀ scale c d : ℕ)
    (bounds : ∀ p, (decodeTable e (seed p)).IsHermitian ∧ ‖decodeTable e (seed p)‖ ≤ 1 / 2)
    (spectra : SeedSpectra (fun L h => volumeHam q 3 2 L h) (decodeTable e ∘ seed) C₀ scale c d) :
    ∃ F : ℕ → SquareTable q, ExactFamily e F ∧
      (∀ n, (F n).IsHermitian ∧ ‖F n‖ < 1) ∧
      ∀ V : SquareTable q, V.IsHermitian → HasTableName e V → ‖V‖ < (radius : ℝ) →
        ∃ index, IndexReduction (fun L h => volumeHam q 3 2 L h) F V index ∧
          ¬ HasDecidableSeparator (gappedSet F V) (gaplessSet F V) := by
  refine ⟨family e (decodeTable e ∘ seed), familyExact e seed hc, ?_, ?_⟩
  · intro n
    obtain ⟨h, b⟩ := familyBound e (decodeTable e ∘ seed) bounds n
    exact ⟨h, b.trans (by norm_num)⟩
  · intro V herm name small
    obtain ⟨index, hindex⟩ := indexReduction _ e _ C₀ scale c d spectra V herm name small
    exact ⟨index, hindex, noSeparatorOfReduction _ _ V index hindex⟩

end
end PlanarGap
