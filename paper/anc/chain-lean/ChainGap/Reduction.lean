import RobustGap.C3a
import ChainGap.Definitions

/-! Effective choice of the countershift of (36), on the literal open stencil. -/
namespace ChainGap
open RobustGap
open scoped Matrix.Norms.L2Operator
noncomputable section

variable {q D : ℕ} {ι : ℕ → Type} [∀ L, Fintype (ι L)] [∀ L, DecidableEq (ι L)]

theorem epsilon_pos (precision : ℕ → ℕ) (k : ℕ) : 0 < epsilon precision k := by
  unfold epsilon
  positivity

theorem computableCountershift (e : BoxCfg q 4 1 ≃ Fin D) (V : LocalTable q)
    (hV : HasTableName e V) (small : ‖V‖ < (radius : ℝ))
    (precision : ℕ → ℕ) (hp : Computable precision) :
    ∃ column : ℕ → ℕ, Computable column ∧
      ∀ k, ‖V - paperList e radius (column k)‖ < epsilon precision k := by
  obtain ⟨name, hn, approximation⟩ := hV
  let n k := precision k + 5
  let column k := Encodable.encode (name (n k))
  have hn' : Computable n := Primrec.nat_add.to_comp.comp hp (Computable.const 5)
  refine ⟨column, Primrec.encode.to_comp.comp (hn.comp hn'), fun k => ?_⟩
  obtain ⟨pos, close⟩ := approximation (n k)
  let A := decodeTable e (name (n k))
  have hd : 0 < (2 : ℝ) ^ (precision k + 4) := by positivity
  have hv : 16 ≤ (2 : ℝ) ^ (precision k + 4) := by
    exact (by norm_num : (16 : ℝ) ≤ 2 ^ (4 : ℕ)).trans
      (pow_le_pow_right₀ (by norm_num) (show 4 ≤ precision k + 4 by omega))
  have margin : 1 / (2 : ℝ) ^ n k < epsilon precision k := by
    unfold n epsilon
    rw [show precision k + 5 = (precision k + 4) + 1 by omega, pow_succ]
    exact one_div_lt_one_div_of_lt hd (by linarith)
  have hball : epsilon precision k ≤ 1 / 16 :=
    one_div_le_one_div_of_le (by norm_num) hv
  have hA : ‖A‖ < 2 * (radius : ℝ) := by
    have tri := norm_add_le (A - V) V
    rw [sub_add_cancel] at tri
    change ‖A - V‖ ≤ _ at close
    norm_num [radius] at small ⊢
    linarith [close.trans (margin.le.trans hball)]
  have listed : paperList e radius (column k) = A := by
    cases sh : name (n k) with
    | mk N rows =>
      rw [sh] at pos
      have hA' : ‖ratTable e N rows‖ < 2 * (radius : ℝ) := by
        simpa only [A, decodeTable, sh] using hA
      simp only [column, A, decodeTable, sh]
      rw [paperList_encode, ite_eq_left ⟨pos, hA'⟩]
  rw [listed, ← norm_sub_rev]
  exact lt_of_le_of_lt close margin

theorem checkedCoordinates_primrec (D : ℕ) : Primrec (checkedCoordinates D) := by
  have c := Primrec.ofNat Coordinates
  have positive : Primrec (fun j => decide (0 < (Denumerable.ofNat Coordinates j).1)) :=
    (Primrec.nat_lt.comp (Primrec.const 0) (Primrec.fst.comp c)).decide
  have member := (memTest_primrec radius D).comp (Primrec.fst.comp c) (Primrec.snd.comp c)
  exact Primrec.cond (Primrec.and.comp positive member) c (Primrec.const (1, []))

theorem decode_zero (e : BoxCfg q 4 1 ≃ Fin D) : decodeTable e (1, []) = 0 := by
  ext x y
  simp only [decodeTable, ratTable, Matrix.of_apply, ratEntry, List.getD_nil]
  split_ifs <;> simp [coordVal] <;> rfl

theorem decode_checked (e : BoxCfg q 4 1 ≃ Fin D) (j : ℕ) :
    decodeTable e (checkedCoordinates D j) = paperList e radius j := by
  obtain ⟨⟨N, rows⟩, rfl⟩ : ∃ x : Coordinates, Encodable.encode x = j :=
    ⟨_, Denumerable.encode_ofNat j⟩
  rw [paperList_encode]
  by_cases hN : 0 < N
  · have hm := memTest_correct e (by norm_num [radius] : 0 < radius) hN rows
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

theorem familyExact (e : BoxCfg q 4 1 ≃ Fin D) (seed : ℕ → Coordinates) (hc : Computable seed) :
    ExactFamily e (family e (decodeTable e ∘ seed)) := by
  refine ⟨fun n => (seed n.unpair.1, checkedCoordinates D n.unpair.2), ?_, ?_⟩
  · exact (hc.comp (Primrec.fst.comp Primrec.unpair).to_comp).pair
      ((checkedCoordinates_primrec D).to_comp.comp (Primrec.snd.comp Primrec.unpair).to_comp)
  · intro n
    simp [family, decode_checked]

theorem familyBound (e : BoxCfg q 4 1 ≃ Fin D) (T : ℕ → LocalTable q)
    (hT : ∀ p, (T p).IsHermitian ∧ ‖T p‖ ≤ 1 / 2) (n : ℕ) :
    (family e T n).IsHermitian ∧ ‖family e T n‖ < 3 / 2 := by
  obtain ⟨hH, -, hD⟩ := paperList_mem e (by norm_num [radius] : 0 < radius) n.unpair.2
  obtain ⟨hTH, hTN⟩ := hT n.unpair.1
  refine ⟨hTH.sub hH, ?_⟩
  have h := norm_sub_le (T n.unpair.1) (paperList e radius n.unpair.2)
  unfold family
  norm_num [radius] at hD h ⊢
  linarith

theorem noSeparatorOfReduction
    (Vol : ∀ L, LocalTable q → Matrix (ι L) (ι L) ℂ) (F : ℕ → LocalTable q)
    (V : LocalTable q) (index : ℕ → ℕ) (halts : ℕ → Prop)
    (positive : ∀ k, halts k → 0 < k) (hard : ¬ ComputablePred halts)
    (h : IndexReduction Vol F V index halts) :
    ¬ HasDecidableSeparator (gappedSetVia Vol F V) (gaplessSetVia Vol F V) := by
  rintro ⟨S, hS, hg, hl⟩
  classical
  apply hard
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
  · have hn : ¬ halts p := fun ht => hp (positive p ht)
    simp [hp, hn]

theorem indexReduction (Vol : ∀ L, LocalTable q → Matrix (ι L) (ι L) ℂ)
    (e : BoxCfg q 4 1 ≃ Fin D) (T : ℕ → LocalTable q)
    (precision : ℕ → ℕ) (hc : Computable precision) (halts : ℕ → Prop)
    (spectra : SeedSpectra Vol T precision halts)
    (V : LocalTable q) (hV : V.IsHermitian) (name : HasTableName e V)
    (small : ‖V‖ < (radius : ℝ)) :
    ∃ index, IndexReduction Vol (family e T) V index halts := by
  obtain ⟨col, hc, close⟩ := computableCountershift e V name small precision hc
  let index p := Nat.pair p (col p)
  refine ⟨index, Primrec₂.natPair.to_comp.comp Computable.id hc, fun p hp => ?_⟩
  let Dp := paperList e radius (col p)
  have hD : Dp.IsHermitian := (paperList_mem e (by norm_num [radius] : 0 < radius) (col p)).1
  have eqShift : family e T (index p) + V = T p + (V - Dp) := by
    simp only [family, index, Nat.unpair_pair, Dp]
    abel
  obtain ⟨yes, no⟩ := spectra p hp (V - Dp) (hV.sub hD) (close p)
  exact ⟨fun hh => show Gapped (fun L => Vol L (family e T (index p) + V)) from
      by simpa only [eqShift] using yes hh,
    fun hh => show Gapless (fun L => Vol L (family e T (index p) + V)) from
      by simpa only [eqShift] using no hh⟩

theorem openChainInseparability (e : BoxCfg q 4 1 ≃ Fin D) (seed : ℕ → Coordinates)
    (hc : Computable seed) (precision : ℕ → ℕ) (hp : Computable precision)
    (halts : ℕ → Prop) (positive : ∀ k, halts k → 0 < k) (hard : ¬ ComputablePred halts)
    (bounds : ∀ k, (decodeTable e (seed k)).IsHermitian ∧ ‖decodeTable e (seed k)‖ ≤ 1 / 2)
    (spectra : SeedSpectra (openChain q) (decodeTable e ∘ seed) precision halts) :
    ∃ F : ℕ → LocalTable q, ExactFamily e F ∧
      (∀ n, (F n).IsHermitian ∧ ‖F n‖ < 3 / 2) ∧
      ∀ V : LocalTable q, V.IsHermitian → HasTableName e V → ‖V‖ < (radius : ℝ) →
        ∃ index, IndexReduction (openChain q) F V index halts ∧
          ¬ HasDecidableSeparator (gappedSetVia (openChain q) F V)
            (gaplessSetVia (openChain q) F V) := by
  refine ⟨family e (decodeTable e ∘ seed), familyExact e seed hc, familyBound e _ bounds, ?_⟩
  intro V herm name small
  obtain ⟨index, hindex⟩ := indexReduction _ e _ precision hp halts spectra V herm name small
  exact ⟨index, hindex, noSeparatorOfReduction _ _ V index halts positive hard hindex⟩

end
end ChainGap
