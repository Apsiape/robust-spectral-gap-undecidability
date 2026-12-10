import PlanarGap.Histogram
import PlanarGap.Definitions
import PlanarGap.SpectralInputs
import RobustGap.Witness

/-! Consistency test for the named inputs with an explicit abstract finite-volume sequence. -/
namespace PlanarGap
open RobustGap
open scoped Matrix.Norms.L2Operator
noncomputable section

theorem mockCoordinates_primrec : Primrec mockCoordinates := by
  have a : Primrec (fun p : ℕ => p + 2) := Primrec.nat_add.comp Primrec.id (Primrec.const 2)
  have b : Primrec (fun p : ℕ => p + 3) := Primrec.nat_add.comp Primrec.id (Primrec.const 3)
  exact a.pair (Primrec.list_cons.comp
    (Primrec.list_cons.comp (b.pair a) (Primrec.const [])) (Primrec.const []))

theorem mockSeed_apply (p : ℕ) (x y : BoxCfg 1 3 2) : mockSeed p x y = (center p : ℂ) := by
  have xy : x = y := Subsingleton.elim _ _
  subst y
  norm_num [mockSeed, mockCoordinates, decodeTable, ratTable, ratEntry, center]

theorem mockSeed_bound (p : ℕ) : (mockSeed p).IsHermitian ∧ ‖mockSeed p‖ ≤ 1/2 := by
  refine ⟨Matrix.IsHermitian.ext fun x y => ?_, ?_⟩
  · rw [mockSeed_apply, mockSeed_apply]; simp
  · have h := norm_le_of_entries (mockSeed p) (center p) (fun x y => by
      rw [mockSeed_apply, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by unfold center; positivity)])
    have hc : Fintype.card (BoxCfg 1 3 2) = 1 := by simp
    rw [hc] at h
    norm_num at h
    refine h.trans ?_
    unfold center
    exact one_div_le_one_div_of_le (by norm_num) (by linarith [(Nat.cast_nonneg p : (0 : ℝ) ≤ p)] : (2 : ℝ) ≤ (p : ℝ) + 2)

private theorem mockTolerance_le (p : ℕ) : tolerance 16 0 3 2 p ≤ tol 2 8 (p + 1) := by
  have h₁ := period_ge_succ 16 p
  have ht : 1 ≤ tap 16 p 1 := by unfold tap; omega
  have h₂ := Nat.mul_le_mul_left (period 16 p) ht
  rw [Nat.mul_one] at h₂
  have hsize : p + 2 ≤ sizeParam 16 p := by
    unfold sizeParam threshold address
    omega
  unfold tolerance residualDen tol
  push_cast
  apply one_div_le_one_div_of_le (by positivity)
  norm_num
  have hs : (p : ℝ) + 2 ≤ (sizeParam 16 p : ℝ) := by exact_mod_cast hsize
  nlinarith

private theorem mock_close (p : ℕ) {W : SquareTable 1} (h : ‖W‖ < tolerance 16 0 3 2 p) :
    |((mockSeed p + W) onlyCfg onlyCfg).re - center p| < tolerance 16 0 3 2 p := by
  simp only [Matrix.add_apply, mockSeed_apply, Complex.add_re, Complex.ofReal_re, add_sub_cancel_left]
  exact (Complex.abs_re_le_norm _).trans_lt ((entry_norm_le W onlyCfg onlyCfg).trans_lt h)

private theorem mock_disjoint {p p' : ℕ} {x : ℝ} (hp : p ≠ p')
    (h : |x - center p| < tolerance 16 0 3 2 p)
    (h' : |x - center p'| < tolerance 16 0 3 2 p') : False := by
  suffices ∀ a b : ℕ, a < b →
    tol 2 8 (a + 1) + tol 2 8 (b + 1) ≤ |center a - center b| by
    have htri : |center p - center p'| ≤ |x - center p| + |x - center p'| := by
      rw [abs_sub_comm (center p) (center p')]
      convert abs_sub_le (center p') x (center p) using 1
      rw [abs_sub_comm (center p') x, add_comm]
    have hb := (add_lt_add (h.trans_le (mockTolerance_le p)) (h'.trans_le (mockTolerance_le p')))
    rcases lt_or_gt_of_ne hp with hlt | hgt
    · exact (not_lt_of_ge (this p p' hlt)) (htri.trans_lt hb)
    · have hs := this p' p hgt
      rw [abs_sub_comm (center p') (center p), add_comm] at hs
      exact (not_lt_of_ge hs) (htri.trans_lt hb)
  intro a b hab
  have hsep := Witness.wT_sep (p := a + 1) (p' := b + 1) (by omega) (by omega)
  convert hsep using 1
  norm_num [Witness.wT, Witness.wscal_sub, Witness.norm_wscal, center, add_assoc]

private theorem mock_not_good {p : ℕ} {W : SquareTable 1} (hn : ¬ halts p)
    (hW : ‖W‖ < tolerance 16 0 3 2 p) : ¬ Good (mockSeed p + W) := by
  rintro ⟨p', _, hh, hc⟩
  exact mock_disjoint (p := p) (p' := p') (fun he => hn (by rwa [he])) (mock_close p hW) hc

private theorem mockBand_mono (L : ℕ) : Monotone (mockBand L) := by
  intro i j hij
  have hij' : (i : ℕ) ≤ j := hij
  unfold mockBand
  split_ifs with hi hj hj
  · exact div_le_div_of_nonneg_right (by exact_mod_cast hij') (by positivity)
  · by_cases h : wallRank L = 1
    · simp [h]
    · have hn : 0 < wallRank L - 1 := by omega
      have hb : ((i : ℕ) : ℝ) ≤ ((wallRank L - 1 : ℕ) : ℝ) := by exact_mod_cast (show (i : ℕ) ≤ wallRank L - 1 by omega)
      have bound : ((i : ℕ) : ℝ) / ((wallRank L - 1 : ℕ) : ℝ) ≤ 1 :=
        (div_le_one (by exact_mod_cast hn)).mpr hb
      linarith
  · omega
  · rfl

private theorem rank_eventually (n : ℕ) : ∀ L ≥ n + 4, n + 1 ≤ wallRank L := by
  intro L hL
  have hm : n + 1 ≤ L - 3 := by omega
  exact hm.trans (by unfold wallRank; nlinarith [Nat.mul_le_mul_left (L - 3) (show 1 ≤ L - 3 by omega)])

theorem mockStable : StabilityInput mockVolume mockSeed 16 0 3 2 := by
  intro p hp W _ hw
  constructor
  · intro yes
    have good : Good (mockSeed p + W) := ⟨p, hp, yes, mock_close p hw⟩
    have eq (L : ℕ) : mockVolume L (mockSeed p + W) = Witness.gapM (wallRank L) := by simp [mockVolume, good]
    obtain ⟨γ, hγ, n, hg⟩ := Witness.gapM_gapped
    refine ⟨⟨γ, hγ, n + 4, fun L hL => ?_⟩, n + 4, fun L hL => ?_⟩
    · simp only [eq, Nat.sub_self]
      refine ⟨by decide, ?_, (hg _ ((Nat.le_succ n).trans (rank_eventually n L hL))).2⟩
      simp [Witness.gapM, Witness.sortedEigs_diagR _ (Witness.gapF_mono _)]
    · rw [eq]
      exact (hg _ ((Nat.le_succ n).trans (rank_eventually n L hL))).1
  · intro no
    have bad := mock_not_good no hw
    refine ⟨1, one_pos, 5, fun L hL => ?_⟩
    have hr := rank_eventually 1 L hL
    simp only [mockVolume, ite_eq_right bad]
    refine ⟨by omega, ?_, ?_⟩
    · simp [Witness.sortedEigs_diagR _ (mockBand_mono L)]
    · rw [Witness.eigAt_diagR _ (mockBand_mono L) (wallRank L) (by omega),
        Witness.eigAt_diagR _ (mockBand_mono L) (wallRank L - 1) (by omega)]
      have hden : ((wallRank L - 1 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (show wallRank L - 1 ≠ 0 by omega)
      simp only [mockBand, lt_irrefl, ite_false, show wallRank L - 1 < wallRank L by omega,
        ite_true, div_self hden]
      norm_num

theorem mockTwoWall : TwoWallBandInput mockVolume mockSeed 16 0 3 2 := by
  intro p hp W _ hw no
  have bad := mock_not_good no hw
  refine ⟨1, one_pos, fun ε hε => ?_⟩
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
  refine ⟨n + 5, fun L hL x hx => ?_⟩
  have hr := rank_eventually (n + 1) L hL
  have hd : 0 < wallRank L - 1 := by omega
  have hdR : 0 < ((wallRank L - 1 : ℕ) : ℝ) := by exact_mod_cast hd
  simp only [mockVolume, ite_eq_right bad] at hx ⊢
  have zero : eigAt (Witness.diagR (mockBand L)) 0 = 0 := by
    rw [Witness.eigAt_diagR _ (mockBand_mono L) 0 (by omega)]
    simp [mockBand, show 0 < wallRank L by omega]
  rw [zero, zero_add] at hx
  let den : ℝ := ((wallRank L - 1 : ℕ) : ℝ)
  let i := ⌊x * den⌋₊
  have hi : i ≤ wallRank L - 1 := Nat.floor_le_of_le
    (by simpa [den] using mul_le_of_le_one_left hdR.le hx.2)
  have hi' : i < wallRank L := by omega
  have hieig := Witness.eigAt_diagR (mockBand L) (mockBand_mono L) i (by omega)
  refine ⟨i, hi', ?_, ?_⟩
  · rw [hieig, Witness.eigs_diagR, Multiset.mem_coe]
    exact List.mem_ofFn.mpr ⟨⟨i, by omega⟩, rfl⟩
  · rw [hieig, mockBand, Fin.val_mk, ite_eq_left hi', Real.dist_eq]
    change |x - (i : ℝ) / den| ≤ ε
    have hl : (i : ℝ) ≤ x * den := Nat.floor_le (mul_nonneg hx.1 hdR.le)
    have hu : x * den < (i : ℝ) + 1 := Nat.lt_floor_add_one _
    have hden : (n : ℝ) + 1 ≤ den := by
      have : n + 1 ≤ wallRank L - 1 := by omega
      change (n : ℝ) + 1 ≤ ((wallRank L - 1 : ℕ) : ℝ)
      exact_mod_cast this
    have hinv := (one_div_le_one_div_of_le (by positivity : 0 < (n : ℝ) + 1) hden).trans hn.le
    rw [abs_of_nonneg (sub_nonneg.mpr ((div_le_iff₀ hdR).mpr hl))]
    have hdiff := (lt_div_iff₀ hdR).mpr hu
    have identity : ((i : ℝ) + 1) / den = (i : ℝ) / den + 1 / den := add_div _ _ _
    rw [identity] at hdiff
    linarith

theorem namedInputsConsistent :
    HistogramInput Unit 16 (fun _ _ => 0) ∧
      Computable mockCoordinates ∧ (∀ p, (mockSeed p).IsHermitian ∧ ‖mockSeed p‖ ≤ 1/2) ∧
      StabilityInput mockVolume mockSeed 16 0 3 2 ∧ TwoWallBandInput mockVolume mockSeed 16 0 3 2 :=
  ⟨histogramConsistency 16, mockCoordinates_primrec.to_comp, mockSeed_bound, mockStable, mockTwoWall⟩

end
end PlanarGap
