import ChainGap.SpectralInputs
import RobustGap.Witness

/-! Joint abstract model of the analytic interfaces. Its volume map uses
disjoint scalar neighborhoods and finite diagonal matrices. -/
namespace ChainGap
open RobustGap
open scoped Matrix.Norms.L2Operator ComplexOrder
noncomputable section

def center (p : ℕ) : ℝ := 1 / ((p : ℝ) + 2)
def mockPrecision (p : ℕ) : ℕ := 8 * (p + 2) ^ 2
def onlyCfg : BoxCfg 1 4 1 := fun _ => 0
def mockSeed (p : ℕ) : LocalTable 1 := Matrix.of fun _ _ => (center p : ℂ)

def Good (P : ℕ → Prop) (A : LocalTable 1) : Prop :=
  ∃ p, 0 < p ∧ P p ∧ |(A onlyCfg onlyCfg).re - center p| < epsilon mockPrecision p

open Classical in
def mockVolume (P : ℕ → Prop) (L : ℕ) (A : LocalTable 1) :
    Matrix (Fin (L + 2)) (Fin (L + 2)) ℂ :=
  if Good P A then Witness.gapM L else Witness.glessM L

private theorem mockTolerance_le (p : ℕ) : epsilon mockPrecision p ≤ tol 2 8 (p + 1) := by
  unfold epsilon tol
  have hp : mockPrecision p ≤ 2 ^ (mockPrecision p + 4) :=
    (Nat.le_add_right _ _).trans (Nat.lt_two_pow_self).le
  have h : (mockPrecision p : ℝ) ≤ (2 : ℝ) ^ (mockPrecision p + 4) := by exact_mod_cast hp
  apply one_div_le_one_div_of_le (by positivity)
  push_cast
  convert h using 1
  simp [mockPrecision]
  ring

private theorem mock_close (p : ℕ) {W : LocalTable 1} (h : ‖W‖ < epsilon mockPrecision p) :
    |((mockSeed p + W) onlyCfg onlyCfg).re - center p| < epsilon mockPrecision p := by
  simp only [Matrix.add_apply, mockSeed, Matrix.of_apply, Complex.add_re, Complex.ofReal_re,
    add_sub_cancel_left]
  exact (Complex.abs_re_le_norm _).trans_lt ((entry_norm_le W onlyCfg onlyCfg).trans_lt h)

private theorem mock_disjoint {p p' : ℕ} {x : ℝ} (hp : p ≠ p')
    (h : |x - center p| < epsilon mockPrecision p)
    (h' : |x - center p'| < epsilon mockPrecision p') : False := by
  suffices ∀ a b : ℕ, a < b →
    tol 2 8 (a + 1) + tol 2 8 (b + 1) ≤ |center a - center b| by
    have htri : |center p - center p'| ≤ |x - center p| + |x - center p'| := by
      rw [abs_sub_comm (center p) (center p')]
      convert abs_sub_le (center p') x (center p) using 1
      rw [abs_sub_comm (center p') x, add_comm]
    have hb := add_lt_add (h.trans_le (mockTolerance_le p)) (h'.trans_le (mockTolerance_le p'))
    rcases lt_or_gt_of_ne hp with hlt | hgt
    · exact (not_lt_of_ge (this p p' hlt)) (htri.trans_lt hb)
    · have hs := this p' p hgt
      rw [abs_sub_comm (center p') (center p), add_comm] at hs
      exact (not_lt_of_ge hs) (htri.trans_lt hb)
  intro a b hab
  have hsep := Witness.wT_sep (p := a + 1) (p' := b + 1) (by omega) (by omega)
  convert hsep using 1
  norm_num [Witness.wT, Witness.wscal_sub, Witness.norm_wscal, center, add_assoc]

private theorem mock_not_good {P : ℕ → Prop} {p : ℕ} {W : LocalTable 1}
    (hn : ¬ P p) (hW : ‖W‖ < epsilon mockPrecision p) : ¬ Good P (mockSeed p + W) := by
  rintro ⟨p', _, hh, hc⟩
  exact mock_disjoint (p := p) (p' := p') (fun he => hn (by rwa [he])) (mock_close p hW) hc

theorem mockStable (P : ℕ → Prop) :
    RelativeFormBound (mockVolume P) mockSeed mockPrecision P := by
  intro p hp yes
  obtain ⟨b, hb, L₀, stable⟩ := Witness.gapM_gapped
  refine ⟨b, hb, fun W _ hw => ⟨L₀, fun L hL => ?_⟩⟩
  have good : Good P (mockSeed p + W) := ⟨p, hp, yes, mock_close p hw⟩
  simpa only [mockVolume, ite_eq_left good] using stable L hL

theorem mockDense (P : ℕ → Prop) :
    DenseWindowTransfer (mockVolume P) mockSeed mockPrecision P := by
  intro p hp no W _ hw
  have bad := mock_not_good no hw
  refine ⟨1, one_pos, fun ε hε => ?_⟩
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
  refine ⟨n, fun L hL x hx => ?_⟩
  simp only [mockVolume, ite_eq_right bad] at hx ⊢
  have zero : eigAt (Witness.glessM L) 0 = 0 := by
    rw [Witness.glessM, Witness.eigAt_diagR _ (Witness.glessF_mono L) 0 (by omega)]
    simp [Witness.glessF]
  rw [zero, zero_add] at hx
  let den : ℝ := (L : ℝ) + 1
  have hd : 0 < den := by dsimp [den]; positivity
  let i := ⌊x * den⌋₊
  have hi : i ≤ L + 1 := Nat.floor_le_of_le
    (by simpa [den] using mul_le_of_le_one_left hd.le hx.2)
  let f := Witness.glessF L (⟨i, by omega⟩ : Fin (L + 2))
  refine ⟨f, ?_, ?_⟩
  · rw [Witness.glessM, specSet, Set.mem_setOf_eq, Witness.eigs_diagR, Multiset.mem_coe]
    exact List.mem_ofFn.mpr ⟨⟨i, by omega⟩, rfl⟩
  · change dist x ((i : ℝ) / den) ≤ ε
    rw [Real.dist_eq]
    have hl : (i : ℝ) ≤ x * den := Nat.floor_le (mul_nonneg hx.1 hd.le)
    have hu : x * den < (i : ℝ) + 1 := Nat.lt_floor_add_one _
    have hden : (n : ℝ) + 1 ≤ den := by
      dsimp [den]
      exact add_le_add_left (by exact_mod_cast hL) 1
    have hinv := (one_div_le_one_div_of_le (by positivity : 0 < (n : ℝ) + 1) hden).trans hn.le
    rw [abs_of_nonneg (sub_nonneg.mpr ((div_le_iff₀ hd).mpr hl))]
    have hdiff := (lt_div_iff₀ hd).mpr hu
    rw [add_div] at hdiff
    linarith

/-- In each selected seed neighborhood the reference and dressed
matrices coincide, so the relative inequality holds with a = 0. -/
theorem mockForm (P : ℕ → Prop) :
    FormBoundInput (mockVolume P) mockSeed mockPrecision (fun p L => mockVolume P L (mockSeed p)) := by
  classical
  intro p hp W hW hw
  have hzero : ‖(0 : LocalTable 1)‖ < epsilon mockPrecision p := by
    simpa using epsilon_pos mockPrecision p
  have eq (L : ℕ) : mockVolume P L (mockSeed p + W) = mockVolume P L (mockSeed p) := by
    by_cases yes : P p
    · have g₁ : Good P (mockSeed p + W) := ⟨p,hp,yes,mock_close p hw⟩
      have g₂ : Good P (mockSeed p) := ⟨p,hp,yes,by simpa only [add_zero] using mock_close p hzero⟩
      simp only [mockVolume, ite_eq_left g₁, ite_eq_left g₂]
    · have g₁ := mock_not_good yes hw
      have g₂ : ¬ Good P (mockSeed p) := by simpa only [add_zero] using mock_not_good yes hzero
      simp only [mockVolume, ite_eq_right g₁, ite_eq_right g₂]
  refine ⟨0, fun L _ => ?_⟩
  refine ⟨mockVolume P L (mockSeed p), 1, 0, 0, le_rfl, zero_lt_one, ?_, ?_, ?_, ?_, ?_⟩
  · simp
  · simp
  · simpa using eq L
  · simpa using (Matrix.PosSemidef.zero : Matrix.PosSemidef (0 : Matrix (Fin (L+2)) (Fin (L+2)) ℂ))
  · simpa using (Matrix.PosSemidef.zero : Matrix.PosSemidef (0 : Matrix (Fin (L+2)) (Fin (L+2)) ℂ))

theorem namedInputsConsistent (P : ℕ → Prop) :
    RegisterContraction Unit Unit
      (fun _ => (⊤ : Submodule ℂ (Matrix Unit Unit ℂ)))
      (fun _ => (⊤ : Submodule ℂ (Matrix Unit Unit ℂ))) (LinearMap.id) ∧
    SelectiveGap (1 : Matrix Unit Unit ℂ) 0 ⊤ ∧
    Compression (1 : Matrix Unit Unit ℂ) ⊤ ⊤ (1/4) ∧
    FormBoundInput (mockVolume P) mockSeed mockPrecision (fun p L => mockVolume P L (mockSeed p)) ∧
    RelativeFormBound (mockVolume P) mockSeed mockPrecision P ∧
    DenseWindowTransfer (mockVolume P) mockSeed mockPrecision P := by
  refine ⟨?_, ?_, ?_, mockForm P, mockStable P, mockDense P⟩
  · intro m A h
    exact Submodule.mem_top
  · intro A h
    simp
  · intro A h hA
    exact ⟨A, Submodule.mem_top, hA, le_rfl, by simp⟩

end
end ChainGap
