import LocalField.Material
import LocalField.Decoder
import LocalField.Contour

open scoped Matrix.Norms.L2Operator

namespace LocalField

open RobustGap

noncomputable section

abbrev Branch (d R : ℕ) := Field d R → ℂ → ℂ → ℂ

/-- Consequences of the uniform block expansion, anchored convergence and the price-root
argument. The root is bounded on the disk of FINAL.md §6.3.
The branch function is evaluated at the fixed physical assignment throughout. -/
def PerturbationExpansion {d R : ℕ} (M : Material d R) (f : Branch d R) : Prop :=
  ∀ V, HermitianField V → InBall V M.radius →
    ∃ Q : ℂ → ℂ,
      DifferentiableOn ℂ Q (Metric.ball 0 5) ∧
      (∀ z, ‖z‖ < 5 → ‖Q z‖ ≤ M.priceCap.val) ∧
      (∀ z, ‖z‖ < 5 → f V z (Q z) = 0) ∧
      (∀ u : ℝ, |u| < 5 → (Q u).im = 0) ∧
      (∀ u : ℝ, |u| < 5 → ∀ q : ℝ, -M.priceCap.val ≤ q → q ≤ M.priceCap.val →
        (f V u q).im = 0) ∧
      (∀ u : ℝ, |u| < 5 → StrictMonoOn (fun q : ℝ => (f V u q).re)
        (Set.Icc (-M.priceCap.val) M.priceCap.val))

/-- The spectral consequences of long-distance exchange and the clean readout. Positivity of
the two conditional flip costs and their covering capacity enter the strict sign implications.
The clean value is calibrated by effective rational cuts at the halting digits. -/
def LongDistanceExchange {d R : ℕ} {ι : ℕ → Type} [∀ L, Fintype (ι L)]
    [∀ L, DecidableEq (ι L)] (Vol : Volume d R ι) (M : Material d R)
    (f : Branch d R) (H : ℕ → Prop) : Prop :=
  ∃ x : ℝ, Nonempty (ReadoutCuts H x) ∧
    ∀ V, HermitianField V → InBall V M.radius →
      (∀ q : ℂ, f V 0 q = q - (x : ℂ)) ∧
      (∀ u q, 0 < (f V (scaleAt u : ℂ) (priceAt M.priceCap.val q : ℂ)).re →
        queryIndex u q ∈ GappedSetVia Vol M.family V) ∧
      (∀ u q, (f V (scaleAt u : ℂ) (priceAt M.priceCap.val q : ℂ)).re < 0 →
        queryIndex u q ∈ GaplessSetVia Vol M.family V)

/-- Conditional inseparability, stated directly for anchored open cubes and one field. -/
def EveryLocalField : Prop :=
  ∀ (A T F : Table paperSiteDim paperSide 3) (f : Branch paperSiteDim paperSide),
    let M := paperMaterial A T F
    M.EffectiveFamily → M.BoundedHermitian →
    PerturbationExpansion M f →
    LongDistanceExchange (anchoredVolume paperSiteDim paperSide) M f blankCodeHalts →
    ∀ V : Field paperSiteDim paperSide, HermitianField V → InBall V paperRadius →
      ¬ HasDecidableSeparator (GappedSet M.family V) (GaplessSet M.family V)

theorem inseparabilityVia {d R : ℕ} {ι : ℕ → Type} [∀ L, Fintype (ι L)]
    [∀ L, DecidableEq (ι L)] (Vol : Volume d R ι) (M : Material d R)
    (f : Branch d R) (H : ℕ → Prop) (hH : ¬ ComputablePred H)
    (hcap : M.priceCap.val ≤ 1)
    (hExpansion : PerturbationExpansion M f)
    (hExchange : LongDistanceExchange Vol M f H)
    (V : Field d R) (hV : HermitianField V) (hball : InBall V M.radius) :
    ¬ HasDecidableSeparator (GappedSetVia Vol M.family V) (GaplessSetVia Vol M.family V) := by
  rintro ⟨S, hS, hsHigh, hsLow⟩
  obtain ⟨Q, hhol, hbound, hroot, hreal, _, hmono⟩ := hExpansion V hV hball
  obtain ⟨x, ⟨cut⟩, h⟩ := hExchange
  obtain ⟨hclean, high, low⟩ := h V hV hball
  have huv (u : ℕ) : |scaleAt u| < 5 := by
    have hh := scaleAt_bounds u
    rw [abs_of_nonneg (by linarith)]
    linarith
  have hQreal (u : ℕ) : (Q (scaleAt u : ℂ)).im = 0 := hreal _ (huv u)
  have hQeq (u : ℕ) : ((Q (scaleAt u : ℂ)).re : ℂ) = Q (scaleAt u : ℂ) := by
    apply Complex.ext <;> simp [hQreal u]
  have hQbound (u : ℕ) :
      (Q (scaleAt u : ℂ)).re ∈ Set.Icc (-M.priceCap.val) M.priceCap.val := by
    apply abs_le.mp
    apply (Complex.abs_re_le_norm _).trans
    apply hbound
    simpa only [Complex.norm_real, Real.norm_eq_abs] using huv u
  have hc : 0 ≤ M.priceCap.val := by linarith [(hQbound 0).1, (hQbound 0).2]
  have hpbound (q : ℕ) : priceAt M.priceCap.val q ∈ Set.Icc
      (-M.priceCap.val) M.priceCap.val := priceAt_bounds _ hc q
  have hQzero (u : ℕ) : (f V (scaleAt u : ℂ) ((Q (scaleAt u : ℂ)).re : ℂ)).re = 0 := by
    rw [hQeq]
    have he := hroot (scaleAt u : ℂ) (by simpa only [Complex.norm_real, Real.norm_eq_abs] using huv u)
    simp [he]
  have hx : Q 0 = (x : ℂ) := by
    have hh := hroot 0 (by simp)
    rw [hclean] at hh
    exact sub_eq_zero.mp hh
  have hinterp := lagrangeRemainder_of_holomorphic Q M.priceCap.val hhol hbound
  have hCompute := computable_of_separator M.priceCap hcap Q hinterp S hS hQbound
    (fun u q hq => hsHigh _ (high u q (by
      have hh := hmono (scaleAt u) (huv u) (hQbound u) (hpbound q) hq
      simpa only [hQzero] using hh)))
    (fun u q hq => hsLow _ (low u q (by
      have hh := hmono (scaleAt u) (huv u) (hpbound q) (hQbound u) hq
      simpa only [hQzero] using hh)))
  rw [hx, Complex.ofReal_re] at hCompute
  exact hH (decodedBits H x cut hCompute)

theorem paperCap_le_one : paperCap.val ≤ 1 := by
  rw [paperCap, RatCode.val_frac, Nat.cast_one]
  apply (div_le_one (by positivity)).mpr
  exact le_add_of_nonneg_left (Nat.cast_nonneg _)

theorem everyLocalField : EveryLocalField := by
  unfold EveryLocalField
  dsimp only
  intro A T F f _ _ hp he V hv hb
  exact inseparabilityVia _ (paperMaterial A T F) f blankCodeHalts
    blankCodeHalts_undecidable paperCap_le_one hp he V hv hb

/-- The family, box dimensions and radius are chosen before the common assignment. -/
def BoundedComputableRobustFamily : Prop :=
  ∃ (d R D : ℕ) (e : BoxCfg d R 3 ≃ Fin D) (h : ℕ → Table d R 3) (j : ℕ),
    ComputableFamily e h ∧ (∀ n, (h n).IsHermitian ∧ ‖h n‖ ≤ 1) ∧
    ∀ V : Field d R, HermitianField V → InBall V (1 / (2 : ℝ)^j) →
      ¬ HasDecidableSeparator (GappedSet h V) (GaplessSet h V)

theorem boundedComputableRobustFamily (A T F : Table paperSiteDim paperSide 3)
    (f : Branch paperSiteDim paperSide) (hc : (paperMaterial A T F).EffectiveFamily)
    (hb : (paperMaterial A T F).BoundedHermitian)
    (he : PerturbationExpansion (paperMaterial A T F) f)
    (hx : LongDistanceExchange (anchoredVolume paperSiteDim paperSide)
      (paperMaterial A T F) f blankCodeHalts) :
    BoundedComputableRobustFamily := by
  obtain ⟨D, e, hComp⟩ := hc
  refine ⟨paperSiteDim, paperSide, D, e, (paperMaterial A T F).family,
    8192 + largeExponent * (8 * gradingRange), hComp, hb, ?_⟩
  intro V hV hball
  rw [← paperRadius_dyadic] at hball
  exact everyLocalField A T F f ⟨D, e, hComp⟩ hb he hx V hV hball

end

end LocalField

