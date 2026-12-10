import PlanarGap.Definitions

/-! Generated comparator statements. Run scripts/gen_challenge.py to regenerate. -/
namespace PlanarGap
open RobustGap Nat.Partrec.Code
open scoped Matrix.Norms.L2Operator
noncomputable section
variable {q D : ℕ} {ι : ℕ → Type} [∀ L, Fintype (ι L)] [∀ L, DecidableEq (ι L)]

theorem interpreter_spec : RunsUniversal interpreter := by sorry

theorem stoppedWithin_sound {σ : Type} (step : σ → Option σ) :
    ∀ k start, stoppedWithin step k start = true → (StateTransition.eval step start).Dom := by sorry

theorem stoppedWithin_complete {σ : Type} (step : σ → Option σ) {x : σ}
    (h : (StateTransition.eval step x).Dom) : ∃ K, ∀ k ≥ K, stoppedWithin step k x = true := by sorry

theorem terminalAnswer_correct {k p : ℕ} (h : terminalAnswer k p = true) : halts p := by sorry

theorem terminalAnswer_eventually (p : ℕ) :
    ∃ K, ∀ k ≥ K, terminalAnswer k p = true ↔ halts p := by sorry

theorem haltingUndecidable : ¬ ComputablePred halts := by sorry

theorem register_selects {K j p : ℕ} (hj : j ≤ K) (hp : 0 < p) (hK : p ≤ K) :
    (register K j (K - p)).1 = p ↔ j = p := by sorry

theorem register_answer (K j t : ℕ) : (register K j t).2 = terminalAnswer K j := by sorry

theorem threshold_primrec (C₀ : ℕ) : Primrec (threshold C₀) := by sorry

theorem selectorGapDen_primrec : Primrec selectorGapDen := by sorry

theorem sizeParam_primrec (C₀ : ℕ) : Primrec (sizeParam C₀) := by sorry

theorem levelSide_step (C₀ L k : ℕ) :
    levelSide C₀ L (k + 1) = levelSide C₀ L k / zoom C₀ k := by sorry

theorem level_terminates (C₀ L : ℕ) : levelSide C₀ L L = 0 := by sorry

theorem address_in_macro {C₀ : ℕ} (hC : 16 ≤ C₀) (p : ℕ) :
    address C₀ p < period C₀ (p + 1) := by sorry

theorem answer_in_macro {C₀ : ℕ} (hC : 16 ≤ C₀) : tap C₀ 0 2 < zoom C₀ 0 := by sorry

theorem selectorGap_eq (a : ℕ) : selectorGap a = 1 / (selectorGapDen a : ℝ) := by sorry

theorem selector_excess (a j n w : ℕ) (bonus first : Bool) (hj : 0 < j) (hn : n ≤ j)
    (hwall : 0 < n → n < j → 1 ≤ w) (hzero : n = 0 → first = false)
    (hone : n = j → first = true) :
    selectorGap a * (Nat.dist n (idealOnes a j bonus) : ℝ) ≤
      selectorEnergy a n w bonus first - idealEnergy a j bonus := by sorry

theorem computableCountershift {q D : ℕ} (e : BoxCfg q 3 2 ≃ Fin D) (V : SquareTable q)
    (hV : HasTableName e V) (small : ‖V‖ < (radius : ℝ)) (C₀ scale c d : ℕ) :
    ∃ column : ℕ → ℕ, Computable column ∧
      ∀ p, ‖V - paperList e radius (column p)‖ < tolerance C₀ scale c d p := by sorry

theorem decode_checked (e : BoxCfg q 3 2 ≃ Fin D) (j : ℕ) :
    decodeTable e (checkedCoordinates D j) = paperList e radius j := by sorry

theorem familyExact (e : BoxCfg q 3 2 ≃ Fin D) (seed : ℕ → Coordinates) (hc : Computable seed) :
    ExactFamily e (family e (decodeTable e ∘ seed)) := by sorry

theorem familyBound (e : BoxCfg q 3 2 ≃ Fin D) (T : ℕ → SquareTable q)
    (hT : ∀ p, (T p).IsHermitian ∧ ‖T p‖ ≤ 1 / 2) (n : ℕ) :
    (family e T n).IsHermitian ∧ ‖family e T n‖ < 5 / 8 := by sorry

theorem noSeparatorOfReduction {ι : ℕ → Type} [∀ L, Fintype (ι L)] [∀ L, DecidableEq (ι L)]
    (Vol : ∀ L, SquareTable q → Matrix (ι L) (ι L) ℂ) (F : ℕ → SquareTable q)
    (V : SquareTable q) (index : ℕ → ℕ) (h : IndexReduction Vol F V index) :
    ¬ HasDecidableSeparator (gappedSetVia Vol F V) (gaplessSetVia Vol F V) := by sorry

theorem indexReduction {ι : ℕ → Type} [∀ L, Fintype (ι L)] [∀ L, DecidableEq (ι L)]
    (Vol : ∀ L, SquareTable q → Matrix (ι L) (ι L) ℂ) (e : BoxCfg q 3 2 ≃ Fin D)
    (T : ℕ → SquareTable q) (C₀ scale c d : ℕ) (spectra : SeedSpectra Vol T C₀ scale c d)
    (V : SquareTable q) (hV : V.IsHermitian) (name : HasTableName e V)
    (small : ‖V‖ < (radius : ℝ)) :
    ∃ index, IndexReduction Vol (family e T) V index := by sorry

theorem openSquareInseparability (e : BoxCfg q 3 2 ≃ Fin D) (seed : ℕ → Coordinates)
    (hc : Computable seed) (C₀ scale c d : ℕ)
    (bounds : ∀ p, (decodeTable e (seed p)).IsHermitian ∧ ‖decodeTable e (seed p)‖ ≤ 1 / 2)
    (spectra : SeedSpectra (fun L h => volumeHam q 3 2 L h) (decodeTable e ∘ seed) C₀ scale c d) :
    ∃ F : ℕ → SquareTable q, ExactFamily e F ∧
      (∀ n, (F n).IsHermitian ∧ ‖F n‖ < 1) ∧
      ∀ V : SquareTable q, V.IsHermitian → HasTableName e V → ‖V‖ < (radius : ℝ) →
        ∃ index, IndexReduction (fun L h => volumeHam q 3 2 L h) F V index ∧
          ¬ HasDecidableSeparator (gappedSet F V) (gaplessSet F V) := by sorry

theorem observationPeriod_polynomial (C₀ : ℕ) :
    ∃ C : ℕ, 0 < C ∧ ∀ r, observationPeriod C₀ r ≤ C * (1 + r) ^ 3 := by sorry

theorem histogramConsistency (C₀ : ℕ) : HistogramInput Unit C₀ (fun _ _ => 0) := by sorry

theorem bareTable_hermitian {C₀ q : ℕ} {α : Type} [DecidableEq α] (rule : LetterRule α)
    (e : ProgramSite C₀ α ≃ Fin q) (p M : ℕ) : (bareTable rule e p M).IsHermitian := by sorry

theorem bareTable_entryValue {A C₀ q : ℕ} (rule : LetterRule (Fin A))
    (alphabet : ProgramSite C₀ (Fin A) ≃ Fin q) (p M : ℕ) (x y : BoxCfg q 3 2) :
    bareTable rule alphabet p M x y = ((physicalEntryCounts rule alphabet M x y).value C₀ p : ℂ) := by sorry

theorem entryDenominator_pos (a : ℕ) : 0 < entryDenominator a := by sorry

theorem seedDenominator_pos (C₀ scale p : ℕ) : 0 < seedDenominator C₀ scale p := by sorry

theorem seedNumerators_le (c : SeedCounts) (a : ℕ) :
    c.positiveNumerator a + c.negativeNumerator a ≤ entryDenominator a * c.mass := by sorry

theorem seedValue_eq_fraction (c : SeedCounts) (C₀ p : ℕ) :
    c.value C₀ p =
      ((c.positiveNumerator (threshold C₀ p) : ℝ) - c.negativeNumerator (threshold C₀ p)) /
        entryDenominator (threshold C₀ p) := by sorry

theorem bareSeed_norm_bound {A C₀ q : ℕ} (rule : LetterRule (Fin A))
    (alphabet : ProgramSite C₀ (Fin A) ≃ Fin q) (M p : ℕ) :
    ‖bareTable rule alphabet p M‖ ≤ (bareSeedBound rule alphabet M : ℝ) := by sorry

theorem physicalScale_large {A C₀ q : ℕ} (rule : LetterRule (Fin A))
    (alphabet : ProgramSite C₀ (Fin A) ≃ Fin q) (M : ℕ) :
    2 * bareSeedBound rule alphabet M ≤ 2 ^ physicalScale rule alphabet M := by sorry

theorem scaledSeed_hermitian {A C₀ q : ℕ} (rule : LetterRule (Fin A))
    (alphabet : ProgramSite C₀ (Fin A) ≃ Fin q) (M scale p : ℕ) :
    (scaledSeed rule alphabet M scale p).IsHermitian := by sorry

theorem scaledSeed_norm_bound {A C₀ q : ℕ} (rule : LetterRule (Fin A))
    (alphabet : ProgramSite C₀ (Fin A) ≃ Fin q) (M p : ℕ) :
    ‖scaledSeed rule alphabet M (physicalScale rule alphabet M) p‖ ≤ 1 / 2 := by sorry

theorem seedCoordinates_primrec {A C₀ q D : ℕ} (rule : LetterRule (Fin A))
    (alphabet : ProgramSite C₀ (Fin A) ≃ Fin q) (e : BoxCfg q 3 2 ≃ Fin D) (M scale : ℕ) :
    Primrec (seedCoordinates rule alphabet e M scale) := by sorry

theorem seedCoordinates_realizes {A C₀ q D : ℕ} (rule : LetterRule (Fin A))
    (alphabet : ProgramSite C₀ (Fin A) ≃ Fin q) (e : BoxCfg q 3 2 ≃ Fin D) (M p : ℕ) :
    decodeTable e (seedCoordinates rule alphabet e M (physicalScale rule alphabet M) p) =
      scaledSeed rule alphabet M (physicalScale rule alphabet M) p := by sorry

theorem physicalSeed_verified {A C₀ q D : ℕ} (rule : LetterRule (Fin A))
    (alphabet : ProgramSite C₀ (Fin A) ≃ Fin q) (e : BoxCfg q 3 2 ≃ Fin D) (M : ℕ) :
    ∃ seed : ℕ → Coordinates, Computable seed ∧
      decodeTable e ∘ seed = scaledSeed rule alphabet M (physicalScale rule alphabet M) ∧
      ∀ p, 0 < (seed p).1 ∧ (decodeTable e (seed p)).IsHermitian ∧ ‖decodeTable e (seed p)‖ ≤ 1 / 2 := by sorry

theorem seedSpectraOfBandInputs (Vol : ∀ L, SquareTable q → Matrix (ι L) (ι L) ℂ)
    (T : ℕ → SquareTable q) (C₀ scale c d : ℕ)
    (stable : StabilityInput Vol T C₀ scale c d)
    (band : TwoWallBandInput Vol T C₀ scale c d) : SeedSpectra Vol T C₀ scale c d := by sorry

theorem namedInputsConsistent :
    HistogramInput Unit 16 (fun _ _ => 0) ∧
      Computable mockCoordinates ∧ (∀ p, (mockSeed p).IsHermitian ∧ ‖mockSeed p‖ ≤ 1/2) ∧
      StabilityInput mockVolume mockSeed 16 0 3 2 ∧ TwoWallBandInput mockVolume mockSeed 16 0 3 2 := by sorry

theorem inseparabilityFromSpectralInputs {q D : ℕ} (e : BoxCfg q 3 2 ≃ Fin D)
    (seed : ℕ → Coordinates) (hc : Computable seed) (C₀ scale c d : ℕ)
    (bounds : ∀ p, (decodeTable e (seed p)).IsHermitian ∧ ‖decodeTable e (seed p)‖ ≤ 1 / 2)
    (stable : StabilityInput (fun L h => volumeHam q 3 2 L h) (decodeTable e ∘ seed) C₀ scale c d)
    (band : TwoWallBandInput (fun L h => volumeHam q 3 2 L h) (decodeTable e ∘ seed) C₀ scale c d) :
    ∃ F : ℕ → SquareTable q, ExactFamily e F ∧
      (∀ n, (F n).IsHermitian ∧ ‖F n‖ < 1) ∧
      ∀ V : SquareTable q, V.IsHermitian → HasTableName e V → ‖V‖ < (radius : ℝ) →
        ∃ index, IndexReduction (fun L h => volumeHam q 3 2 L h) F V index ∧
          ¬ HasDecidableSeparator (gappedSet F V) (gaplessSet F V) := by sorry

theorem inseparabilityFromLocalTable {A C₀ q D : ℕ} (rule : LetterRule (Fin A))
    (alphabet : ProgramSite C₀ (Fin A) ≃ Fin q) (e : BoxCfg q 3 2 ≃ Fin D)
    (M c d : ℕ) :
    let scale := physicalScale rule alphabet M
    let T := scaledSeed rule alphabet M scale
    let F := family e T
    HistogramInput (Fin A) C₀ (boardFaults rule) →
    (HistogramInput (Fin A) C₀ (boardFaults rule) →
      StabilityInput (fun L h => volumeHam q 3 2 L h) T C₀ scale c d) →
    TwoWallBandInput (fun L h => volumeHam q 3 2 L h) T C₀ scale c d →
    ExactFamily e F ∧ (∀ n, (F n).IsHermitian ∧ ‖F n‖ < 1) ∧
      ∀ V : SquareTable q, V.IsHermitian → HasTableName e V → ‖V‖ < (radius : ℝ) →
        ∃ index, IndexReduction (fun L h => volumeHam q 3 2 L h) F V index ∧
          ¬ HasDecidableSeparator (gappedSet F V) (gaplessSet F V) := by sorry

end
end PlanarGap
