import LocalField.Consistency
import LocalField.Moving
import LocalField.PhysicalReadout
import LocalField.TapeCompiler
import LocalField.TapeUniversality
import LocalField.StationPrinter
import LocalField.StationCleanup
import LocalField.DCharacter
import LocalField.StationTermination
import LocalField.StationBounds
import LocalField.SourceTape
import LocalField.StationRegisters
import LocalField.SourceROM
import LocalField.StationSelection
import LocalField.StationCorrespondence

import LocalField.BankSpecification
import LocalField.BankRowsGenerated
import LocalField.BankWalks
import LocalField.BankProjectionWalks
import LocalField.BankCounting
import LocalField.BankTermination
import LocalField.StationJobTermination
import LocalField.BankInstructions
import LocalField.BankCompression
import LocalField.PurePowerRouting
import LocalField.BankSettling

import LocalField.RearProjections
import LocalField.BankSeedRouting
import LocalField.BankParity
import LocalField.BankLocalData

import LocalField.BankForest
import LocalField.BankComponents
import LocalField.BankPointPlacement

open scoped BigOperators Matrix.Norms.L2Operator
open RobustGap LocalField.StationSelection LocalField.StationSource LocalField.Lowering LocalField.Banks
open Polynomial
open LocalField.Lowering.Registers (code tapePC a b output)

namespace LocalField.Certified

noncomputable section

theorem anchoredVolume_constant (d R L : ℕ) (h : Table d R 3) :
    anchoredVolume d R L (constant h) = volumeHam d R 3 L h := by
  apply @LocalField.anchoredVolume_constant
  all_goals assumption

theorem movingInput {d R D : ℕ} (e : BoxCfg d R 3 ≃ Fin D)
    (h : ℕ → Table d R 3) (W : Field d R) (ρ : ℝ)
    (hH : ∀ n, (h n).IsHermitian) (hc : ComputableFamily e h)
    (hb : ∃ B : ℝ, ∀ n, ‖h n‖ ≤ B) (hW : HermitianField W) (hρ : 0 < ρ)
    (hstable : ∀ V, HermitianField V → InBall (V - W) ρ →
      GappedSet h V = GappedSet h W) :
    ComputablePred (fun n => n ∈ GappedSet h W) := by
  apply @LocalField.movingInput
  all_goals assumption

theorem computable_cell (S : ℕ → Bool) (hS : Computable S) : Computable₂ (cell S) := by
  apply @LocalField.computable_cell
  all_goals assumption

theorem cell_brackets (cap : ℝ) (S : ℕ → Bool) (u : ℕ) (x : ℝ)
    (hx : -cap ≤ x ∧ x ≤ cap)
    (high : ∀ q, x < priceAt cap q → S (queryIndex u q) = true)
    (low : ∀ q, priceAt cap q < x → S (queryIndex u q) = false) :
    ∀ k, cell S u k < denominator k ∧
      leftEndpoint cap k (cell S u k) ≤ x ∧ x ≤ leftEndpoint cap k (cell S u k + 1) := by
  apply @LocalField.cell_brackets
  all_goals assumption

theorem approxRoot_error (cap : RatCode) (S : ℕ → Bool) (u : ℕ) (x : ℝ)
    (hx : -cap.val ≤ x ∧ x ≤ cap.val)
    (high : ∀ q, x < priceAt cap.val q → S (queryIndex u q) = true)
    (low : ∀ q, priceAt cap.val q < x → S (queryIndex u q) = false) (k : ℕ) :
    |(approxRoot cap S u k).val - x| ≤ 2 * cap.val / 2 ^ k := by
  apply @LocalField.approxRoot_error
  all_goals assumption

theorem physicalRescale {d R : ℕ} (M : Material d R) (L : ℕ) (u q : ℝ) (V : Field d R)
    (hu : u ≠ 0) (hl : M.lambda ≠ 0) :
    (u / M.lambda : ℝ) • anchoredVolume d R L (constant (M.table u q) + V) =
      anchoredVolume d R L (constant (M.reference + M.transmission + q • M.framePrice) +
        u • ((M.lambda⁻¹ : ℝ) • V)) := by
  apply @LocalField.physicalRescale
  all_goals assumption

theorem paperCap_eq : paperCap.val = coupling ^ (2 * gradingRange) / 2 := by
  apply @LocalField.paperCap_eq
  all_goals assumption

theorem paperRadius_positive : 0 < paperRadius := by
  apply @LocalField.paperRadius_positive
  all_goals assumption

theorem paperRadius_dyadic :
    paperRadius = 1 / (2 : ℝ) ^ (8192 + largeExponent * (8 * gradingRange)) := by
  apply @LocalField.paperRadius_dyadic
  all_goals assumption

theorem computable_lagrangeWeight : Computable₂ lagrangeWeight := by
  apply @LocalField.computable_lagrangeWeight
  all_goals assumption

theorem computable_of_separator (cap : RatCode) (hc : cap.val ≤ 1) (Q : ℂ → ℂ)
    (hQ : LagrangeRemainder Q cap.val) (S : ℕ → Bool) (hS : Computable S)
    (hbound : ∀ u, -cap.val ≤ (Q (scaleAt u : ℝ)).re ∧ (Q (scaleAt u : ℝ)).re ≤ cap.val)
    (high : ∀ u q, (Q (scaleAt u : ℝ)).re < priceAt cap.val q → S (queryIndex u q) = true)
    (low : ∀ u q, priceAt cap.val q < (Q (scaleAt u : ℝ)).re → S (queryIndex u q) = false) :
    ComputableReal (Q 0).re := by
  apply @LocalField.computable_of_separator
  all_goals assumption

theorem lagrangeWeight_eq_basis (n i : ℕ) (hi : i ∈ Finset.range (n+1)) :
    (lagrangeWeight n i).val =
      (Lagrange.basis (Finset.range (n+1)) (node n) i).eval 0 := by
  apply @LocalField.lagrangeWeight_eq_basis
  all_goals assumption

theorem lagrangeRemainder_affine (x a B : ℝ) (hB : 0 ≤ B) (ha : |a| ≤ B*(3/5)) :
    LagrangeRemainder (fun z => (x : ℂ) + (a : ℂ)*z) B := by
  apply @LocalField.lagrangeRemainder_affine
  all_goals assumption

theorem lagrangeRemainder_of_holomorphic (Q : ℂ → ℂ) (B : ℝ)
    (hd : DifferentiableOn ℂ Q (Metric.ball 0 5))
    (hB : ∀ z, ‖z‖ < 5 → ‖Q z‖ ≤ B) : LagrangeRemainder Q B := by
  apply @LocalField.lagrangeRemainder_of_holomorphic
  all_goals assumption

theorem decodedBits (H : ℕ → Prop) (x : ℝ) (C : ReadoutCuts H x)
    (hx : ComputableReal x) : ComputablePred H := by
  apply @LocalField.decodedBits
  all_goals assumption

theorem blankCodeHalts_undecidable : ¬ ComputablePred blankCodeHalts := by
  apply @LocalField.blankCodeHalts_undecidable
  all_goals assumption

theorem cleanValue_noncomputable {x : ℝ} (C : ReadoutCuts blankCodeHalts x) :
    ¬ ComputableReal x := by
  apply @LocalField.cleanValue_noncomputable
  all_goals assumption

theorem tapeHead_cons (head tail : ℕ) : tapeHead (tapeCons head tail) = head := by
  apply @LocalField.tapeHead_cons
  all_goals assumption

theorem tapeTail_cons (head tail : ℕ) : tapeTail (tapeCons head tail) = tail := by
  apply @LocalField.tapeTail_cons
  all_goals assumption

theorem romStep_grows {code : Array RomOp} {s t : RomState} (hs : 0 < s.counter)
    (hstep : romNext code s = some t) : s.counter < t.counter := by
  apply @LocalField.romStep_grows
  all_goals assumption

theorem boundedRom_sound {code : Array RomOp} {M : ℕ} {s : RomState}
    (h : romAccepts code (some M) s) : romAccepts code none s := by
  apply @LocalField.boundedRom_sound
  all_goals assumption

theorem boundedRom_eventually {code : Array RomOp} {s : RomState}
    (h : romAccepts code none s) : ∃ M₀, ∀ M ≥ M₀, romAccepts code (some M) s := by
  apply @LocalField.boundedRom_eventually
  all_goals assumption

theorem stationTriple_progression (T n : ℕ) (hT : 1 ≤ T) :
    (stationTriple T n).1 = (stationTriple T n).2.1 + stationLength n ∧
      (stationTriple T n).2.1 = (stationTriple T n).2.2 + stationLength n := by
  apply @LocalField.stationTriple_progression
  all_goals assumption

theorem printer_capacity (l : ℕ) :
    romAccepts printerROM none (stationSeed l) ↔
      ∃ M₀, ∀ M ≥ M₀, romAccepts printerROM (some M) (stationSeed l) := by
  apply @LocalField.printer_capacity
  all_goals assumption

theorem unitMul_realizes (M d a : ℕ) (hd : 0 < d) (ha : 0 < a) (hM : a ≤ M) :
    UnitReaches (arithmeticStep (mulRow d) M) ⟨.scratch, a, 0⟩
      (if a * d ≤ M then ⟨.yes, a * d, 0⟩ else ⟨.no, a, 0⟩) := by
  apply @LocalField.unitMul_realizes
  all_goals assumption

theorem unitDiv_realizes (M d a : ℕ) (hd : 0 < d) (ha : 0 < a) (hM : a ≤ M) :
    UnitReaches (arithmeticStep (divRow d) M) ⟨.scratch, a, 0⟩
      (if d ∣ a then ⟨.yes, a / d, 0⟩ else ⟨.no, a, 0⟩) := by
  apply @LocalField.unitDiv_realizes
  all_goals assumption

theorem unitFloor_realizes (M d a : ℕ) (hd : 0 < d) (ha : 0 < a) (hM : a ≤ M) :
    UnitReaches (arithmeticStep (floorRow d) M) ⟨.scratch, a, 0⟩ ⟨.yes, a / d, 0⟩ := by
  apply @LocalField.unitFloor_realizes
  all_goals assumption

theorem jobDispatch_exact (rom : Array RomOp) (suffix : List JobMacro) (M : ℕ) (s : RomState) :
    jobDispatch rom.toList suffix M s =
      if rom[s.pc]? = some .halt then some ⟨jobAddress rom.toList rom.size, s.counter⟩
      else (boundedNext rom M s).map
        (fun t => ⟨jobAddress rom.toList t.pc, t.counter⟩) := by
  apply @LocalField.jobDispatch_exact
  all_goals assumption

theorem printerPrefix_realizes (M l a : ℕ) (hM : (stationSeed l).counter ≤ M) :
    UnitReaches (jobUnitStep (jobPrefix printerROM.toList) M)
      (jobUnitEntry 0 (stationSeed l).counter)
      (jobUnitEntry (jobAddress printerROM.toList printerROM.size) a) ↔
    ∃ t, UnitReaches (boundedNext printerROM M) (stationSeed l) t ∧
      printerROM[t.pc]? = some .halt ∧ t.counter = a := by
  apply @LocalField.printerPrefix_realizes
  all_goals assumption

theorem printerPrefix_fault (M l : ℕ) (hM : (stationSeed l).counter ≤ M)
    (reject : ¬romAccepts printerROM (some M) (stationSeed l)) :
    ∃ a, UnitReaches (jobUnitStep (jobPrefix printerROM.toList) M)
      (jobUnitEntry 0 (stationSeed l).counter) ⟨.drainN, a, 0⟩ := by
  apply @LocalField.printerPrefix_fault
  all_goals assumption

theorem stationProjection_residues (T ell : ℕ) (he : 0 < ell) (hT : 2 ≤ T)
    (h5 : T % (4 * 5 ^ ell) = 4 * 5 ^ (ell - 1))
    (h7 : T % (3 * 7 ^ ell) = 1 + 3 * 7 ^ (ell - 1)) :
    (∃ u, 0 < u ∧ 2 ^ T - 1 = u * 5 ^ ell ∧ ¬5 ∣ u ∧ ¬7 ∣ u) ∧
    (∃ u, 0 < u ∧ 2 ^ T - 2 = u * 7 ^ ell ∧ ¬7 ∣ u ∧ ¬5 ∣ u) := by
  apply @LocalField.stationProjection_residues
  all_goals assumption

theorem stationJob_realizes (M l T ell : ℕ) (variant : Fin 3) (e : ℕ → ℕ)
    (hM : (stationSeed l).counter ≤ M) (hT : 2 ≤ T) (ready : ProjectionReady variant T ell)
    (halt : ∃ t, UnitReaches (boundedNext printerROM M) (stationSeed l) t ∧
      printerROM[t.pc]? = some .halt ∧
      t.counter = (2 ^ T * 19 ^ ell) * cleanupProduct cleanupPrimes e)
    (fit : (2 ^ T * 19 ^ ell) * cleanupProduct cleanupPrimes e ≤ M) :
    UnitReaches (jobUnitStep (fullStationJob variant) M)
      (jobUnitEntry 0 (stationSeed l).counter)
      (jobUnitEntry (fullStationJob variant).length ((2 ^ T - variant.val) * 2 ^ ell)) :=
  LocalField.stationJob_realizes M l T ell variant e hM hT ready halt fit

theorem stationJob_sound (M l a : ℕ) (variant : Fin 3) (hM : (stationSeed l).counter ≤ M)
    (h : UnitReaches (jobUnitStep (fullStationJob variant) M)
      (jobUnitEntry 0 (stationSeed l).counter) (jobUnitEntry (fullStationJob variant).length a)) :
    romAccepts printerROM (some M) (stationSeed l) := by
  apply @LocalField.stationJob_sound
  all_goals assumption

theorem stationJob_at_halt (M l : ℕ) (variant : Fin 3) (t : RomState)
    (hM : (stationSeed l).counter ≤ M)
    (run : UnitReaches (boundedNext printerROM M) (stationSeed l) t)
    (halt : printerROM[t.pc]? = some .halt) {T ell : ℕ}
    (outT : t.counter.factorization 2 = T) (outEll : t.counter.factorization 19 = ell)
    (hT : 2 ≤ T) (he : 0 < ell)
    (h5 : T % (4 * 5 ^ ell) = 4 * 5 ^ (ell - 1))
    (h7 : T % (3 * 7 ^ ell) = 1 + 3 * 7 ^ (ell - 1)) :
    UnitReaches (jobUnitStep (fullStationJob variant) M)
      (jobUnitEntry 0 (stationSeed l).counter)
      (jobUnitEntry (fullStationJob variant).length ((2 ^ T - variant.val) * 2 ^ ell)) :=
  LocalField.stationJob_at_halt M l variant t hM run halt outT outEll hT he h5 h7

theorem stationJob_eventually (l : ℕ) (t : RomState)
    (run : UnitReaches (romNext printerROM) (stationSeed l) t)
    (halt : printerROM[t.pc]? = some .halt) {T ell : ℕ}
    (outT : t.counter.factorization 2 = T) (outEll : t.counter.factorization 19 = ell)
    (hT : 2 ≤ T) (he : 0 < ell)
    (h5 : T % (4 * 5 ^ ell) = 4 * 5 ^ (ell - 1))
    (h7 : T % (3 * 7 ^ ell) = 1 + 3 * 7 ^ (ell - 1)) :
    ∃ M₀, ∀ M ≥ M₀, ∀ variant : Fin 3,
      UnitReaches (jobUnitStep (fullStationJob variant) M)
        (jobUnitEntry 0 (stationSeed l).counter)
        (jobUnitEntry (fullStationJob variant).length ((2 ^ T - variant.val) * 2 ^ ell)) :=
  LocalField.stationJob_eventually l t run halt outT outEll hT he h5 h7

theorem dCharacter_kernel (x z : Bool) (K : ChargePair → ChargePair → ℂ)
    (leftX : ∀ p q, K (!p.1, p.2) (!q.1, q.2) = signScalar z * K p q)
    (leftZ : ∀ p q, signScalar (Bool.xor p.1 q.1) * K p q = signScalar x * K p q)
    (bothX : ∀ p q, K (flipPair p) (flipPair q) = K p q)
    (bothZ : ∀ p q, signScalar (Bool.xor (Bool.xor p.1 q.1) (Bool.xor p.2 q.2)) * K p q = K p q) :
    ∃ a : ℂ, ∀ p q, K p q = a * pauliEntry x z p.1 q.1 * pauliEntry x z p.2 q.2 := by
  apply @LocalField.dCharacter_kernel
  all_goals assumption

theorem dBell_character (x z sx sz : Bool) (p : ChargePair) :
    signScalar (z && p.1) * signScalar (z && p.2) *
      conformingBell sx sz (Bool.xor p.1 x, Bool.xor p.2 x) =
    signScalar (Bool.xor (x && sx) (z && sz)) * conformingBell sx sz p := by
  apply @LocalField.dBell_character
  all_goals assumption

theorem dFusion_ranks : Module.finrank ℂ commonFusion = 4 ∧
    Module.finrank ℂ separateFusion = 1 := by
  apply @LocalField.dFusion_ranks
  all_goals assumption

theorem checkUnitRows_terminates (roles : List ArithmeticRole)
    (rows : ArithmeticRole → Option ArithmeticRow) (cert : ArithmeticRole → UnitCertificate)
    (checked : checkUnitRows roles rows cert = true)
    (M : ℕ) (s : ArithmeticState) (inside : UnitInSquare M s) (valid : s.role ∈ roles) :
    ∃ t, UnitReaches (arithmeticStep rows M) s t ∧ arithmeticStep rows M t = none := by
  apply @LocalField.checkUnitRows_terminates
  all_goals assumption

theorem unitMul_terminates (M d : ℕ) (s : ArithmeticState) (hd : 0 < d)
    (inside : UnitInSquare M s) (legal : legalMulRole d s.role) :
    ∃ t, UnitReaches (arithmeticStep (mulRow d) M) s t ∧
      arithmeticStep (mulRow d) M t = none := by
  apply @LocalField.unitMul_terminates
  all_goals assumption

theorem unitDivision_terminates (floor : Bool) (M d : ℕ) (s : ArithmeticState) (hd : 0 < d)
    (inside : UnitInSquare M s) (legal : legalDivRole d floor s.role) :
    ∃ t, UnitReaches (arithmeticStep (divisionRows floor d) M) s t ∧
      arithmeticStep (divisionRows floor d) M t = none := by
  apply @LocalField.unitDivision_terminates
  all_goals assumption

theorem threeProjection_hamming {Point Column : Type} [DecidableEq Column]
    (project : Fin 3 → Point → Column)
    (intended missing extra : Finset Point) (failures errors : Finset (Fin 3 × Column))
    (injective : ∀ j, Set.InjOn (project j) (↑missing : Set Point))
    (wrong : ∀ p ∈ extra, p ∉ intended)
    (unique : ∀ p, (∀ j, (j, project j p) ∈ projectionEntries project intended) → p ∈ intended)
    (cover : projectionEntries project missing ⊆
      (extra.biUnion (pointHits project intended) ∪ failures) ∪ errors) :
    3 * missing.card ≤ 2 * extra.card + failures.card + errors.card := by
  apply @LocalField.threeProjection_hamming
  all_goals assumption

theorem ordinaryTier_bound (D E U : ℚ) (hD : 0 ≤ D) (hU : 0 ≤ U)
    (errors : E ≤ D + 6 * U) : (D + E) / 8 - 8 * U ≤ D := by
  apply @LocalField.ordinaryTier_bound
  all_goals assumption

theorem comparisonTier_bound (D E U missing extra : ℚ)
    (hD : 0 ≤ D) (hU : 0 ≤ U) (hw : 0 ≤ extra)
    (cover : 3 * missing ≤ 2 * extra + D + 6 * U)
    (errors : E ≤ missing + extra + D) :
    (D + E) / 8 - 8 * U ≤ extra - missing + 16 * D := by
  apply @LocalField.comparisonTier_bound
  all_goals assumption

theorem cascade_debits (B : ℚ) (n : ℕ) (E : ℕ → ℚ) :
    (∑ r ∈ Finset.range (n + 1), B ^ (n - r) * E r) =
      (B - 1) * (∑ r ∈ Finset.range (n + 1), B ^ (n - r) * priorErrors E r) +
        priorErrors E (n + 1) := by
  apply @LocalField.cascade_debits
  all_goals assumption

theorem cascade_tier_bound (n : ℕ) (D E cost : ℕ → ℚ)
    (hD : ∀ r, 0 ≤ D r) (hE : ∀ r, 0 ≤ E r)
    (h : ∀ r, (D r + E r) / 8 - 8 * priorErrors E r ≤ cost r) :
    (∑ r ∈ Finset.range (n + 1), (65536 : ℚ) ^ (n - r) * (D r + E r)) / 16 ≤
      ∑ r ∈ Finset.range (n + 1), (65536 : ℚ) ^ (n - r) * cost r := by
  apply @LocalField.cascade_tier_bound
  all_goals assumption

theorem peelTapeCell_exact (t : ℕ) :
    peelTapeCell t = (tapeHead t, tapeTail t) := by
  apply @LocalField.peelTapeCell_exact
  all_goals assumption

theorem sourceFetch_exact (t pc : ℕ) : sourceFetch t pc = instructionAt t pc := by
  apply @LocalField.sourceFetch_exact
  all_goals assumption

theorem sourceInstruction_exact (t pc : ℕ) :
    sourceInstruction t pc = twoCounterInstruction t pc := by
  apply @LocalField.sourceInstruction_exact
  all_goals assumption

theorem sourceTapeHalts_iff (t : ℕ) :
    CMAccepts (sourceInstruction t) 0 0 0 ↔ physicalBlankHalts t := by
  apply @LocalField.sourceTapeHalts_iff
  all_goals assumption

theorem registerNext_exact (s : RomState) (hs : 0 < s.counter) :
    registerNext printerROM (registerView s) = (romNext printerROM s).map registerView :=
  LocalField.registerNext_exact s hs

theorem stationSeed_registerView (l : ℕ) :
    registerView (stationSeed l) = (0, fun p => if p = 7 then l else 0) :=
  LocalField.stationSeed_registerView l

theorem registerAccepts_exact (l : ℕ) :
    romAccepts printerROM none (stationSeed l) ↔
      ∃ t : RegisterState, UnitReaches (registerNext printerROM)
        (0, fun p => if p = 7 then l else 0) t ∧ printerROM[t.1]? = some .halt :=
  LocalField.registerAccepts_exact l

theorem printerROM_source (l : ℕ) (P : Lowering.UserFile → Prop) :
    (∃ t, UnitReaches (romNext printerROM) (stationSeed l) t ∧
        printerROM[t.pc]? = some .halt ∧
        P (fun p => t.counter.factorization (primeOperand (Lowering.User.reg p)))) ↔
    ∃ s, StateTransition.Reaches Lowering.sourceNext (sourceSeed l) s ∧
      Lowering.SourceHalted Lowering.sourceProgram s ∧ P s.2 :=
  LocalField.printerROM_source l P

theorem seedExponent_brackets (i : ℕ) (hi : 0 < i) :
    11 ^ (i - 1) < 7 ^ seedExponent i ∧ 7 ^ seedExponent i ≤ 11 ^ i :=
  LocalField.StationSelection.seedExponent_brackets i hi

theorem recoverSeedIndex (i j : ℕ) (hi : 0 < i) (hj : 0 < j) :
    (11 ^ (j - 1) < 7 ^ seedExponent i ∧ 7 ^ seedExponent i ≤ 11 ^ j) ↔ j = i :=
  LocalField.StationSelection.recoverSeedIndex i j hi hj

theorem seedExponent_strictMono : StrictMono seedExponent :=
  LocalField.StationSelection.seedExponent_strictMono

theorem leastExponent_spec (n lower : ℕ) :
    ExponentSpec n lower (leastExponent n lower) :=
  LocalField.StationSelection.leastExponent_spec n lower

theorem leastExponent_le {n lower T : ℕ} (h : ExponentSpec n lower T) :
    leastExponent n lower ≤ T :=
  LocalField.StationSelection.leastExponent_le h

theorem cursor_tier_bounds (i : ℕ) :
    preceding (cursor i).tier < i + 1 ∧ i + 1 ≤ preceding ((cursor i).tier + 1) ∧
      ((cursor i).remaining = 1 ↔ i + 1 = preceding ((cursor i).tier + 1)) :=
  LocalField.StationSelection.cursor_tier_bounds i

theorem sourceSelection_reaches (i : ℕ) :
    ∃ t, Run (sourceSeed (seedExponent (i + 1))) (Labels.selected, t) ∧
      SelectedRegisters t (cursor i) :=
  LocalField.StationSource.sourceSelection_reaches i

theorem sourceInterpreter_success (s : UserFile) (fixed : InterpreterConstants s)
    (P : ℕ → ℕ → Prop) :
    SourceSuccess (Labels.fetch, s) (fun t => P (t output) (t LocalField.Lowering.Registers.ell)) ↔
      RobustGap.CMAccepts (sourceInstruction (s code)) (s tapePC) (s a) (s b) ∧
        P (s output) (s LocalField.Lowering.Registers.ell) :=
  LocalField.StationSource.sourceInterpreter_success s fixed P

theorem stationROM_selection (i : ℕ) (P : ℕ → ℕ → Prop) :
    (∃ t, UnitReaches (romNext printerROM) (stationSeed (seedExponent (i + 1))) t ∧
        printerROM[t.pc]? = some .halt ∧ P (t.counter.factorization 2) (t.counter.factorization 19)) ↔
      SelectedAccepts i ∧ P (cursor i).output (ell (cursor i).tier) :=
  LocalField.stationROM_selection i P

theorem stationJob_selected_sound (i M col : ℕ) (j : Fin 3)
    (hM : (stationSeed (seedExponent (i + 1))).counter ≤ M)
    (run : UnitReaches (jobUnitStep (fullStationJob j) M)
      (jobUnitEntry 0 (stationSeed (seedExponent (i + 1))).counter)
      (jobUnitEntry (fullStationJob j).length col)) :
    SelectedAccepts i ∧ col = (2 ^ (cursor i).output - j.val) * stationLength (cursor i).tier :=
  LocalField.stationJob_selected_sound i M col j hM run

theorem stationJob_selected_eventually (i : ℕ) (h : SelectedAccepts i) :
    ∃ M₀, ∀ M ≥ M₀, ∀ j : Fin 3,
      UnitReaches (jobUnitStep (fullStationJob j) M)
        (jobUnitEntry 0 (stationSeed (seedExponent (i + 1))).counter)
        (jobUnitEntry (fullStationJob j).length
          ((2 ^ (cursor i).output - j.val) * stationLength (cursor i).tier)) :=
  LocalField.stationJob_selected_eventually i h

theorem station_selected_at_capacity (i M : ℕ)
    (hM : (stationSeed (seedExponent (i + 1))).counter ≤ M)
    (halted : romAccepts printerROM (some M) (stationSeed (seedExponent (i + 1)))) :
    SelectedAccepts i ∧ 2 ^ (cursor i).output * stationLength (cursor i).tier ≤ M ∧
      ∀ j : Fin 3, UnitReaches (jobUnitStep (fullStationJob j) M)
        (jobUnitEntry 0 (stationSeed (seedExponent (i + 1))).counter)
        (jobUnitEntry (fullStationJob j).length
          ((2 ^ (cursor i).output - j.val) * stationLength (cursor i).tier)) :=
  LocalField.station_selected_at_capacity i M hM halted

theorem axes_inverse (axes : Axes) (M : ℕ) {p : Site} (h : InCube M p) :
    axes.toGlobal M (axes.toLocal M p) = p :=
  LocalField.Banks.axes_inverse axes M h

theorem faultSite_recedes (bank : Bank) (M column : ℕ) (p : Site)
    (h : faultSite bank M column = some p) : p.2.1 = M ∨ p.2.2 = M :=
  LocalField.Banks.faultSite_recedes bank M column p h

theorem copyFace_locations (M column : ℕ) :
    yesSite .ordinate M column = (0, column, M) ∧
    yesSite .turn M column = (column, 0, M) ∧
    yesSite .seed M column = (column, 0, 0) ∧
    yesSite .far0 M column = (column, 0, M) ∧
    yesSite .far1 M column = (column, M, M) :=
  LocalField.Banks.copyFace_locations M column

theorem comparison_no_fault_occupation (j : Fin 3) (M column : ℕ) :
    faultSite (.up j) M column = none ∧ faultSite (.down j) M column = none :=
  LocalField.Banks.comparison_no_fault_occupation j M column

theorem bankBindings_exact (b : Bank) : emittedBinding b = paperBinding b :=
  LocalField.Banks.bankBindings_exact b

theorem bankRouting_exact (g : Graph) : emittedRouting g = routingProgram g :=
  LocalField.Banks.bankRouting_exact g

theorem bank_targets_present (g : Graph) : TargetsPresent (emittedRouting g) :=
  LocalField.Banks.bank_targets_present g

theorem direct_realizes (M a : ℕ) :
    Walk (emittedRouting .direct) M (entry (.row 0) a 0) (entry .yes a 0) :=
  LocalField.Banks.direct_realizes M a

theorem takeY_realizes (M a b : ℕ) :
    Walk (emittedRouting .takeY) M (entry (.row 0) a b) (entry .yes a 0) :=
  LocalField.Banks.takeY_realizes M a b

theorem transfer_walks_terminate (M : ℕ) (s : UnitState) :
    Terminates (emittedRouting .direct) M s ∧ Terminates (emittedRouting .takeY) M s :=
  LocalField.Banks.transfer_walks_terminate M s

theorem projection_walks_terminate (M : ℕ) (j : Fin 3) (s : UnitState) :
    Terminates (emittedRouting (.plus j)) M s ∧ Terminates (emittedRouting (.minus j)) M s :=
  LocalField.Banks.projection_walks_terminate M j s

theorem plus_realizes (M a b : ℕ) (j : Fin 3) (fit : a + j.val * b ≤ M) :
    Walk (emittedRouting (.plus j)) M (entry (.row 0) a b) (entry .yes (a + j.val * b) 0) :=
  LocalField.Banks.plus_realizes M a b j fit

theorem minus_realizes (M a b : ℕ) (j : Fin 3) (fit : j.val * b ≤ a) :
    Walk (emittedRouting (.minus j)) M (entry (.row 0) a b) (entry .yes (a - j.val * b) 0) :=
  LocalField.Banks.minus_realizes M a b j fit

theorem plus_overflow (M a b : ℕ) (j : Fin 3) (inside : a ≤ M)
    (outside : M < a + j.val * b) :
    ∃ c, Walk (emittedRouting (.plus j)) M (entry (.row 0) a b) (entry .fault c 0) :=
  LocalField.Banks.plus_overflow M a b j inside outside

theorem minus_overflow (M a b : ℕ) (j : Fin 3) (outside : a < j.val * b) :
    ∃ c, Walk (emittedRouting (.minus j)) M (entry (.row 0) a b) (entry .fault c 0) :=
  LocalField.Banks.minus_overflow M a b j outside

theorem seed_transfer (M power : ℕ) (cap : power ≤ M) :
    Walk (emittedRouting .takeY) M (entry (.row 0) power 0) (entry .yes power 0) ∧
    Walk (emittedRouting (.plus 1)) M (entry (.row 0) 0 power) (entry .yes power 0) ∧
    Walk (emittedRouting .direct) M (entry (.row 0) power 0) (entry .yes power 0) :=
  LocalField.Banks.seed_transfer M power cap

theorem count_report (M u : ℕ) (hu : 0 < u) (cap : affine u ≤ M) :
    Walk (emittedRouting .count) M (entry (.row 0) u 0)
      (entry (if saturationExponent 11 M (affine u) / 16 % 2 = 0 then .fault else .yes) u 0) :=
  LocalField.Banks.count_report M u hu cap

theorem move_report (M u : ℕ) (j : Fin 3) (hu : 0 < u) (cap : affine u + j.val ≤ M) :
    Walk (emittedRouting (.move j)) M (entry (.row 0) u 0)
      (entry .yes ((affine u + j.val) * 7 ^ saturationExponent 7 M (affine u + j.val)) 0) :=
  LocalField.Banks.move_report M u j hu cap

theorem count_walks_terminate (M : ℕ) (s : UnitState)
    (ha : s.a ≤ M) (hb : s.b ≤ M) (valid : EmittedRole (emittedRouting .count) s) :
    Terminates (emittedRouting .count) M s :=
  LocalField.Banks.count_walks_terminate M s ha hb valid

theorem move_walks_terminate (M : ℕ) (j : Fin 3) (s : UnitState)
    (ha : s.a ≤ M) (hb : s.b ≤ M) (valid : EmittedRole (emittedRouting (.move j)) s) :
    Terminates (emittedRouting (.move j)) M s :=
  LocalField.Banks.move_walks_terminate M j s ha hb valid

theorem bin_scan_terminates (M pc a b : ℕ) (r : ArithmeticRole)
    (ha : a ≤ M) (hb : b ≤ M) (lo : 68 ≤ pc) (hi : pc ≤ 100)
    (valid : EmittedRole binRows ⟨.row pc r, a, b⟩) :
    Terminates binRows M ⟨.row pc r, a, b⟩ :=
  LocalField.Banks.bin_scan_terminates M pc a b r ha hb lo hi valid

theorem bin_walks_terminate (M : ℕ) (s : UnitState)
    (ha : s.a ≤ M) (hb : s.b ≤ M) (valid : EmittedRole binRows s) :
    Terminates binRows M s :=
  LocalField.Banks.bin_walks_terminate M s ha hb valid

theorem routing_walks_terminate (graph : Graph) (M : ℕ) (s : UnitState)
    (nonstation : ∀ j, graph ≠ .station j) (ha : s.a ≤ M) (hb : s.b ≤ M)
    (valid : EmittedRole (emittedRouting graph) s) :
    Terminates (emittedRouting graph) M s :=
  LocalField.Banks.routing_walks_terminate graph M s nonstation ha hb valid

theorem job_prefix_roles_terminate (rom : Array RomOp) (closed : romClosed rom)
    (suffix : List JobMacro) (M address a b : ℕ) (r : ArithmeticRole)
    (inside : address < (jobPrefix rom.toList).length) (ha : a ≤ M) (hb : b ≤ M)
    (valid : EmittedJobRole (jobPrefix rom.toList ++ suffix) ⟨.row address r, a, b⟩)
    (cleanup : ∀ a b, a ≤ M → b ≤ M → JobTerminates (jobPrefix rom.toList ++ suffix) M
      ⟨.row (jobPrefix rom.toList).length .scratch, a, b⟩) :
    JobTerminates (jobPrefix rom.toList ++ suffix) M ⟨.row address r, a, b⟩ :=
  LocalField.job_prefix_roles_terminate rom closed suffix M address a b r inside ha hb valid cleanup

theorem station_job_walks_terminate (variant : Fin 3) (M : ℕ) (s : JobUnitState)
    (ha : s.a ≤ M) (hb : s.b ≤ M) (valid : EmittedJobRole (fullStationJob variant) s) :
    JobTerminates (fullStationJob variant) M s :=
  LocalField.station_job_walks_terminate variant M s ha hb valid

theorem station_full_walks_terminate (variant : Fin 3) (M : ℕ) (s : JobUnitState)
    (ha : s.a ≤ M) (hb : s.b ≤ M) (valid : EmittedJobRole (fullStationJob variant) s) :
    ∃ t, UnitReaches (jobStepWithY (fullStationJob variant) M) s t ∧
      jobStepWithY (fullStationJob variant) M t = none :=
  LocalField.station_full_walks_terminate variant M s ha hb valid

theorem station_walks_reach_drains (variant : Fin 3) (M : ℕ) (s : JobUnitState)
    (ha : s.a ≤ M) (hb : s.b ≤ M) (valid : EmittedJobRole (fullStationJob variant) s)
    (vertex : JobVertex (fullStationJob variant) s) :
    ∃ t, UnitReaches (jobStepWithY (fullStationJob variant) M) s t ∧ t.b = 0 ∧
      (t.role = .drainN ∨ t.role = .row (fullStationJob variant).length .scratch) :=
  LocalField.station_walks_reach_drains variant M s ha hb valid vertex

theorem bank_instructions_settle (bank : Bank) (role : BankRole) {n M N : ℕ} {p : Site}
    (box : InCube n p) (hm : n < M) (hn : n < N) :
    globalBankStep bank M p role = globalBankStep bank N p role :=
  LocalField.Banks.bank_instructions_settle bank role box hm hn

theorem ideal_bank_data_settles (faults : ℕ → Bank → Site → Prop)
    (authorized : ∀ M b p, faults M b p → ∃ col, faultSite b M col = some p) (n : ℕ) :
    ∃ cap, ∀ M ≥ cap, ∀ b p, InCube n p →
      (routedY M b p ↔ routedY cap b p) ∧
      (sourceSign M b p ↔ sourceSign cap b p) ∧
      (comparisonSign M b p ↔ comparisonSign cap b p) ∧
      (routedFront M p.1 p.2.1 ↔ idealFront p.1 p.2.1) ∧
      (sourceDomain (paperBinding b) M p ↔ sourceDomain (paperBinding b) cap p) ∧
      ¬ faults M b p ∧
      (∀ r, globalBankStep b M p r = globalBankStep b cap p r) :=
  LocalField.Banks.ideal_bank_data_settles faults authorized n

theorem bin_prefix (M u i : ℕ) (hu : 0 < u) (sat : Saturated 11 M (affine u) (16 * i)) :
    Walk binRows M (entry (.row 0) u 0) (entry (.row 68) (binStart u i) 0) :=
  LocalField.Banks.bin_prefix M u i hu sat

theorem scan_first_change (M u target : ℕ)
    (hu : 0 < u) (lower : u ≤ target) (fit : affine (target + 1) ≤ M)
    (skip : ∀ j, u ≤ j → j < target → scanParity M j = scanParity M (j + 1))
    (hit : scanParity M target ≠ scanParity M (target + 1)) :
    Walk binRows M (entry (.row 68) u 0) (entry .yes target 0) :=
  LocalField.Banks.scan_first_change M u target hu lower fit skip hit

theorem bin_mark_exact (M u : ℕ) (hu : 0 < u) :
    groupCount M u % 2 ≠ groupCount M (u + 1) % 2 ↔
      ∃ i, Eligible M i ∧ inputBin M i = u :=
  LocalField.Banks.bin_mark_exact M u hu

theorem bin_report (M i : ℕ) (eligible : Eligible M i) :
    Walk (emittedRouting .bin) M (entry (.row 0) (inputBin M i) 0)
      (entry .yes (outputBin M i) 0) :=
  LocalField.Banks.bin_report M i eligible

theorem move_report_exact (M i : ℕ) (j : Fin 3) (eligible : Eligible M i) :
    Walk (emittedRouting (.move j)) M (entry (.row 0) (outputBin M i) 0)
      (entry .yes ((affine (outputBin M i) + j.val) * 7 ^ StationSelection.seedExponent i) 0) :=
  LocalField.Banks.move_report_exact M i j eligible

theorem stageExponent_increases (i : ℕ) : (cursor i).output + 100 < (cursor (i + 1)).output :=
  LocalField.Banks.stageExponent_increases i

theorem column_strictMono (j : Fin 3) : StrictMono (column j) :=
  LocalField.Banks.column_strictMono j

theorem no_mixed_front_progression (i j k : ℕ)
    (h : column 0 i + column 2 k = 2 * column 1 j) : i = j ∧ j = k :=
  LocalField.Banks.no_mixed_front_progression i j k h

theorem job_columns_settle (seedMark : ℕ → ℕ → Prop) (seeds : EventualSeedMarks seedMark) (n : ℕ) :
    ∃ cap, ∀ M ≥ cap, ∀ (j : Fin 3) (x : ℕ), x ≤ n →
      (PrintedAt seedMark M j x ↔ IdealAt j x) :=
  LocalField.Banks.job_columns_settle seedMark seeds n

theorem idealFront_exact (x y : ℕ) :
    FrontAt IdealAt x y ↔ ∃ i, SelectedAccepts i ∧ x = stationX i ∧ y = stationK i :=
  LocalField.Banks.idealFront_exact x y

theorem front_points_settle (seedMark : ℕ → ℕ → Prop) (seeds : EventualSeedMarks seedMark) (n : ℕ) :
    ∃ cap, ∀ M ≥ cap, ∀ x ≤ n, ∀ y,
      (FrontAt (PrintedAt seedMark M) x y ↔
        ∃ i, SelectedAccepts i ∧ x = stationX i ∧ y = stationK i) :=
  LocalField.Banks.front_points_settle seedMark seeds n

theorem moving_faults_absent (bits : ℕ → Bank → Site → Prop)
    (authorized : ∀ M b p, bits M b p → ∃ col, faultSite b M col = some p)
    {n M : ℕ} (far : n < M) (b : Bank) (p : Site) (inside : InCube n p) :
    ¬ bits M b p :=
  LocalField.Banks.moving_faults_absent bits authorized far b p inside

theorem rear_column_injective (M : ℕ) (j : Fin 3) {i k : ℕ}
    (hi : Eligible M i) (hk : Eligible M k)
    (eq : rearColumn M j i = rearColumn M j k) : i = k :=
  LocalField.Banks.rear_column_injective M j hi hk eq

theorem rear_progression_exact (M i j k : ℕ)
    (hi : Eligible M i) (hj : Eligible M j) (hk : Eligible M k)
    (eq : rearColumn M 0 i + rearColumn M 2 k = 2 * rearColumn M 1 j) :
    i = j ∧ j = k :=
  LocalField.Banks.rear_progression_exact M i j k hi hj hk eq

theorem count_bit_exact (M u : ℕ) (hu : 0 < u) :
    CountBit M u ↔ groupCount M u % 2 = 1 :=
  LocalField.Banks.count_bit_exact M u hu

theorem bin_sources_exact (M u : ℕ) :
    BinMarked M u ↔ ∃ i, Eligible M i ∧ inputBin M i = u :=
  LocalField.Banks.bin_sources_exact M u

theorem bin_contribution_exact (M u v : ℕ) :
    BinContribution M u v ↔ ∃ i, Eligible M i ∧ inputBin M i = u ∧ outputBin M i = v :=
  LocalField.Banks.bin_contribution_exact M u v

theorem bin_contribution_unique {M u w v : ℕ}
    (a : BinContribution M u v) (b : BinContribution M w v) : u = w :=
  LocalField.Banks.bin_contribution_unique a b

theorem move_contribution_exact (M : ℕ) (j : Fin 3) (v x : ℕ) :
    MoveContribution M j v x ↔ ∃ i, Eligible M i ∧ outputBin M i = v ∧ rearColumn M j i = x :=
  LocalField.Banks.move_contribution_exact M j v x

theorem move_contribution_unique {M u v x : ℕ} {j : Fin 3}
    (a : MoveContribution M j u x) (b : MoveContribution M j v x) : u = v :=
  LocalField.Banks.move_contribution_unique a b

theorem rear_list_exact (M : ℕ) (j : Fin 3) (x : ℕ) :
    RearList M j x ↔ ∃ i, Eligible M i ∧ rearColumn M j i = x :=
  LocalField.Banks.rear_list_exact M j x

theorem rear_points_exact (M x y : ℕ) :
    RearAt M x y ↔ ∃ i, Eligible M i ∧ x = rearColumn M 0 i ∧ y = seedPower i :=
  LocalField.Banks.rear_points_exact M x y

theorem seed_contribution_exact (M x y seed : ℕ) :
    SeedContribution M x y seed ↔ RearAt M x y ∧ seed = y :=
  LocalField.Banks.seed_contribution_exact M x y seed

theorem seed_contribution_unique {M x y x' y' a : ℕ}
    (left : SeedContribution M x y a) (right : SeedContribution M x' y' a) : x = x' ∧ y = y' :=
  LocalField.Banks.seed_contribution_unique left right

theorem routed_seed_exact (M seed : ℕ) :
    RoutedSeed M seed ↔ ∃ i, Eligible M i ∧ seed = seedPower i :=
  LocalField.Banks.routed_seed_exact M seed

theorem routed_seed_eventually (i : ℕ) (hi : 0 < i) :
    ∃ cap, ∀ M ≥ cap, RoutedSeed M (seedPower i) :=
  LocalField.Banks.routed_seed_eventually i hi

theorem routed_front_settles (n : ℕ) :
    ∃ cap, ∀ M ≥ cap, ∀ x ≤ n, ∀ y,
      (FrontAt (PrintedAt (fun M i => RoutedSeed M (seedPower (i + 1))) M) x y ↔
        ∃ i, SelectedAccepts i ∧ x = stationX i ∧ y = stationK i) :=
  LocalField.Banks.routed_front_settles n

theorem parity_single_source {α : Type} (sources : Finset α)
    (unique : ∀ x ∈ sources, ∀ y ∈ sources, x = y) :
    sources.card % 2 = 1 ↔ sources.Nonempty :=
  LocalField.Banks.parity_single_source sources unique

theorem comparison_minimum {Point Column : Type} [DecidableEq Point] [DecidableEq Column]
    (project : Fin 3 → Point → Column)
    (intended observed : Finset Point) (failed : Finset (Fin 3 × Column))
    (injective : ∀ j, Set.InjOn (project j) (↑intended : Set Point))
    (unique : ∀ p, (∀ j, (j, project j p) ∈ projectionEntries project intended) → p ∈ intended)
    (charge : ∀ j c, columnParity project observed j c ≠ columnParity project intended j c →
      (j, c) ∈ failed)
    (price : observed.card + 16 * failed.card ≤ intended.card) :
    observed = intended :=
  LocalField.Banks.comparison_minimum project intended observed failed injective unique charge price

theorem seed_columns_settle (n : ℕ) :
    ∃ cap, ∀ M ≥ cap, ∀ x ≤ n, (RoutedSeed M x ↔ IdealSeed x) :=
  LocalField.Banks.seed_columns_settle n

theorem local_guards_settle (axes : Axes) (test : Test) (j : Fin 3)
    {n M M' : ℕ} (far : n < M) (far' : n < M') {p : Site} (inside : InCube n p) :
    test.holds M (localCoord (axes.toLocal M p) j) ↔
      test.holds M' (localCoord (axes.toLocal M' p) j) :=
  LocalField.Banks.local_guards_settle axes test j far far' inside

theorem source_domains_settle (bank : Bank) {n M M' : ℕ}
    (far : n < M) (far' : n < M') {p : Site} (inside : InCube n p) :
    sourceDomain (paperBinding bank) M p ↔ sourceDomain (paperBinding bank) M' p :=
  LocalField.Banks.source_domains_settle bank far far' inside

theorem routed_Y_settles (yes : ℕ → Bank → Site → Prop) (normal : NormalY yes) (n : ℕ) :
    ∃ cap, ∀ M ≥ cap, ∀ b p, InCube n p → (yes M b p ↔ IdealY b p) :=
  LocalField.Banks.routed_Y_settles yes normal n

theorem routed_box_settles (yes faults : ℕ → Bank → Site → Prop) (normal : NormalY yes)
    (authFault : ∀ M b p, faults M b p → ∃ c, faultSite b M c = some p) (n : ℕ) :
    ∃ cap, ∀ M ≥ cap,
      (∀ b p, InCube n p → (yes M b p ↔ IdealY b p) ∧ ¬ faults M b p) ∧
      (∀ b p, InCube n p → (sourceDomain (paperBinding b) M p ↔ sourceDomain (paperBinding b) cap p)) ∧
      (∀ x ≤ n, ∀ y, (FrontAt (PrintedAt (fun M i => RoutedSeed M (seedPower (i + 1))) M) x y ↔
        ∃ i, SelectedAccepts i ∧ x = stationX i ∧ y = stationK i)) :=
  LocalField.Banks.routed_box_settles yes faults normal authFault n

theorem ideal_printer_local_settles (n : ℕ) :
    ∃ cap, ∀ M ≥ cap, ∀ b p, InCube n p →
      (routedY M b p ↔ routedY cap b p) ∧
      (sourceSign M b p ↔ sourceSign cap b p) ∧
      (comparisonSign M b p ↔ comparisonSign cap b p) ∧
      (routedFront M p.1 p.2.1 ↔ idealFront p.1 p.2.1) :=
  LocalField.Banks.ideal_printer_local_settles n

theorem terminal_component_exact {V : Type} {step : V → Option V} {root : V}
    (stop : step root = none) (x : V) :
    WeakComponent step x root ↔ StateTransition.Reaches step x root :=
  LocalField.Banks.terminal_component_exact stop x

theorem rooted_functional_tree {V : Type} [Finite V] (step : V → Option V) (root : V)
    (stop : step root = none) (reaches : ∀ x, StateTransition.Reaches step x root) :
    (functionalGraph step).IsTree :=
  LocalField.Banks.rooted_functional_tree step root stop reaches

theorem terminating_functional_acyclic {V : Type} (step : V → Option V)
    (terminates : ∀ x, ∃ root, StateTransition.Reaches step x root ∧ step root = none) :
    (functionalGraph step).IsAcyclic :=
  LocalField.Banks.terminating_functional_acyclic step terminates

theorem terminal_component_tree {V : Type} (step : V → Option V) (root : V)
    (stop : step root = none) : (functionalGraph (componentStep step root)).IsTree :=
  LocalField.Banks.terminal_component_tree step root stop

theorem terminal_tree_unique {V : Type} (step : V → Option V) (s : V)
    (termination : ∃ t, StateTransition.Reaches step s t ∧ step t = none) :
    ∃! t, WeakComponent step s t ∧ step t = none ∧
      (functionalGraph (componentStep step t)).IsTree :=
  LocalField.Banks.terminal_tree_unique step s termination

theorem routing_terminal_forest (graph : Graph) (M : ℕ) (s : UnitState)
    (nonstation : ∀ j, graph ≠ .station j) (ha : s.a ≤ M) (hb : s.b ≤ M)
    (valid : EmittedRole (emittedRouting graph) s) :
    HasTerminalTree (unitStep (emittedRouting graph) M) s :=
  LocalField.Banks.routing_terminal_forest graph M s nonstation ha hb valid

theorem station_terminal_forest (variant : Fin 3) (M : ℕ) (s : JobUnitState)
    (ha : s.a ≤ M) (hb : s.b ≤ M) (valid : EmittedJobRole (fullStationJob variant) s) :
    HasTerminalTree (jobStepWithY (fullStationJob variant) M) s :=
  LocalField.Banks.station_terminal_forest variant M s ha hb valid

theorem routing_walks_reach_drains (graph : Graph) (M : ℕ) (s : UnitState)
    (nonstation : ∀ j, graph ≠ .station j) (ha : s.a ≤ M) (hb : s.b ≤ M)
    (valid : EmittedRole (emittedRouting graph) s) (vertex : RoutingVertex (emittedRouting graph) s) :
    ∃ t, Walk (emittedRouting graph) M s t ∧ t.b = 0 ∧ (t.role = .drainY ∨ t.role = .drainN) :=
  LocalField.Banks.routing_walks_reach_drains graph M s nonstation ha hb valid vertex

theorem finite_front_list_exact (M : ℕ) (j : Fin 3) (x : ℕ) :
    PrintedAt (fun N i => RoutedSeed N (seedPower (i + 1))) M j x ↔
      ∃ i, StationAtCapacity M i ∧ column j i = x :=
  LocalField.Banks.finite_front_list_exact M j x

theorem finite_front_points_exact (M x y : ℕ) :
    routedFront M x y ↔ ∃ i, StationAtCapacity M i ∧ x = stationX i ∧ y = stationK i :=
  LocalField.Banks.finite_front_points_exact M x y

theorem rear_point_placement (M : ℕ) (observed : Finset (FacePoint M))
    (failed : Finset (Fin 3 × Option ℕ))
    (charge : ∀ j c, columnParity (plusProjection M) observed j c ≠
      columnParity (plusProjection M) (rearPoints M) j c → (j, c) ∈ failed)
    (price : observed.card + 16 * failed.card ≤ (rearPoints M).card) :
    observed = rearPoints M :=
  LocalField.Banks.rear_point_placement M observed failed charge price

theorem front_point_placement (M : ℕ) (observed : Finset (FacePoint M))
    (failed : Finset (Fin 3 × Option ℕ))
    (charge : ∀ j c, columnParity (minusProjection M) observed j c ≠
      columnParity (minusProjection M) (frontPoints M) j c → (j, c) ∈ failed)
    (price : observed.card + 16 * failed.card ≤ (frontPoints M).card) :
    observed = frontPoints M :=
  LocalField.Banks.front_point_placement M observed failed charge price

theorem instructionAt_tape (instructions : List ℕ) (pc : ℕ) :
    instructionAt (tape instructions) pc = instructions[pc]?.getD 0 := by
  apply @LocalField.instructionAt_tape
  all_goals assumption

theorem encode_instruction_roundtrip (pc : ℕ) (i : CMInstr ℕ) (tail : ℕ) :
    twoCounterInstruction (tapeCons (encodeInstruction pc i) tail) 0 = encodedInstruction pc i := by
  apply @LocalField.encode_instruction_roundtrip
  all_goals assumption

theorem physicalBlankHalts_reduction :
    ∃ f : ℕ → ℕ, Computable f ∧ ∀ n, physicalBlankHalts (f n) ↔ blankCodeHalts n := by
  apply @LocalField.physicalBlankHalts_reduction
  all_goals assumption

theorem physicalBlankHalts_undecidable : ¬ ComputablePred physicalBlankHalts := by
  apply @LocalField.physicalBlankHalts_undecidable
  all_goals assumption

theorem rounded_error (x : RatCode) (k : ℕ) :
    |x.val - (rounded x k : ℝ) / 2^k| ≤ 1 / 2^k := by
  apply @LocalField.rounded_error
  all_goals assumption

theorem computable_material {d R D : ℕ} (M : Material d R) (e : BoxCfg d R 3 ≃ Fin D)
    (scaleConstant : RatCode) (hScale : M.lambda = scaleConstant.val)
    (A F : Fin D → Fin D → RatCode × RatCode)
    (hA : ∀ i j, (M.reference + M.transmission) (e.symm i) (e.symm j) =
      ⟨(A i j).1.val, (A i j).2.val⟩)
    (hF : ∀ i j, M.framePrice (e.symm i) (e.symm j) = ⟨(F i j).1.val, (F i j).2.val⟩) :
    ComputableFamily e M.family := by
  apply @LocalField.computable_material
  all_goals assumption

theorem seriesCut_error (H : ℕ → Prop) (ordinary : ℝ) (δ : ℕ → ℝ)
    (a : ℕ → RatCode) (w : ℕ → ℕ → RatCode) (p : ℕ → ℕ)
    (ha : ∀ k, |(a k).val - ordinary| ≤ 1/2^k)
    (hw : ∀ i k, |(w i k).val - δ i| ≤ 1/2^k) (n : ℕ) :
    |(seriesCut a w p (bitPrefix H n)).val - (prefixEnergy H ordinary δ n + δ n/2)| ≤
      1/2^p n := by
  apply @LocalField.seriesCut_error
  all_goals assumption

theorem printedFieldInseparability : PrintedFieldInseparability := by
  apply @LocalField.printedFieldInseparability
  all_goals assumption

theorem inseparabilityVia {d R : ℕ} {ι : ℕ → Type} [∀ L, Fintype (ι L)]
    [∀ L, DecidableEq (ι L)] (Vol : Volume d R ι) (M : Material d R)
    (f : Branch d R) (H : ℕ → Prop) (hH : ¬ ComputablePred H)
    (hcap : M.priceCap.val ≤ 1)
    (hExpansion : PerturbationExpansion M f)
    (hExchange : LongDistanceExchange Vol M f H)
    (V : Field d R) (hV : HermitianField V) (hball : InBall V M.radius) :
    ¬ HasDecidableSeparator (GappedSetVia Vol M.family V) (GaplessSetVia Vol M.family V) := by
  apply @LocalField.inseparabilityVia
  all_goals assumption

theorem everyLocalField : EveryLocalField := by
  apply @LocalField.everyLocalField
  all_goals assumption

theorem boundedComputableRobustFamily (A T F : Table paperSiteDim paperSide 3)
    (f : Branch paperSiteDim paperSide) (hc : (paperMaterial A T F).EffectiveFamily)
    (hb : (paperMaterial A T F).BoundedHermitian)
    (he : PerturbationExpansion (paperMaterial A T F) f)
    (hx : LongDistanceExchange (anchoredVolume paperSiteDim paperSide)
      (paperMaterial A T F) f blankCodeHalts) :
    BoundedComputableRobustFamily := by
  apply @LocalField.boundedComputableRobustFamily
  all_goals assumption

theorem interfacesSatisfiable : InterfacesSatisfiable := by
  apply @LocalField.interfacesSatisfiable
  all_goals assumption

end

end LocalField.Certified
