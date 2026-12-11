import ChainGap.Finite
import ChainGap.Budgets
import ChainGap.Expressions
import ChainGap.SizeBounds
import ChainGap.WordVM
import ChainGap.RegisterFile
import ChainGap.CompilerExecution
import ChainGap.CheckedSource
import ChainGap.SourceSemantics
import ChainGap.LevelOneSource
import ChainGap.LevelOneExamples
import ChainGap.SlotActions
import ChainGap.SourceMoves
import ChainGap.CompilerShift
import ChainGap.PackedLayout
import ChainGap.DescriptorEncoding
import ChainGap.LevelOneClassChecks
import ChainGap.CompilerGet
import ChainGap.CheckedGet
import ChainGap.SourceEvaluation
import ChainGap.GetterCorrespondence
import ChainGap.WordRange
import ChainGap.IntegerOverflow
import ChainGap.RawHeadline
import ChainGap.CheckedCompilerImage
import ChainGap.Selector
import ChainGap.LocalAlgebra
import ChainGap.Machine
import ChainGap.Numbering
import ChainGap.Simulation
import ChainGap.Undecidable
import ChainGap.Affine
import ChainGap.WindowEncoding
import ChainGap.HeadPair
import ChainGap.PackedMatching
import ChainGap.QueryLifting
import ChainGap.RendererSymmetry
import ChainGap.SeedBounds
import ChainGap.SeedEncoding
import ChainGap.Radii
import ChainGap.Reduction
import ChainGap.SpectralInputs
import ChainGap.Theorem

/-! Generated statement wrappers. Run scripts/gen_challenge.py to regenerate. -/
namespace ChainGap.Audited
open ChainGap ChainGap.WordVM ChainGap.WordVM.CompilerIR RobustGap StateTransition
open ChainGap.WordVM.Source (lowerImage frames pieces ruleQuery levelOneExampleClaims evaluate evaluateProgram overflowingLabel)
open ChainGap.SourceMoves
open scoped Matrix.Norms.L2Operator Kronecker
noncomputable section
variable {q D : ℕ} {ι : ℕ → Type} [∀ L, Fintype (ι L)] [∀ L, DecidableEq (ι L)]
variable {α β J : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

theorem vertexCover {α β : Type*} [DecidableEq α] [DecidableEq β]
    (missing : Finset α) (events : Finset β) (incident : β → Finset α) (D : ℕ)
    (covers : missing ⊆ events.biUnion incident)
    (degree : ∀ e ∈ events, (incident e).card ≤ D) :
    missing.card ≤ events.card * D := by apply ChainGap.vertexCover <;> assumption

theorem disabilityCover {α : Type*} [DecidableEq α]
    (adj : α → Finset α) (D : ℕ) (degree : ∀ x, (adj x).card ≤ D)
    (noLoop : ∀ x, x ∉ adj x) (symm : ∀ x y, y ∈ adj x → x ∈ adj y)
    (events : Finset α) :
    ∃ cover ⊆ events,
      (∀ x ∈ events, ∀ y ∈ events, y ∈ adj x → x ∈ cover ∨ y ∈ cover) ∧
      cover.card ≤ D * events.card / (D + 1) := by apply ChainGap.disabilityCover <;> assumption

theorem eighteenGroups (r b offset length : ℕ)
    (hr : r + 12 ≤ b) (ho : offset < b) (hl : length ≤ r) :
    (offset + (length + 16 * b + 12) - 1) / b < 18 := by apply ChainGap.eighteenGroups <;> assumption

theorem eighteenContraction (m : ℕ) : 18 * m / 19 ≤ 100 * m / 101 := by apply ChainGap.eighteenContraction <;> assumption

theorem checkSlot (E slot r : ℕ) (hr : r < 8)
    (h : 5 + 8 * slot + r ≤ E + 12) :
    gateSlot E (5 + 8 * slot + r) = slot ∧ localPass E (5 + 8 * slot + r) = r := by apply ChainGap.checkSlot <;> assumption

theorem processingSlot (E slot r : ℕ) (hr : r < 8) :
    gateSlot E (E + 13 + 8 * slot + r) = slot ∧
      localPass E (E + 13 + 8 * slot + r) = r := by apply ChainGap.processingSlot <;> assumption

theorem slotRestoresPorts {α : Type*} (left middle right : α ≃ α) (gate : α → α) (x : α) :
    let setup := left.trans middle |>.trans right
    left.symm (middle.symm (right.symm (gate (right (middle (left x)))))) =
      setup.symm (gate (setup x)) := by exact ChainGap.slotRestoresPorts left middle right gate x

theorem alignmentClean (partner : ℕ → ℕ) (hinv : Function.Involutive partner)
    (x : ℕ) (side : Bool) :
    alignPair partner x side = (if side then partner x else x, 0) := by exact ChainGap.alignmentClean partner hinv x side

theorem blockIdentity (a b : ℂ) :
    let A : ℂ × ℂ := ((a - b) / 2, (b - a) / 2)
    alignedReadout a b = ((a - A.1, b - A.2), A) := by apply ChainGap.blockIdentity <;> assumption

theorem padField (L i : ℕ) (hL : 7 ≤ L) (hi : i < L) (s : SiteKind) :
    (s = prescribedKind L i → padCost L i s = 0) ∧
    (s ≠ prescribedKind L i → 1 ≤ padCost L i s) := by apply ChainGap.padField <;> assumption

theorem determinantBound (n : ℕ) (s : ℕ → ℝ) (Q B : ℝ)
    (hQ : 0 < Q) (hB : 0 < B)
    (positive : ∀ i, 0 ≤ s i) (bounded : ∀ i, s i ≤ B)
    (determinant : 1 ≤ Q ^ (n + 1) * ∏ i ∈ Finset.range (n + 1), s i) :
    1 / (Q ^ (n + 1) * B ^ n) ≤ s n := by apply ChainGap.determinantBound <;> assumption

theorem wordWidthBound (n : ℕ) : fieldWidth n ≤ n + 2 ^ 20 := by apply ChainGap.wordWidthBound <;> assumption

theorem localDimension_value : localDimension = 2 + 2 ^ 688387 := by apply ChainGap.localDimension_value <;> assumption

theorem historyBudget (n : ℕ) :
    let x := n + 2 ^ 20 + 1
    let W := 256 * fieldWidth (n+1)
    W + 512 + 2^16 * W + 4 * W + 2^46 * W * x^128 < volumeBudget n := by exact ChainGap.historyBudget n

theorem instructionBudget (n : ℕ) :
    let v := n + 2^20
    let W := 256 * fieldWidth n
    (2^16 * (4*v)^2)^12 * (2^12 * (1+W)^2) < sweepBudget n := by exact ChainGap.instructionBudget n

theorem volumeBudgetBound (n : ℕ) : volumeBudget n ≤ (n + 2^20)^150 := by apply ChainGap.volumeBudgetBound <;> assumption

theorem divRemLoop_correct (a b W : ℕ) (ha : a < 2 ^ W) (hb : 0 < b) :
    quotientLoop b W a 0 = (a % b, a / b) := by apply ChainGap.WordVM.divRemLoop_correct <;> assumption

theorem expressionLowering (W : ℕ) (regs : ℕ → ℕ) (expr : Expr)
    (range : comparisonRange W regs expr) :
    compiledEval W regs expr = sourceEval (2 ^ (W+1)) regs expr := by apply ChainGap.WordVM.expressionLowering <;> assumption

theorem blockFits (n : ℕ) : 2 ^ 16 * blockSize n < 2 ^ fieldWidth n := by apply ChainGap.blockFits <;> assumption

theorem wordFits (n : ℕ) : 256 * fieldWidth n ≤ (n + 2 ^ 20) ^ 2 := by apply ChainGap.wordFits <;> assumption

theorem nextWidth (n : ℕ) : fieldWidth (n + 1) ≤ 2 * fieldWidth n := by apply ChainGap.nextWidth <;> assumption

theorem period_primrec : Primrec period := by apply ChainGap.period_primrec <;> assumption

theorem leftLoop_correct (N k a : ℕ) (h : a < N) :
    leftLoop N k a = (a * 2 ^ k) % N := by apply ChainGap.WordVM.leftLoop_correct <;> assumption

theorem rightLoop_correct (k a : ℕ) : rightLoop k a = a / 2 ^ k := by apply ChainGap.WordVM.rightLoop_correct <;> assumption

theorem multiplyLoop_correct (N k a b acc : ℕ) (hb : b < 2 ^ k) :
    multiplyLoop N k a b acc = (acc + a * b) % N := by apply ChainGap.WordVM.multiplyLoop_correct <;> assumption

theorem quotientLoop_invariant (d k r q : ℕ) (hr : r < 2 ^ k * d) :
    (quotientLoop d k r q).1 < d ∧
      (quotientLoop d k r q).1 + (quotientLoop d k r q).2 * d = r + q * d := by apply ChainGap.WordVM.quotientLoop_invariant <;> assumption

theorem comparisonBit (half a b : ℕ) (ha : a < half) (hb : b < half) :
    (2 * half + a - b) % (2 * half) / half = if a < b then 1 else 0 := by apply ChainGap.WordVM.comparisonBit <;> assumption

theorem literalROM_size : words.size = 12757 := by apply ChainGap.WordVM.literalROM_size <;> assumption

theorem literalROM_wellFormed (address : ℕ) :
    ROM.validWord (rom address) := by apply ChainGap.WordVM.literalROM_wellFormed <;> assumption

theorem step_preserves_reserved (W : ℕ) {s t : State} (h : step W s = some t) :
    t.pc < 65536 ∧ t.reg 0 = s.reg 0 ∧ t.reg 1 = s.reg 1 := by apply ChainGap.WordVM.step_preserves_reserved <;> assumption

theorem run_add (W first rest : ℕ) (s : State) :
    run W (first + rest) s = run W rest (run W first s) := by apply ChainGap.WordVM.run_add <;> assumption

theorem fileStep_agrees (W : ℕ) (s : State) :
    fileStep W (asRegisterFile s) = (step W s).map asRegisterFile := by apply ChainGap.WordVM.fileStep_agrees <;> assumption

theorem runFile_agrees (W fuel : ℕ) (s : State) :
    runFile W fuel (asRegisterFile s) = asRegisterFile (run W fuel s) := by apply ChainGap.WordVM.runFile_agrees <;> assumption

theorem compilerFetch_agrees (address : Nat) :
    compilerFetch address = decode (rom address) := by apply ChainGap.WordVM.compilerFetch_agrees <;> assumption

theorem compilerLookup_agrees (address : Nat) :
    compilerLookup address = rom address := by apply ChainGap.WordVM.compilerLookup_agrees <;> assumption

theorem compilerStep_agrees (W : Nat) (s : State) :
    compilerStep W s = step W s := by apply ChainGap.WordVM.compilerStep_agrees <;> assumption

theorem compilerRun_agrees (W fuel : Nat) (s : State) :
    compilerRun W fuel s = run W fuel s := by apply ChainGap.WordVM.compilerRun_agrees <;> assumption

theorem compilerQuery_agrees (level name param label : Nat) :
    compilerQuery level name param label = query level name param label := by apply ChainGap.WordVM.compilerQuery_agrees <;> assumption

theorem sourceImage_agrees : lowerImage frames pieces = ROM.image.flatten := by apply ChainGap.WordVM.Source.sourceImage_agrees <;> assumption

theorem ruleQuery_agrees (level name param label : Nat) :
    ruleQuery level name param label = query level name param label := by apply ChainGap.WordVM.Source.ruleQuery_agrees <;> assumption

theorem simulatorQuery_agrees_source (width colour column : ℕ) :
    simulatorQuery width colour column =
      WordVM.Source.ruleQuery 1 (3 + 100 * (width - 1) + colour) 0 column := by apply ChainGap.simulatorQuery_agrees_source <;> assumption

theorem levelOne_move_checks_iff_source :
    LevelOneMoveChecks ↔
      ∀ (u : Fin 4) (colour : Fin 7), colour.val < colourCount (u.val + 1) →
        PackedMatching (25 * 43024)
          (WordVM.Source.ruleQuery 1 (3 + 100 * (u.val + 1 - 1) + colour.val) 0)
          (· < simulatorDimension ^ (u.val + 1)) := by apply ChainGap.levelOne_move_checks_iff_source <;> assumption

theorem levelOneIntegerExamples : levelOneExampleClaims := by apply ChainGap.WordVM.Source.levelOneIntegerExamples <;> assumption

theorem slotGate_involutive (gate : SlotGate) : Function.Involutive gate.apply := by apply ChainGap.SourceMoves.slotGate_involutive <;> assumption

theorem gateAtSlot_preservesPass (m slot opcode position : ℕ)
    (turn : Bool) (wire : ℕ → ℕ) (safe : ∀ port < 3, wire port ≠ 5) :
    (gateAtSlot m slot opcode position turn wire).preservesPass := by apply ChainGap.SourceMoves.gateAtSlot_preservesPass <;> assumption

theorem actData_involutive (processing : Bool) (gate : SlotGate)
    (safe : processing → gate.preservesPass) : Function.Involutive (actData processing gate) := by apply ChainGap.SourceMoves.actData_involutive <;> assumption

theorem actHadamard_fiber (m position : ℕ) (wire : ℕ → ℕ)
    (processing : Bool) (bits : SlotBits) (a b : Bool) :
    actData processing (gateAtSlot m 3 4 position true wire) bits = bits ∧
    actData processing (gateAtSlot m 3 4 position true wire) (replaceHead bits a b) =
      replaceHead bits a b ∧
    actHadamard 3 4 true processing (replaceHead bits a b) =
      actHadamard 3 4 true processing bits := by apply ChainGap.SourceMoves.actHadamard_fiber <;> assumption

theorem parkSwap_involutive (index : ℕ) : Function.Involutive (parkSwap index) := by apply ChainGap.SourceMoves.parkSwap_involutive <;> assumption

theorem withGuard_reverses {α : Type} (legal : α → Bool)
    (edit : α → Option (α × Bool)) (reverses : Reverses edit) :
    Reverses (withGuard legal edit) := by apply ChainGap.SourceMoves.withGuard_reverses <;> assumption

theorem enter_reverses (address : ℕ) : Reverses (enter address) := by apply ChainGap.SourceMoves.enter_reverses <;> assumption

theorem chooserEven_reverses : Reverses (changeChooser 0) := by apply ChainGap.SourceMoves.chooserEven_reverses <;> assumption

theorem chooserOdd_reverses : Reverses (changeChooser 1) := by apply ChainGap.SourceMoves.chooserOdd_reverses <;> assumption

theorem acquisitionStart (b address group : ℕ) (block : 3 ≤ b) (positive : 0 < address)
    (valid : 2 ≤ b * group + address) (first : relative b address group = 0) :
    address = 2 ∧ group = 0 := by apply ChainGap.SourceMoves.acquisitionStart <;> assumption

theorem exit_reverses (address supplied : ℕ) : Reverses (exit address supplied) := by apply ChainGap.SourceMoves.exit_reverses <;> assumption

theorem birth_reverses (b address : ℕ) : Reverses (birth b address) := by apply ChainGap.SourceMoves.birth_reverses <;> assumption

theorem acquisitionGroup (b a a' g g' : ℕ) (hb : 0 < b)
    (ha : 0 < a ∧ a ≤ b) (next : a' = a % b + 1)
    (hmin : 2 ≤ b * g + a) (hmin' : 2 ≤ b * g' + a')
    (consecutive : relative b a' g' = relative b a g + 1) :
    g' = g + if a = b then 1 else 0 := by apply ChainGap.SourceMoves.acquisitionGroup <;> assumption

theorem acquire_reverses (b address : ℕ) : Reverses (acquire b address) := by apply ChainGap.SourceMoves.acquire_reverses <;> assumption

theorem oddTurn_reverses (P : ℕ) (position : ℕ → ℕ) (act : ℕ → (ℕ × Bool) → (ℕ × Bool))
    (involutive : ∀ pass, Function.Involutive (act pass)) :
    Reverses (turn P 0 1 position act) := by apply ChainGap.SourceMoves.oddTurn_reverses <;> assumption

theorem evenTurn_reverses (P last : ℕ) (position : ℕ → ℕ)
    (act : ℕ → (ℕ × Bool) → (ℕ × Bool))
    (involutive : ∀ pass, Function.Involutive (act pass)) :
    Reverses (turn P last 0 position act) := by apply ChainGap.SourceMoves.evenTurn_reverses <;> assumption

theorem sweepLeft_reverses (adjacent : ℕ → ℕ → Prop) [DecidableRel adjacent]
    (transport : ℕ → ℕ → ℕ → ℕ → SweepData ≃ SweepData) :
    Reverses (sweep 1 adjacent transport) := by apply ChainGap.SourceMoves.sweepLeft_reverses <;> assumption

theorem sweepRight_reverses (adjacent : ℕ → ℕ → Prop) [DecidableRel adjacent]
    (transport : ℕ → ℕ → ℕ → ℕ → SweepData ≃ SweepData) :
    Reverses (sweep 0 adjacent transport) := by apply ChainGap.SourceMoves.sweepRight_reverses <;> assumption

theorem shiftBlock_executes (W p counter dest one : ℕ) (dir : Bool)
    (block : ShiftBlock p counter dest one dir) (pcBound : p+4 < 65536)
    (regs : ℕ → ℕ) (hc : regs counter < 2^W) (hd : regs dest < 2^W)
    (hzero : regs 1 = 0) (hone : regs one = 1)
    (hdc : dest ≠ counter) (hdz : 1 ≠ dest) (hcz : 1 ≠ counter)
    (hdo : one ≠ dest) (hco : one ≠ counter) :
    run W (4 * regs counter + 1) ⟨p,regs⟩ =
      ⟨p+4, Function.update (Function.update regs dest
        (if dir then regs dest * 2 ^ regs counter % 2^W else regs dest / 2 ^ regs counter))
        counter 0⟩ := by apply ChainGap.WordVM.shiftBlock_executes <;> assumption

theorem shiftFragment_executes (W : ℕ) (site : ShiftSite) (fragment : ShiftFragment site)
    (regs : ℕ → ℕ) (positive : 0 < W) (zero : regs 1 = 0)
    (countBound : regs site.countInput < 2^W) (valueBound : regs site.valueInput < 2^W) :
    let s := run W (3 + (4 * regs site.countInput + 1)) ⟨site.pc, regs⟩
    s.pc = site.pc + 7 ∧
      s.reg site.dest =
        if site.leftwards then regs site.valueInput * 2^(regs site.countInput) % 2^W
        else regs site.valueInput / 2^(regs site.countInput) := by apply ChainGap.WordVM.shiftFragment_executes <;> assumption

theorem shiftFragment_state (W : ℕ) (site : ShiftSite) (fragment : ShiftFragment site)
    (regs : ℕ → ℕ) (positive : 0 < W) (zero : regs 1 = 0)
    (countBound : regs site.countInput < 2^W) (valueBound : regs site.valueInput < 2^W) :
    run W (3 + (4 * regs site.countInput + 1)) ⟨site.pc, regs⟩ =
      ⟨site.pc + 7, Function.update
        (Function.update (Function.update regs site.one 1) site.dest
          (if site.leftwards then regs site.valueInput * 2^(regs site.countInput) % 2^W
           else regs site.valueInput / 2^(regs site.countInput)))
        site.counter 0⟩ := by apply ChainGap.WordVM.shiftFragment_state <;> assumption

theorem fieldGet_bits (x offset width : ℕ) :
    (x >>> offset) &&& ((1 <<< width) - 1) = fieldGet x offset width := by apply ChainGap.fieldGet_bits <;> assumption

theorem fieldEncode_bound (layout : List ℕ) (fields : FieldTuple layout) :
    fieldEncode layout fields < 2 ^ layout.sum := by apply ChainGap.fieldEncode_bound <;> assumption

theorem fieldDecode_encode (layout : List ℕ) (fields : FieldTuple layout) :
    fieldDecode layout (fieldEncode layout fields) = fields := by apply ChainGap.fieldDecode_encode <;> assumption

theorem fieldEncode_decode (layout : List ℕ) (x : ℕ) (bound : x < 2 ^ layout.sum) :
    fieldEncode layout (fieldDecode layout x) = x := by apply ChainGap.fieldEncode_decode <;> assumption

theorem packedColumn_roundTrip (width column : ℕ) (bound : column < simulatorDimension ^ width) :
    fieldEncode (windowLayout width) (fieldDecode (windowLayout width) column) = column := by apply ChainGap.packedColumn_roundTrip <;> assumption

theorem packedSite_roundTrip (label : ℕ) (bound : label < simulatorDimension) :
    fieldEncode levelOneSiteLayout (fieldDecode levelOneSiteLayout label) = label := by apply ChainGap.packedSite_roundTrip <;> assumption

theorem splicePackedWindow_bound (width original replacement : ℕ) (hw : 2 ≤ width)
    (hX : original < simulatorDimension ^ width)
    (hY : replacement < simulatorDimension ^ (width - 2)) :
    splicePackedWindow width original replacement < simulatorDimension ^ width := by apply ChainGap.splicePackedWindow_bound <;> assumption

theorem fieldGet_writeHeadPair_disjoint (label head start width : ℕ) (bits : HeadPair)
    (h₀ : head < start ∨ start + width ≤ head)
    (h₃ : head + 3 < start ∨ start + width ≤ head + 3) :
    fieldGet (writeHeadPair head label bits) start width = fieldGet label start width := by apply ChainGap.fieldGet_writeHeadPair_disjoint <;> assumption

theorem packedDescriptor_wordRange (width label : ℕ) (hw : width ≤ 4)
    (inRange : label < simulatorDimension ^ width) (bits : Fin 16) :
    16 * label + bits.val < 2 ^ (256 * fieldWidth 1) := by apply ChainGap.packedDescriptor_wordRange <;> assumption

theorem moveWord_reads (target : ℕ) (final stripH : Bool) :
    moveWord target final stripH / 16 = target ∧ active (moveWord target final stripH) ∧
      finalSide (moveWord target final stripH) = final ∧
      hadamard (moveWord target final stripH) = stripH := by apply ChainGap.moveWord_reads <;> assumption

theorem packedMatching_of_decoded {α : Type} (B o : ℕ) (encode : α ≃ Fin B)
    (find : α → Option (DecodedMove α)) (f : ℕ → ℕ) (replace : α → HeadPair → α)
    (inactive : ∀ x, find x = none → active (f (encode x).val) = false)
    (output : ∀ x d, find x = some d →
      f (encode x).val = moveWord (encode d.target).val d.final d.stripH)
    (reversible : SourceMoves.Reverses (fun x =>
      (find x).map (fun d => (d.target, d.final))))
    (replace_encoded : ∀ x p, (encode (replace x p)).val = writeHeadPair o (encode x).val p)
    (fiber : ∀ x d, find x = some d → decodedHadamard find d → ∀ p,
      ∃ d', find (replace x p) = some d' ∧ decodedHadamard find d' ∧
        d'.target = replace d.target p) :
    PackedMatching o f (· < B) := by apply ChainGap.packedMatching_of_decoded <;> assumption

theorem levelOneMoveChecks_of_classes (checked : LevelOneClassChecks) : LevelOneMoveChecks := by apply ChainGap.levelOneMoveChecks_of_classes <;> assumption

theorem levelOneMoveChecks_iff_classes : LevelOneMoveChecks ↔ LevelOneClassChecks := by apply ChainGap.levelOneMoveChecks_iff_classes <;> assumption

theorem getFragment_executes (W : ℕ) (fragment : GetFragment) (r : ℕ → ℕ)
    (hzero : r 1 = 0) (input : r 24 < 2 ^ W) (offset : r 25 < 2 ^ W)
    (width : r 26 < W) :
    let s := run W (getFuel (r 25) (r 26)) ⟨123, r⟩
    s.pc = r 27 % 65536 ∧ s.reg 23 = fieldGet (r 24) (r 25) (r 26) ∧
      ∀ i, i ≠ 23 → (i < 503 ∨ 512 < i) → s.reg i = r i := by exact ChainGap.WordVM.getFragment_executes W fragment r hzero input offset width

theorem getFragment_checked : GetFragment := by apply ChainGap.WordVM.getFragment_checked <;> assumption

theorem evaluateProgram_fuel_mono {fuel more level name param label : Nat} {result : Int}
    (hle : fuel ≤ more) (ok : evaluateProgram fuel level name param label = some result) :
    evaluateProgram more level name param label = some result := by apply ChainGap.WordVM.Source.evaluateProgram_fuel_mono <;> assumption

theorem evaluateSourceGet (x offset width : Nat) :
    evaluate (fun i => if i < 0 ∨ 65536 ≤ i then 0 else Int.ofNat (rom i.toNat))
      frames pieces 32 4 [x, offset, width] =
      some (Int.ofNat ((x >>> offset) &&& ((1 <<< width) - 1))) := by apply ChainGap.WordVM.Source.evaluateSourceGet <;> assumption

theorem sourceGet_executes (W : ℕ) (r : ℕ → ℕ)
    (zero : r 1 = 0) (input : r 24 < 2 ^ W) (offset : r 25 < 2 ^ W)
    (width : r 26 < W) :
    let s := run W (getFuel (r 25) (r 26)) ⟨123, r⟩
    s.pc = r 27 % 65536 ∧
      evaluate (fun i => if i < 0 ∨ 65536 ≤ i then 0 else Int.ofNat (rom i.toNat))
        frames pieces 32 4 [r 24, r 25, r 26] = some (Int.ofNat (s.reg 23)) := by exact ChainGap.WordVM.Source.sourceGet_executes W r zero input offset width

theorem query_wordRange (level name param label : ℕ)
    (large : 244 ≤ 256 * fieldWidth level)
    (hl : level < 2 ^ (256 * fieldWidth level)) (hn : name < 2 ^ (256 * fieldWidth level))
    (hp : param < 2 ^ (256 * fieldWidth level)) (hx : label < 2 ^ (256 * fieldWidth level)) :
    query level name param label < 2 ^ (256 * fieldWidth level) := by apply ChainGap.WordVM.query_wordRange <;> assumption

theorem overflow_source_result :
    evaluateProgram 512 1 1 0 overflowingLabel = some (Int.ofNat (2 ^ (256 * fieldWidth 1))) := by apply ChainGap.WordVM.Source.overflow_source_result <;> assumption

theorem overflow_word_bound : query 1 1 0 overflowingLabel < 2 ^ (256 * fieldWidth 1) := by apply ChainGap.WordVM.Source.overflow_word_bound <;> assumption

theorem overflow_outside_packed (width : ℕ) (hwidth : width ≤ 4) :
    simulatorDimension ^ width ≤ overflowingLabel := by apply ChainGap.WordVM.Source.overflow_outside_packed <;> assumption

theorem integer_correspondence_unrestricted_false (fuel : ℕ) :
    evaluateProgram fuel 1 1 0 overflowingLabel ≠
      some (Int.ofNat (query 1 1 0 overflowingLabel)) := by apply ChainGap.WordVM.Source.integer_correspondence_unrestricted_false <;> assumption

theorem scaledSeed_hermitian_of_raw (k : ℕ) (raw : (rawTable k).IsHermitian) :
    (scaledSeed k).IsHermitian := by apply ChainGap.scaledSeed_hermitian_of_raw <;> assumption

theorem canonicalSeed_eq_scaledSeed_of_move_checks {D : ℕ} (e : ChainBasis D)
    (matching : LevelOneMoveChecks) : canonicalSeed e = scaledSeed := by apply ChainGap.canonicalSeed_eq_scaledSeed_of_move_checks <;> assumption

theorem inseparabilityFromRawTable {D : ℕ} (e : ChainBasis D)
    (C : ℕ) (majorant : ℕ → ℕ) (effective : Computable majorant)
    {α β J : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (frame : J → AnalysisFrame α β)
    (reference : ∀ _k L : ℕ, Matrix (Cfg localDimension 1 L) (Cfg localDimension 1 L) ℂ)
    (matching : LevelOneMoveChecks)
    (spectral : ChainInputs (openChain localDimension) scaledSeed
      (radiusPrecision C majorant) halts frame reference) :
    ∃ F : ℕ → LocalTable localDimension, ExactFamily e F ∧
      F = family e scaledSeed ∧
      (∀ n, (F n).IsHermitian ∧ ‖F n‖ < 3/2) ∧
      ∀ V : LocalTable localDimension, V.IsHermitian → HasTableName e V → ‖V‖ < (radius : ℝ) →
        ∃ index, IndexReduction (openChain localDimension) F V index halts ∧
          ¬ HasDecidableSeparator (gappedSetVia (openChain localDimension) F V)
            (gaplessSetVia (openChain localDimension) F V) := by exact ChainGap.inseparabilityFromRawTable e C majorant effective frame reference matching spectral

theorem shiftSites_checked : ∀ s ∈ shiftSites, ShiftFragment s := by apply ChainGap.WordVM.CompilerIR.shiftSites_checked <;> assumption

theorem clearingRightLine (p h : ℕ) (hh : h ≤ 2) :
    (clearing p : ℚ) * ((1 / (2 : ℚ) ^ (p - 1)) ^ h /
      (1 + (1 / (2 : ℚ) ^ (p - 1)) ^ 2)) =
      (4 * (2 ^ (p - 1)) ^ (2 - h) : ℕ) := by apply ChainGap.clearingRightLine <;> assumption

theorem determinantExponent (p k l : ℕ) (hp : 1 ≤ p) (hl : l ≤ 4*p) :
    8 * (clearing p) ^ (4 ^ l) * (20*(l+1)) ^ (4 ^ l - 1) <
      2 ^ (2 ^ (20*p + k + 10)) := by apply ChainGap.determinantExponent <;> assumption

theorem selectorGap (p k l : ℕ) (hp : 1 ≤ p) (hl : l ≤ 4*p) (s : ℕ → ℝ)
    (positive : ∀ i, 0 ≤ s i) (bounded : ∀ i, s i ≤ (20*(l+1) : ℕ))
    (determinant : 1 ≤ (clearing p : ℝ) ^ (4^l - 1 + 1) *
      ∏ i ∈ Finset.range (4^l - 1 + 1), s i) :
    4 * (1 / (2 : ℝ) ^ (2 ^ (20*p + k + 10) : ℕ)) < s (4^l - 1) / 2 := by apply ChainGap.selectorGap <;> assumption

theorem factorCommutes {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (A : Matrix α α ℂ) (B : Matrix β β ℂ) :
    (A ⊗ₖ (1 : Matrix β β ℂ)) * ((1 : Matrix α α ℂ) ⊗ₖ B) =
      ((1 : Matrix α α ℂ) ⊗ₖ B) * (A ⊗ₖ (1 : Matrix β β ℂ)) := by apply ChainGap.factorCommutes <;> assumption

theorem factorCommutesWord {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (A : Matrix α α ℂ) (word : List (Matrix β β ℂ)) :
    (A ⊗ₖ (1 : Matrix β β ℂ)) * (word.map (fun B => (1 : Matrix α α ℂ) ⊗ₖ B)).prod =
      (word.map (fun B => (1 : Matrix α α ℂ) ⊗ₖ B)).prod * (A ⊗ₖ (1 : Matrix β β ℂ)) := by apply ChainGap.factorCommutesWord <;> assumption

theorem padWrongSites (L : ℕ) (site : ℕ → SiteKind) (hL : 7 ≤ L) :
    ((wrongSites L site).card : ℤ) ≤ ∑ i ∈ Finset.range L, padCost L i (site i) := by apply ChainGap.padWrongSites <;> assumption

theorem padShift (L : ℕ) (hL : 7 ≤ L) :
    (∑ i ∈ Finset.range L, (if i < 3 then 1 else if L ≤ i + 3 then 1 else 0) : ℤ) = 6 := by apply ChainGap.padShift <;> assumption

theorem boundedHalt_eventually (k : ℕ) :
    ∃ K, ∀ n ≥ K, boundedHalt k n = true ↔ halts k := by apply ChainGap.boundedHalt_eventually <;> assumption

theorem decodePrefix (x t : ℕ) :
    decodeProgram (attachPrefix t x) = (t+1,x) := by apply ChainGap.decodePrefix <;> assumption

theorem digitList_reads (w : ℕ) (ds : List ℕ) (p : ℕ)
    (h : ∀ d ∈ ds, d < 2 ^ w) :
    bits (digitList (2 ^ w) ds) (p*w) w = ds.getD p 0 := by apply ChainGap.digitList_reads <;> assumption

theorem assemble_reads (body : List (ℕ × ℕ × ℕ)) (entry p pc : ℕ)
    (he : entry < body.length) (hpc : pc < p + body.length)
    (legal : ∀ d ∈ body, d.1 < 8 ∧ d.2.1 < body.length ∧ d.2.2 < body.length) :
    let d := numeral p pc body entry
    counterInstr (assemble body entry p) pc = numericInstr d.1 d.2.1 d.2.2 := by apply ChainGap.assemble_reads <;> assumption

theorem assemble_primrec (body : List (ℕ × ℕ × ℕ)) (entry : ℕ) :
    Primrec (assemble body entry) := by apply ChainGap.assemble_primrec <;> assumption

theorem numericSimulation {d : ℕ} (M : Fin d → CMInstr (Fin d)) (entry : Fin d)
    (p fuel : ℕ) (s : Fin d × ℕ × ℕ) :
    boundedStop (cmStep (counterInstr (blankProgram M entry p))) fuel (encodeConfig p s) =
      boundedAccept M fuel s := by apply ChainGap.numericSimulation <;> assumption

theorem blankProgram_accepts {d : ℕ} (M : Fin d → CMInstr (Fin d)) (entry : Fin d)
    (p : ℕ) (hp : 0 < p) : halts (blankProgram M entry p) ↔ CMAccepts M entry p 0 := by apply ChainGap.blankProgram_accepts <;> assumption

theorem haltingUndecidable : ¬ ComputablePred halts := by apply ChainGap.haltingUndecidable <;> assumption

theorem coefficients_realize (k : ℕ) (row col : Word) :
    evalCoeff (weights k) (coefficient row col) = rawEntry k row col := by apply ChainGap.coefficients_realize <;> assumption

theorem pack_digit (w : Word) (i u j : ℕ) (hj : j < u) (hij : i+j < 4) :
    pack w i u / 2 ^ (siteWidth * j) % simulatorDimension = simulator (w ⟨i+j,hij⟩) := by apply ChainGap.pack_digit <;> assumption

theorem pack_install (c : Word) (i u Y : ℕ) (hi : i + u ≤ 4)
    (hY : Y < simulatorDimension ^ u) :
    pack (install c i u Y) i u = Y := by apply ChainGap.pack_install <;> assumption

theorem headPairAmplitude_symmetric (row col : HeadPair) :
    headPairAmplitude row col = headPairAmplitude col row := by apply ChainGap.headPairAmplitude_symmetric <;> assumption

theorem read_writeHeadPair (offset label : ℕ) (target : HeadPair) :
    readHeadPair offset (writeHeadPair offset label target) = target := by apply ChainGap.read_writeHeadPair <;> assumption

theorem write_writeHeadPair (offset label : ℕ) (first last : HeadPair) :
    writeHeadPair offset (writeHeadPair offset label first) last = writeHeadPair offset label last := by apply ChainGap.write_writeHeadPair <;> assumption

theorem packedOffEntry_symmetric (o : ℕ) (f : ℕ → ℕ) (D : ℕ → Prop)
    (M : PackedMatching o f D) (r c : ℕ) (hr : D r) (hc : D c) :
    packedOffEntry o f r c = packedOffEntry o f c r := by apply ChainGap.packedOffEntry_symmetric <;> assumption

theorem queryEntry_symmetric_from_matching (r c : Word) (i u colour : ℕ)
    (matching : colour < colourCount u →
      PackedMatching (25 * 43024) (simulatorQuery u colour) (· < simulatorDimension ^ u)) :
    queryEntry r c i u colour = queryEntry c r i u colour := by apply ChainGap.queryEntry_symmetric_from_matching <;> assumption

theorem rawTable_hermitian_from_move_checks (k : ℕ) (checks : LevelOneMoveChecks) :
    (rawTable k).IsHermitian := by apply ChainGap.rawTable_hermitian_from_move_checks <;> assumption

theorem lineEntry_symmetric (k : ℕ) (closed : Bool) (r c : Word) (i : Fin 4) :
    lineEntry k closed r c i = lineEntry k closed c r i := by apply ChainGap.lineEntry_symmetric <;> assumption

theorem padEntry_symmetric (r c : Word) : padEntry r c = padEntry c r := by apply ChainGap.padEntry_symmetric <;> assumption

theorem unitEntry_symmetric (k : ℕ) (r c : Word) (i : Fin 4) :
    unitEntry k r c i = unitEntry k c r i := by apply ChainGap.unitEntry_symmetric <;> assumption

theorem pairEntry_symmetric (k : ℕ) (r c : Word) (i : Fin 3) :
    pairEntry k r c i = pairEntry k c r i := by apply ChainGap.pairEntry_symmetric <;> assumption

theorem rawTable_hermitian_from_queries (k : ℕ)
    (h : ∀ (r c : BoxCfg localDimension 4 1) (u i : Fin 4) (colour : Fin 7),
      queryEntry (atSites r) (atSites c) i (u.val + 1) colour.val =
        queryEntry (atSites c) (atSites r) i (u.val + 1) colour.val) :
    (rawTable k).IsHermitian := by apply ChainGap.rawTable_hermitian_from_queries <;> assumption

theorem queryEntry_symmetric_of_frame (r c : Word) (i u colour : ℕ)
    (frame : ¬ SameQueryFrame i u r c) :
    queryEntry r c i u colour = queryEntry c r i u colour := by apply ChainGap.queryEntry_symmetric_of_frame <;> assumption

theorem rawEntry_symmetric_of_frame (k : ℕ) (r c : Word)
    (h : ∀ (u i : Fin 4), ¬ SameQueryFrame i (u.val + 1) r c) :
    rawEntry k r c = rawEntry k c r := by apply ChainGap.rawEntry_symmetric_of_frame <;> assumption

theorem install_eq_iff_pack_eq (r c : Word) (i u Y : ℕ) (hi : i + u ≤ 4)
    (bound : Y < simulatorDimension ^ u) (frame : SameQueryFrame i u r c) :
    r = install c i u Y ↔ pack r i u = Y := by apply ChainGap.install_eq_iff_pack_eq <;> assumption

theorem rawEntry_bound (k : ℕ) (row col : Word) (valid : ∀ j, col j < localDimension) :
    |rawEntry k row col| ≤ (2 : ℚ)^54 := by apply ChainGap.rawEntry_bound <;> assumption

theorem scaledSeed_norm (k : ℕ) : ‖scaledSeed k‖ ≤ 1 / 2 := by apply ChainGap.scaledSeed_norm <;> assumption

theorem weights_fraction (k : ℕ) (s : Fin 6) :
    weights k s = (priceNum k s : ℚ) / priceDen k := by apply ChainGap.weights_fraction <;> assumption

theorem seedCoordinates_realize (e : ChainBasis D) (k : ℕ) :
    decodeTable e (seedCoordinates e k) = canonicalSeed e k := by apply ChainGap.seedCoordinates_realize <;> assumption

theorem seedCoordinates_primrec (e : ChainBasis D) : Primrec (seedCoordinates e) := by apply ChainGap.seedCoordinates_primrec <;> assumption

theorem canonicalSeed_hermitian (e : ChainBasis D) (k : ℕ) :
    (canonicalSeed e k).IsHermitian := by apply ChainGap.canonicalSeed_hermitian <;> assumption

theorem canonicalSeed_norm (e : ChainBasis D) (k : ℕ) : ‖canonicalSeed e k‖ ≤ 1/2 := by apply ChainGap.canonicalSeed_norm <;> assumption

theorem radiusPrecision_computable (C : ℕ) (Q : ℕ → ℕ) (hQ : Computable Q) :
    Computable (radiusPrecision C Q) := by apply ChainGap.radiusPrecision_computable <;> assumption

theorem radiusMargin (C : ℕ) (Q : ℕ → ℕ) (k : ℕ) :
    4 * epsilon (radiusPrecision C Q) k * Real.exp (2 * orderThreshold C (Q k)) < 1 := by apply ChainGap.radiusMargin <;> assumption

theorem computableCountershift (e : BoxCfg q 4 1 ≃ Fin D) (V : LocalTable q)
    (hV : HasTableName e V) (small : ‖V‖ < (radius : ℝ))
    (precision : ℕ → ℕ) (hp : Computable precision) :
    ∃ column : ℕ → ℕ, Computable column ∧
      ∀ k, ‖V - paperList e radius (column k)‖ < epsilon precision k := by apply ChainGap.computableCountershift <;> assumption

theorem decode_checked (e : BoxCfg q 4 1 ≃ Fin D) (j : ℕ) :
    decodeTable e (checkedCoordinates D j) = paperList e radius j := by apply ChainGap.decode_checked <;> assumption

theorem familyExact (e : BoxCfg q 4 1 ≃ Fin D) (seed : ℕ → Coordinates) (hc : Computable seed) :
    ExactFamily e (family e (decodeTable e ∘ seed)) := by apply ChainGap.familyExact <;> assumption

theorem familyBound (e : BoxCfg q 4 1 ≃ Fin D) (T : ℕ → LocalTable q)
    (hT : ∀ p, (T p).IsHermitian ∧ ‖T p‖ ≤ 1 / 2) (n : ℕ) :
    (family e T n).IsHermitian ∧ ‖family e T n‖ < 3 / 2 := by apply ChainGap.familyBound <;> assumption

theorem noSeparatorOfReduction
    (Vol : ∀ L, LocalTable q → Matrix (ι L) (ι L) ℂ) (F : ℕ → LocalTable q)
    (V : LocalTable q) (index : ℕ → ℕ) (halts : ℕ → Prop)
    (positive : ∀ k, halts k → 0 < k) (hard : ¬ ComputablePred halts)
    (h : IndexReduction Vol F V index halts) :
    ¬ HasDecidableSeparator (gappedSetVia Vol F V) (gaplessSetVia Vol F V) := by apply ChainGap.noSeparatorOfReduction <;> assumption

theorem indexReduction (Vol : ∀ L, LocalTable q → Matrix (ι L) (ι L) ℂ)
    (e : BoxCfg q 4 1 ≃ Fin D) (T : ℕ → LocalTable q)
    (precision : ℕ → ℕ) (hc : Computable precision) (halts : ℕ → Prop)
    (spectra : SeedSpectra Vol T precision halts)
    (V : LocalTable q) (hV : V.IsHermitian) (name : HasTableName e V)
    (small : ‖V‖ < (radius : ℝ)) :
    ∃ index, IndexReduction Vol (family e T) V index halts := by apply ChainGap.indexReduction <;> assumption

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
            (gaplessSetVia (openChain q) F V) := by apply ChainGap.openChainInseparability <;> assumption

theorem seedSpectraOfInputs (Vol : ∀ L, LocalTable q → Matrix (ι L) (ι L) ℂ)
    (T : ℕ → LocalTable q) (precision : ℕ → ℕ) (halts : ℕ → Prop)
    (relative : RelativeFormBound Vol T precision halts)
    (dense : DenseWindowTransfer Vol T precision halts) :
    SeedSpectra Vol T precision halts := by apply ChainGap.seedSpectraOfInputs <;> assumption

theorem chainInputsSatisfiable (P : ℕ → Prop) :
    ∃ frame : Unit → AnalysisFrame Unit Unit,
      ChainInputs (mockVolume P) mockSeed mockPrecision P frame
        (fun p L => mockVolume P L (mockSeed p)) := by apply ChainGap.chainInputsSatisfiable <;> assumption

theorem inseparabilityFromLocalTable {D : ℕ} (e : ChainBasis D)
    (C : ℕ) (majorant : ℕ → ℕ) (effective : Computable majorant)
    (frame : J → AnalysisFrame α β)
    (reference : ∀ k L : ℕ, Matrix (Cfg localDimension 1 L) (Cfg localDimension 1 L) ℂ)
    (spectral : ChainInputs (openChain localDimension) (canonicalSeed e)
      (radiusPrecision C majorant) halts frame reference) :
    ∃ F : ℕ → LocalTable localDimension, ExactFamily e F ∧
      F = family e (canonicalSeed e) ∧
      (∀ n, (F n).IsHermitian ∧ ‖F n‖ < 3/2) ∧
      ∀ V : LocalTable localDimension, V.IsHermitian → HasTableName e V → ‖V‖ < (radius : ℝ) →
        ∃ index, IndexReduction (openChain localDimension) F V index halts ∧
          ¬ HasDecidableSeparator (gappedSetVia (openChain localDimension) F V)
            (gaplessSetVia (openChain localDimension) F V) := by exact ChainGap.inseparabilityFromLocalTable e C majorant effective frame reference spectral

end
end ChainGap.Audited
