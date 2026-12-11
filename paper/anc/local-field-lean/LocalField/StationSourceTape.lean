import LocalField.StationSourceExec
import LocalField.SourceTape

namespace LocalField
namespace StationSource

open Lowering
open Lowering.Registers (one two four instr arg u v tmp c code tapePC a b op output ell)

set_option maxRecDepth 3000
set_option maxHeartbeats 1500000

structure InterpreterConstants (s : UserFile) : Prop where
  one_eq : s one = 1
  two_eq : s two = 2
  four_eq : s four = 4

private theorem InterpreterConstants.preserve {s t : UserFile} {writes : List User}
    (h : InterpreterConstants s) (frame : SameOutside writes s t)
    (h1 : one ∉ writes) (h2 : two ∉ writes) (h4 : four ∉ writes) : InterpreterConstants t :=
  ⟨(frame _ h1).trans h.one_eq, (frame _ h2).trans h.two_eq, (frame _ h4).trans h.four_eq⟩

private def peelWrites (input result count : User) : List User := [input, result, count, tmp]

private structure PeelLoop (entry exit : ℕ) (input result count : User) : Prop where
  odd : ∀ s : UserFile, InterpreterConstants s → s input % 2 ≠ 0 →
    ∃ t, Run (entry, s) (exit, t) ∧ SameOutside (peelWrites input result count) s t ∧
      t result = s input / 2 ∧ t count = s count
  even : ∀ s : UserFile, InterpreterConstants s → s input % 2 = 0 →
    ∃ t, Run (entry, s) (entry, t) ∧ SameOutside (peelWrites input result count) s t ∧
      t input = s input / 2 ∧ t count = s count + 1

private theorem tapePeelLoop : PeelLoop Labels.peel 72 Registers.tape Registers.tape instr := by
  constructor
  · intro s fixed odd
    refine ⟨?_, ?oddPath, ?oddFrame, ?oddValue, ?oddCounter⟩
    case oddPath =>
      source_step 69 [fixed.two_eq, show 0 < (2 : ℕ) by decide]
      source_step 70 [odd]
      source_step 71 [fixed.two_eq, show 0 < (2 : ℕ) by decide]
      exact .refl
    case oddFrame =>
      intro p absent
      simp only [peelWrites, List.mem_cons, List.not_mem_nil, or_false, not_or] at absent
      rcases absent with ⟨h₁, h₂, h₃, h₄⟩
      simp (disch := assumption) only [Function.update_of_ne]
    case oddValue => rfl
    case oddCounter => rfl
  · intro s fixed even
    refine ⟨?_, ?evenPath, ?evenSame, ?evenValue, ?evenCount⟩
    case evenPath =>
      source_step 69 [fixed.two_eq, show 0 < (2 : ℕ) by decide]
      source_step 70 [even]
      source_step 75 [fixed.two_eq, show 0 < (2 : ℕ) by decide]
      source_step 76 [fixed.one_eq]
      source_step 77
      exact .refl
    case evenSame =>
      intro p absent
      simp only [peelWrites, List.mem_cons, List.not_mem_nil, or_false, not_or] at absent
      rcases absent with ⟨h₁, h₂, h₃, h₄⟩
      simp (disch := assumption) only [Function.update_of_ne]
    case evenValue => rfl
    case evenCount => rfl

private theorem targetPeelLoop : PeelLoop Labels.targets 91 arg v u := by
  constructor
  · intro s fixed odd
    refine ⟨?_, ?oddPath, ?oddFrame, ?oddValue, ?oddCounter⟩
    case oddPath =>
      source_step 88 [fixed.two_eq, show 0 < (2 : ℕ) by decide]
      source_step 89 [odd]
      source_step 90 [fixed.two_eq, show 0 < (2 : ℕ) by decide]
      exact .refl
    case oddFrame =>
      intro p absent
      simp only [peelWrites, List.mem_cons, List.not_mem_nil, or_false, not_or] at absent
      rcases absent with ⟨h₁, h₂, h₃, h₄⟩
      simp (disch := assumption) only [Function.update_of_ne]
    case oddValue => rfl
    case oddCounter => rfl
  · intro s fixed even
    refine ⟨?_, ?evenPath, ?evenSame, ?evenValue, ?evenCount⟩
    case evenPath =>
      source_step 88 [fixed.two_eq, show 0 < (2 : ℕ) by decide]
      source_step 89 [even]
      source_step 102 [fixed.two_eq, show 0 < (2 : ℕ) by decide]
      source_step 103 [fixed.one_eq]
      source_step 104
      exact .refl
    case evenSame =>
      intro p absent
      simp only [peelWrites, List.mem_cons, List.not_mem_nil, or_false, not_or] at absent
      rcases absent with ⟨h₁, h₂, h₃, h₄⟩
      simp (disch := assumption) only [Function.update_of_ne]
    case evenValue => rfl
    case evenCount => rfl

private theorem peelRun {entry exit : ℕ} {input result count : User}
    (loop : PeelLoop entry exit input result count)
    (h1 : one ∉ peelWrites input result count) (h2 : two ∉ peelWrites input result count)
    (h4 : four ∉ peelWrites input result count)
    (s : UserFile) (fixed : InterpreterConstants s) (value : ℕ) (input_eq : s input = value)
    (positive : 0 < value) :
    ∃ t, Run (entry, s) (exit, t) ∧ SameOutside (peelWrites input result count) s t ∧
      t result = (peelTapeCell value).2 ∧ t count = s count + (peelTapeCell value).1 := by
  by_cases even : value % 2 = 0
  · obtain ⟨r, walk, same, hr, inc⟩ := loop.even s fixed (input_eq ▸ even)
    have half : 0 < value / 2 := by omega
    have rest := peelRun loop h1 h2 h4 r (fixed.preserve same h1 h2 h4) (value / 2)
      (hr.trans (congrArg (· / 2) input_eq)) half
    obtain ⟨t, tail, same', out, count_eq⟩ := rest
    have peel : peelTapeCell value =
        ((peelTapeCell (value / 2)).1 + 1, (peelTapeCell (value / 2)).2) := by
      rw [peelTapeCell]
      simp only [dite_eq_right positive.ne', ite_eq_left even]
    exact ⟨t, walk.trans tail, same.trans same', by simpa only [peel] using out,
      by simp only [count_eq, inc, peel]; omega⟩
  · obtain ⟨t, path, same, out, hcount⟩ := loop.odd s fixed (input_eq ▸ even)
    have peel : peelTapeCell value = (0, value / 2) := by
      rw [peelTapeCell]
      simp only [dite_eq_right positive.ne', ite_eq_right even]
    exact ⟨t, path, same, by simpa only [peel, input_eq] using out,
      by simpa only [peel, Nat.add_zero] using hcount⟩
termination_by value
decreasing_by exact Nat.div_lt_self positive (by decide)

private def scanWrites : List User := [Registers.tape, c, instr, tmp]

/-- Read a complete instruction from the position counted by c. Exhaustion or
an explicit zero instruction reaches the same halt address. -/
private theorem scanRun (s : UserFile) (fixed : InterpreterConstants s)
    (tapeVal n : ℕ) (htape : s Registers.tape = tapeVal) (hc : s c = n) :
    ∃ t, Run (Labels.scan, s) (if sourceFetch tapeVal n = 0 then Labels.done else 79, t) ∧
      SameOutside scanWrites s t ∧ (sourceFetch tapeVal n ≠ 0 → t instr = sourceFetch tapeVal n) := by
  by_cases exhausted : tapeVal = 0
  · have zeroFetch : sourceFetch tapeVal n = 0 := by cases n <;> simp [sourceFetch, exhausted]
    refine ⟨s, ?_, SameOutside.refl _ _, fun h => False.elim (h zeroFetch)⟩
    rw [ite_eq_left zeroFetch]
    source_step 67 [htape, exhausted]
    exact .refl
  · have start : Run (Labels.scan, s) (Labels.peel, Function.update s instr 0) := by
      source_step 67 [htape, exhausted]
      source_step 68
      exact .refl
    let recorded := Function.update s instr 0
    have initFrame : SameOutside scanWrites s recorded := by
      intro p hp
      exact Function.update_of_ne (fun hp' : p = instr => hp (hp'.symm ▸ (by decide : instr ∈ scanWrites))) 0 s
    have preserved := fixed.preserve initFrame (by decide) (by decide) (by decide)
    obtain ⟨r, walk, hframe, tailVal, headVal⟩ := peelRun tapePeelLoop
      (by decide) (by decide) (by decide) recorded preserved tapeVal htape (Nat.pos_of_ne_zero exhausted)
    have phase : Run (Labels.scan, s) (72, r) := start.trans walk
    have frame : SameOutside scanWrites s r :=
      initFrame.trans (hframe.enlarge (by
        intro p hp
        simp [peelWrites, scanWrites] at hp ⊢
        tauto))
    have count : r c = n := (hframe c (by decide)).trans hc
    have value : r instr = (peelTapeCell tapeVal).1 := by simpa [recorded] using headVal
    cases n with
    | zero =>
      have fetched : sourceFetch tapeVal 0 = r instr := by
        simpa only [sourceFetch, ite_eq_right exhausted] using value.symm
      have decode : Run (72, r) (Labels.decode, r) := by
        source_step 72 [count, show (0 : ℕ) = 0 by rfl]
        exact .refl
      refine ⟨r, (phase.trans decode).trans ?_, frame, fun _ => fetched.symm⟩
      by_cases h : r instr = 0
      · rw [fetched, ite_eq_left h]
        source_step 78 [h]
        exact .refl
      · rw [fetched, ite_eq_right h]
        source_step 78 [h]
        exact .refl
    | succ n =>
      have nonzero : r c ≠ 0 := by rw [count]; exact Nat.succ_ne_zero _
      have rf := fixed.preserve frame (by decide) (by decide) (by decide)
      let reduced := Function.update r c n
      have more : Run (72, r) (Labels.scan, reduced) := by
        source_step 72 [nonzero]
        source_step 73 [count, rf.one_eq, Nat.succ_sub_succ_eq_sub, Nat.sub_zero]
        source_step 74
        exact .refl
      have rFrame : SameOutside scanWrites r reduced := by
        intro p hp
        exact Function.update_of_ne (fun hp' : p = c => hp (hp'.symm ▸ (by decide : c ∈ scanWrites))) n r
      obtain ⟨v, run, same, read⟩ := scanRun reduced
        (rf.preserve rFrame (by decide) (by decide) (by decide))
        ((peelTapeCell tapeVal).2) n tailVal (Function.update_self c n r)
      simpa only [sourceFetch, ite_eq_right exhausted] using
        (show ∃ v, Run (Labels.scan, s)
            (if sourceFetch (peelTapeCell tapeVal).2 n = 0 then Labels.done else 79, v) ∧
            SameOutside scanWrites s v ∧
            (sourceFetch (peelTapeCell tapeVal).2 n ≠ 0 →
              v instr = sourceFetch (peelTapeCell tapeVal).2 n) from
          ⟨v, (phase.trans more).trans run, (frame.trans rFrame).trans same, read⟩)
termination_by n

private def roundWrites : List User := scanWrites ++ [op, arg, u, v, a, b, tapePC]

private abbrev counterView (s : UserFile) : ℕ × ℕ × ℕ := (s tapePC, s a, s b)

private theorem finishIncrementA (s : UserFile) (fixed : InterpreterConstants s)
    (zero : s op = 0) (target : ℕ) (harg : s arg = target) :
    ∃ t, Run (82, s) (Labels.fetch, t) ∧ SameOutside roundWrites s t ∧
      counterView t = (target, s a + 1, s b) := by
  refine ⟨?_, ?path, ?frame, ?effect⟩
  case path =>
    source_step 82 [zero]
    source_step 105 [fixed.one_eq]
    source_step 106 [harg]
    source_step 107
    exact .refl
  case frame => source_frame
  case effect => rfl

private theorem finishIncrementB (s : UserFile) (fixed : InterpreterConstants s)
    (oneOp : s op = 1) (target : ℕ) (harg : s arg = target) :
    ∃ t, Run (82, s) (Labels.fetch, t) ∧ SameOutside roundWrites s t ∧
      counterView t = (target, s a, s b + 1) := by
  refine ⟨?_, ?path, ?frame, ?effect⟩
  case path =>
    source_step 82 [oneOp, show (1 : ℕ) ≠ 0 by decide]
    source_step 83 [oneOp, fixed.one_eq, Nat.sub_self]
    source_step 84 [show (0 : ℕ) = 0 by rfl]
    source_step 108 [fixed.one_eq]
    source_step 109 [harg]
    source_step 110
    exact .refl
  case frame => source_frame
  case effect => rfl

private theorem finishDecrement (s : UserFile) (fixed : InterpreterConstants s)
    (tag yes no : ℕ) (tag_eq : s op = tag) (yes_eq : s v = yes) (no_eq : s u = no) :
    ∃ t, Run (91, s) (Labels.fetch, t) ∧ SameOutside roundWrites s t ∧
      RobustGap.cmStep (fun _ => if tag = 0 then .decA yes no else .decB yes no)
        (counterView s) = some (counterView t) := by
  by_cases decA : tag = 0
  · by_cases hzero : s a = 0
    · refine ⟨?_, ?azPath, ?azFrame, ?azEffect⟩
      case azPath =>
        source_step 91 [tag_eq, decA, show (0 : ℕ) = 0 by rfl]
        source_step 96 [hzero]
        source_step 100 [no_eq]
        source_step 101
        exact .refl
      case azFrame => source_frame
      case azEffect => simp only [RobustGap.cmStep, counterView, ite_eq_left decA]; rw [ite_eq_left hzero]; rfl
    · refine ⟨?_, ?apPath, ?apFrame, ?apEffect⟩
      case apPath =>
        source_step 91 [tag_eq, decA, show (0 : ℕ) = 0 by rfl]
        source_step 96 [hzero]
        source_step 97 [fixed.one_eq]
        source_step 98 [yes_eq]
        source_step 99
        exact .refl
      case apFrame => source_frame
      case apEffect => simp only [RobustGap.cmStep, counterView, ite_eq_left decA]; rw [ite_eq_right hzero]; rfl
  · by_cases hzero : s b = 0
    · refine ⟨?_, ?bzPath, ?bzFrame, ?bzEffect⟩
      case bzPath =>
        source_step 91 [tag_eq, decA]
        source_step 92 [hzero]
        source_step 100 [no_eq]
        source_step 101
        exact .refl
      case bzFrame => source_frame
      case bzEffect => simp only [RobustGap.cmStep, counterView, ite_eq_right decA]; rw [ite_eq_left hzero]; rfl
    · refine ⟨?_, ?bpPath, ?bpFrame, ?bpEffect⟩
      case bpPath =>
        source_step 91 [tag_eq, decA]
        source_step 92 [hzero]
        source_step 93 [fixed.one_eq]
        source_step 94 [yes_eq]
        source_step 95
        exact .refl
      case bpFrame => source_frame
      case bpEffect => simp only [RobustGap.cmStep, counterView, ite_eq_right decA]; rw [ite_eq_right hzero]; rfl

private theorem counterView_preserve {writes : List User} {s t : UserFile}
    (h : SameOutside writes s t) (pc : tapePC ∉ writes) (ha : a ∉ writes) (hb : b ∉ writes) :
    counterView t = counterView s := by
  simp only [counterView, h tapePC pc, h a ha, h b hb]

private theorem runDecrement (s : UserFile) (fixed : InterpreterConstants s) (tag target : ℕ)
    (tag_eq : s op = tag + 2) (harg : s arg = target) :
    ∃ t, Run (82, s) (Labels.fetch, t) ∧ SameOutside roundWrites s t ∧
      RobustGap.cmStep (fun _ => if tag = 0 then
        .decA (peelTapeCell (target + 1)).2 (peelTapeCell (target + 1)).1
        else .decB (peelTapeCell (target + 1)).2 (peelTapeCell (target + 1)).1)
        (counterView s) = some (counterView t) := by
  let argsWritten : List User := [op, arg, u]
  have prepare : ∃ r, Run (82, s) (Labels.targets, r) ∧ SameOutside argsWritten s r ∧
      r op = tag ∧ r arg = target + 1 ∧ r u = 0 := by
    refine ⟨?_, ?path, ?frame, ?tag, ?arg, ?zero⟩
    case path =>
      source_step 82 [tag_eq, show tag + 2 ≠ 0 by omega]
      source_step 83 [tag_eq, fixed.one_eq, show tag + 2 - 1 = tag + 1 by omega]
      source_step 84 [show tag + 1 ≠ 0 by omega]
      source_step 85 [fixed.one_eq, Nat.add_sub_cancel]
      source_step 86 [harg, fixed.one_eq]
      source_step 87
      exact .refl
    case frame => source_frame
    case tag => rfl
    case arg => rfl
    case zero => rfl
  obtain ⟨r, path, frame, rop, rarg, rz⟩ := prepare
  have rf : InterpreterConstants r := fixed.preserve frame (by decide) (by decide) (by decide)
  obtain ⟨w, peel, unchanged, yes, no⟩ :=
    peelRun targetPeelLoop (by decide) (by decide) (by decide) r rf (target + 1) rarg (Nat.succ_pos _)
  rw [rz, Nat.zero_add] at no
  have op_eq : w op = tag := (unchanged op (by decide)).trans rop
  have wf : InterpreterConstants w := rf.preserve unchanged (by decide) (by decide) (by decide)
  obtain ⟨t, finish, stable, effect⟩ := finishDecrement w wf tag _ _ op_eq yes no
  rw [counterView_preserve unchanged (by decide) (by decide) (by decide),
    counterView_preserve frame (by decide) (by decide) (by decide)] at effect
  have allStable := (frame.enlarge (more := roundWrites) (by decide)).trans
    ((unchanged.enlarge (by decide)).trans stable)
  exact ⟨t, (path.trans peel).trans finish, allStable, effect⟩

private theorem dispatchRun (s : UserFile) (fixed : InterpreterConstants s) (word : ℕ)
    (input : s instr = word + 1) :
    ∃ t, Progress (79, s) (Labels.fetch, t) ∧ SameOutside roundWrites s t ∧
      RobustGap.cmStep (fun _ => sourceOpcode (word + 1)) (counterView s) = some (counterView t) := by
  let decodeWrites : List User := [instr, op, arg]
  have decoded : ∃ r, Progress (79, s) (82, r) ∧ SameOutside decodeWrites s r ∧
      r op = word % 4 ∧ r arg = word / 4 := by
    refine ⟨?_, ?path, ?frame, ?tag, ?arg⟩
    case path =>
      source_start 79 [fixed.one_eq, input, Nat.add_sub_cancel]
      source_step 80 [fixed.four_eq, show 0 < (4 : ℕ) by decide]
      source_step 81 [fixed.four_eq, show 0 < (4 : ℕ) by decide]
      exact .refl
    case frame => source_frame
    case tag => rfl
    case arg => rfl
  obtain ⟨r, path, frame, tag, target⟩ := decoded
  have rf := fixed.preserve frame (by decide) (by decide) (by decide)
  have counters := counterView_preserve frame (by decide) (by decide) (by decide)
  have common (t : UserFile) (run : Run (82, r) (Labels.fetch, t)) (stable : SameOutside roundWrites r t) :
      Progress (79, s) (Labels.fetch, t) ∧ SameOutside roundWrites s t :=
    ⟨path.trans_left run, (frame.enlarge (by decide)).trans stable⟩
  have bound := Nat.mod_lt word (by decide : 0 < 4)
  rcases (show word % 4 = 0 ∨ word % 4 = 1 ∨ word % 4 = 2 ∨ word % 4 = 3 by omega)
      with z | o | twoOp | threeOp
  · obtain ⟨t, run, stable, eq⟩ := finishIncrementA r rf (tag.trans z) _ target
    refine ⟨t, (common t run stable).1, (common t run stable).2, ?_⟩
    have eq' : counterView t = (word / 4, s a + 1, s b) := by
      rw [eq, frame a (by decide), frame b (by decide)]
    rw [eq']
    simp [sourceOpcode, z, RobustGap.cmStep]
  · obtain ⟨t, run, stable, eq⟩ := finishIncrementB r rf (tag.trans o) _ target
    refine ⟨t, (common t run stable).1, (common t run stable).2, ?_⟩
    have eq' : counterView t = (word / 4, s a, s b + 1) := by
      rw [eq, frame a (by decide), frame b (by decide)]
    rw [eq']
    simp [sourceOpcode, o, RobustGap.cmStep]
  · obtain ⟨t, run, stable, eq⟩ := runDecrement r rf 0 _ (tag.trans twoOp) target
    refine ⟨t, (common t run stable).1, (common t run stable).2, ?_⟩
    rw [counters] at eq
    simpa [sourceOpcode, twoOp] using eq
  · obtain ⟨t, run, stable, eq⟩ := runDecrement r rf 1 _ (tag.trans threeOp) target
    refine ⟨t, (common t run stable).1, (common t run stable).2, ?_⟩
    rw [counters] at eq
    simpa [sourceOpcode, threeOp] using eq


private theorem interpreterRound (s : UserFile) (fixed : InterpreterConstants s) :
    match RobustGap.cmStep (sourceInstruction (s code)) (counterView s) with
    | none => sourceInstruction (s code) (s tapePC) = .accept ∧
        ∃ t, Progress (Labels.fetch, s) (Labels.done, t) ∧ SameOutside roundWrites s t
    | some x => ∃ t, Progress (Labels.fetch, s) (Labels.fetch, t) ∧
        SameOutside roundWrites s t ∧ counterView t = x := by
  let saved := Function.update (Function.update s Registers.tape (s code)) c (s tapePC)
  have start : Progress (Labels.fetch, s) (Labels.scan, saved) := by
    source_start 65
    source_step 66
    exact .refl
  have saveFrame : SameOutside scanWrites s saved := by dsimp only [saved]; source_frame
  have sf := fixed.preserve saveFrame (by decide) (by decide) (by decide)
  obtain ⟨r, scan, stable, read⟩ := scanRun saved sf (s code) (s tapePC) rfl rfl
  have frame := saveFrame.trans stable
  have fetched := start.trans_left scan
  by_cases hzero : sourceFetch (s code) (s tapePC) = 0
  · simp only [ite_eq_left hzero] at fetched
    have hAccept : sourceInstruction (s code) (s tapePC) = .accept := by
      rw [sourceInstruction, hzero]
      rfl
    have hStop : RobustGap.cmStep (sourceInstruction (s code)) (counterView s) = none := by
      simp only [RobustGap.cmStep, hAccept]
    rw [hStop]
    exact ⟨hAccept, r, fetched, frame.enlarge (by intro p hp; exact List.mem_append_left _ hp)⟩
  · rw [ite_eq_right hzero] at fetched
    obtain ⟨word, eq⟩ := Nat.exists_eq_succ_of_ne_zero hzero
    have rfixed := fixed.preserve frame (by decide) (by decide) (by decide)
    obtain ⟨t, dispatch, after, effect⟩ := dispatchRun r rfixed word ((read hzero).trans eq)
    have allStable := (frame.enlarge (more := roundWrites)
      (by intro p hp; exact List.mem_append_left _ hp)).trans after
    rw [counterView_preserve frame (by decide) (by decide) (by decide)] at effect
    have step : RobustGap.cmStep (sourceInstruction (s code)) (counterView s) =
        some (counterView t) := by
      simpa only [RobustGap.cmStep, counterView, sourceInstruction, eq] using effect
    rw [step]
    exact ⟨t, fetched.trans dispatch, allStable, rfl⟩

private abbrev CMState := ℕ × ℕ × ℕ

private def AcceptsFrom (M : ℕ → RobustGap.CMInstr ℕ) (x : CMState) : Prop :=
  RobustGap.CMAccepts M x.1 x.2.1 x.2.2

private theorem accepts_prepend {M : ℕ → RobustGap.CMInstr ℕ} {x y : CMState}
    (step : RobustGap.cmStep M x = some y) (h : AcceptsFrom M y) : AcceptsFrom M x := by
  obtain ⟨q, a', b', run, halt⟩ := h
  exact ⟨q, a', b', .head step run, halt⟩

/-- The source interpreter from its fetch label implements the two-counter
machine and leaves the two station output registers at their input values. -/
theorem sourceInterpreter_success (s : UserFile) (fixed : InterpreterConstants s)
    (P : ℕ → ℕ → Prop) :
    SourceSuccess (Labels.fetch, s) (fun t => P (t output) (t ell)) ↔
      RobustGap.CMAccepts (sourceInstruction (s code)) (s tapePC) (s a) (s b) ∧
        P (s output) (s ell) := by
  let M := sourceInstruction (s code)
  let f := RobustGap.cmStep M
  let out (u : UserFile) := P (u output) (u ell)
  have fixedAfter {u v : UserFile} (h : InterpreterConstants u) (stable : SameOutside roundWrites u v) :
      InterpreterConstants v := h.preserve stable (by decide) (by decide) (by decide)
  have outEq {u v : UserFile} (stable : SameOutside roundWrites u v) : out v ↔ out u := by
    simp only [out, stable output (by decide), stable ell (by decide)]
  have codeEq {u v : UserFile} (stable : SameOutside roundWrites u v) : v code = u code :=
    stable code (by decide)
  change SourceSuccess (Labels.fetch, s) out ↔ AcceptsFrom M (counterView s) ∧ out s
  constructor
  · rintro ⟨t, path, halt, good⟩
    have eval : t ∈ StateTransition.eval sourceNext (Labels.fetch, s) :=
      StateTransition.mem_eval.mpr ⟨path, halted_stop halt⟩
    let Goal (x : SourceState) :=
      ∀ u, x = (Labels.fetch, u) → InterpreterConstants u → u code = s code →
        AcceptsFrom M (counterView u) ∧ out u
    suffices result : Goal (Labels.fetch, s) from result s rfl fixed rfl
    refine eval_induction_advances eval ?_
    rintro x evalX ih u rfl const uc
    have round := interpreterRound u const
    rw [uc] at round
    change (match f (counterView u) with | none => _ | some y => _) at round
    cases hstep : f (counterView u) with
    | none =>
      rw [hstep] at round
      obtain ⟨accept, v, run, stable⟩ := round
      have done : SourceHalted sourceProgram (Labels.done, v) := rfl
      rw [StateTransition.reaches_eval run.to_reflTransGen] at evalX
      have evDone : (Labels.done, v) ∈ StateTransition.eval sourceNext (Labels.done, v) :=
        StateTransition.mem_eval.mpr ⟨.refl, halted_stop done⟩
      have eq := Part.mem_unique evalX evDone
      have good' : out t.2 := good
      rw [eq] at good'
      exact ⟨⟨u tapePC, u a, u b, .refl, accept⟩, (outEq stable).mp good'⟩
    | some y =>
      rw [hstep] at round
      obtain ⟨v, path', stable, he⟩ := round
      obtain ⟨run, out'⟩ := ih (Labels.fetch, v) path' v rfl (fixedAfter const stable) ((codeEq stable).trans uc)
      rw [he] at run
      exact ⟨accepts_prepend hstep run, (outEq stable).mp out'⟩
  · rintro ⟨⟨q, a', b', path, halt⟩, good⟩
    have lift {x y : CMState} (run : StateTransition.Reaches f x y) :
        M y.1 = .accept → ∀ u, counterView u = x → InterpreterConstants u →
          u code = s code → out u → SourceSuccess (Labels.fetch, u) out := by
      induction run using Relation.ReflTransGen.head_induction_on with
      | refl =>
        intro accept u same const uc good
        have stop : f y = none := by
          obtain ⟨pc, α, β⟩ := y
          change M pc = .accept at accept
          simp only [f, RobustGap.cmStep, accept]
        have round := interpreterRound u const
        rw [uc] at round
        change (match f (counterView u) with | none => _ | some y => _) at round
        rw [same, stop] at round
        obtain ⟨_, v, run, stable⟩ := round
        exact ⟨(Labels.done, v), run.to_reflTransGen, by rfl, (outEq stable).mpr good⟩
      | @head x z step tail ih =>
        intro accept u same const uc good
        have round := interpreterRound u const
        rw [uc] at round
        change (match f (counterView u) with | none => _ | some y => _) at round
        rw [same, show f x = some z from step] at round
        obtain ⟨v, run, stable, counter⟩ := round
        exact (success_after run.to_reflTransGen out).mpr
          (ih accept v counter (fixedAfter const stable) ((codeEq stable).trans uc) ((outEq stable).mpr good))
    exact lift path halt s rfl fixed rfl good


end StationSource
end LocalField

