import LocalField.ArithmeticDestinations
import LocalField.BankWalks
import LocalField.StationCleanup

namespace LocalField

abbrev JobWalk (code : List JobMacro) (M : ℕ) := UnitReaches (jobUnitStep code M)

/-- Existence of a stopped continuation in the addressed job model. -/
def JobTerminates (code : List JobMacro) (M : ℕ) (s : JobUnitState) : Prop :=
  ∃ t, JobWalk code M s t ∧ jobUnitStep code M t = none

private theorem JobTerminates.prepend {code : List JobMacro} {M : ℕ} {s t : JobUnitState}
    (run : JobWalk code M s t) (ends : JobTerminates code M t) :
    JobTerminates code M s := by
  obtain ⟨u, walk, stop⟩ := ends
  exact ⟨u, run.trans walk, stop⟩

private theorem job_drain (code : List JobMacro) (M a b : ℕ) :
    JobTerminates code M ⟨.drainN, a, b⟩ := by
  induction b with
  | zero => exact ⟨_, .refl, rfl⟩
  | succ b ih => exact JobTerminates.prepend (.single (by simp [jobUnitStep])) ih

private theorem job_transfers {code : List JobMacro} {M pc yes : ℕ}
    {no : Option ℕ} {rows : ArithmeticRole → Option ArithmeticRow}
    (one : ∀ r a b, jobUnitStep code M ⟨.row pc r, a, b⟩ =
      (arithmeticStep rows M ⟨r, a, b⟩).map (routeUnit pc yes no))
    (terminal : rows .yes = none ∧ rows .no = none ∧ rows .fault = none)
    {s t : ArithmeticState} (run : UnitReaches (arithmeticStep rows M) s t) :
    JobWalk code M (routeUnit pc yes no s) (routeUnit pc yes no t) := by
  induction run with
  | refl => exact .refl
  | @tail x z _ step ih =>
    refine ih.tail ?_
    obtain ⟨r, a, b⟩ := x
    cases r
    case yes => simp [arithmeticStep, terminal.1] at step
    case no => simp [arithmeticStep, terminal.2.1] at step
    case fault => simp [arithmeticStep, terminal.2.2] at step
    all_goals simp only [routeUnit, one, step, Option.map_some]

private abbrev JobContinuation (code : List JobMacro) (M pc : ℕ) :=
  ∀ a b, a ≤ M → b ≤ M → JobTerminates code M ⟨.row pc .scratch, a, b⟩

private theorem job_slot {code : List JobMacro} {M pc yes a b : ℕ}
    {no : Option ℕ} {rows : ArithmeticRole → Option ArithmeticRow} {r : ArithmeticRole}
    (one : ∀ r a b, jobUnitStep code M ⟨.row pc r, a, b⟩ =
      (arithmeticStep rows M ⟨r, a, b⟩).map (routeUnit pc yes no))
    (terminal : rows .yes = none ∧ rows .no = none ∧ rows .fault = none)
    (inside : UnitInSquare M ⟨r, a, b⟩)
    (ends : ∃ t, UnitReaches (arithmeticStep rows M) ⟨r, a, b⟩ t ∧ arithmeticStep rows M t = none)
    (success : JobContinuation code M yes)
    (blocked : ∀ a b, a ≤ M → b ≤ M → JobTerminates code M
      ⟨no.elim .drainN (fun p => .row p .scratch), a, b⟩) :
    JobTerminates code M ⟨.row pc r, a, b⟩ := by
  by_cases external : r = .yes ∨ r = .no ∨ r = .fault
  · obtain rfl | rfl | rfl := external
    · exact ⟨_, .refl, by simp [one, arithmeticStep, terminal.1]⟩
    · exact ⟨_, .refl, by simp [one, arithmeticStep, terminal.2.1]⟩
    · exact ⟨_, .refl, by simp [one, arithmeticStep, terminal.2.2]⟩
  · obtain ⟨t, walk, stop⟩ := ends
    have cap : UnitInSquare M t := by
      clear stop
      induction walk with
      | refl => exact inside
      | tail _ step ih => exact Banks.arithmetic_stays ih step
    have lifted := job_transfers one terminal walk
    have role : routeUnit pc yes no ⟨r, a, b⟩ = ⟨.row pc r, a, b⟩ := by
      cases r <;> simp_all [routeUnit]
    rw [role] at lifted
    refine JobTerminates.prepend lifted ?_
    obtain ⟨r', a', b'⟩ := t
    cases r'
    case yes => exact success _ _ cap.1 cap.2
    case no => exact blocked _ _ cap.1 cap.2
    case fault => exact job_drain _ _ _ _
    all_goals exact ⟨_, .refl, by simp only [routeUnit, one, stop, Option.map_none]⟩

private theorem job_mul_slot {code : List JobMacro} {M pc d next a b : ℕ} {r : ArithmeticRole}
    (line : code[pc]? = some (.mul d next)) (positive : 0 < d)
    (ha : a ≤ M) (hb : b ≤ M) (legal : legalMulRole d r)
    (success : JobContinuation code M next) :
    JobTerminates code M ⟨.row pc r, a, b⟩ :=
  job_slot (no := none) (rows := mulRow d)
    (by intros; simp only [jobUnitStep, line]) ⟨rfl, rfl, rfl⟩ ⟨ha, hb⟩
    (unitMul_terminates M d ⟨r, a, b⟩ positive ⟨ha, hb⟩ legal)
    success (fun a b _ _ => job_drain _ _ a b)

private theorem job_div_slot {code : List JobMacro} {M pc d yes no a b : ℕ} {r : ArithmeticRole}
    (line : code[pc]? = some (.div d yes no)) (positive : 0 < d)
    (ha : a ≤ M) (hb : b ≤ M) (legal : legalDivRole d false r)
    (success : JobContinuation code M yes) (blocked : JobContinuation code M no) :
    JobTerminates code M ⟨.row pc r, a, b⟩ :=
  job_slot (no := some no) (rows := divRow d)
    (by intros; simp only [jobUnitStep, line]) ⟨rfl, rfl, rfl⟩ ⟨ha, hb⟩
    (unitDivision_terminates false M d ⟨r, a, b⟩ positive ⟨ha, hb⟩ legal) success blocked

private theorem job_bad_entry {code : List JobMacro} {M pc a b : ℕ}
    {row : JobMacro}
    (line : code[pc]? = some row)
    (arithmetic : (∃ d next, row = .mul d next) ∨ ∃ d yes no, row = .div d yes no)
    (bad : b ≠ 0 ∨ a = 0) :
    JobTerminates code M ⟨.row pc .scratch, a, b⟩ := by
  refine JobTerminates.prepend ?_ (job_drain code M a b)
  by_cases hb : b = 0
  · have ha := bad.resolve_left (not_not_intro hb)
    subst a
    subst b
    refine .head (b := ⟨.row pc .input, 0, 0⟩) ?_ (.single ?_)
    all_goals
      obtain ⟨_, _, rfl⟩ | ⟨_, _, _, rfl⟩ := arithmetic <;>
        simp [jobUnitStep, line, arithmeticStep, mulRow, divRow, routeUnit]
  · refine .single ?_
    obtain ⟨_, _, rfl⟩ | ⟨_, _, _, rfl⟩ := arithmetic <;>
      simp [jobUnitStep, line, arithmeticStep, mulRow, divRow, routeUnit, hb]

private theorem job_id {code : List JobMacro} {M pc next a b : ℕ} {r : ArithmeticRole}
    (line : code[pc]? = some (.id next))
    (success : JobTerminates code M ⟨.row next .scratch, a, b⟩) :
    JobTerminates code M ⟨.row pc r, a, b⟩ :=
  JobTerminates.prepend (.single (by simp [jobUnitStep, line])) success

private theorem job_down {code : List JobMacro} {M pc next a b : ℕ} {r : ArithmeticRole}
    (line : code[pc]? = some (.down next))
    (success : JobTerminates code M ⟨.row next .scratch, a - 1, b⟩) :
    JobTerminates code M ⟨.row pc r, a, b⟩ := by
  by_cases zero : a = 0
  · exact JobTerminates.prepend (.single (by simp [jobUnitStep, line, zero])) (job_drain code M a b)
  · exact JobTerminates.prepend (.single (by simp [jobUnitStep, line, zero])) success

/-- Arithmetic roles selected by the macro table, with scratch at the
single-row macro instructions. -/
def EmittedJobRole (code : List JobMacro) (s : JobUnitState) : Prop :=
  match s.role with
  | .drainN => True
  | .row pc r => code[pc]?.elim True fun
    | .mul d _ => legalMulRole d r
    | .div d _ _ => legalDivRole d false r
    | .id _ | .down _ => r = .scratch

private theorem job_valid_mul {code : List JobMacro} {pc d next a b : ℕ} {r : ArithmeticRole}
    (line : code[pc]? = some (.mul d next)) (valid : EmittedJobRole code ⟨.row pc r, a, b⟩) :
    legalMulRole d r := by
  simpa only [EmittedJobRole, line, Option.elim_some] using valid

private theorem job_valid_div {code : List JobMacro} {pc d yes no a b : ℕ} {r : ArithmeticRole}
    (line : code[pc]? = some (.div d yes no)) (valid : EmittedJobRole code ⟨.row pc r, a, b⟩) :
    legalDivRole d false r := by
  simpa only [EmittedJobRole, line, Option.elim_some] using valid

private theorem job_code_row {rom : Array RomOp} {suffix : List JobMacro}
    {pc offset : ℕ} {op : RomOp} (er : rom[pc]? = some op) (inside : offset < romWidth op) :
    (jobPrefix rom.toList ++ suffix)[jobAddress rom.toList pc + offset]? =
      (jobBlock (jobAddress rom.toList) (jobPrefix rom.toList).length
        (jobAddress rom.toList pc) op)[offset]? := by
  rw [jobPrefix_length]
  exact jobPrefix_get (Array.getElem?_toList.trans er) inside

private theorem job_prefix_header (rom : Array RomOp) (closed : romClosed rom)
    (suffix : List JobMacro) (M pc : ℕ) (valid : rom[pc]?.isSome)
    (cleanup : JobContinuation (jobPrefix rom.toList ++ suffix) M (jobPrefix rom.toList).length) :
    JobContinuation (jobPrefix rom.toList ++ suffix) M (jobAddress rom.toList pc) := by
  intro a b ha hb
  by_cases normal : b = 0 ∧ 0 < a
  · obtain ⟨rfl, hp⟩ := normal
    rcases jobPrefix_exits rom closed M ⟨pc, a⟩ valid hp ha with ⟨a', ha', run⟩ | ⟨a', run⟩
    · have h : jobAddress rom.toList rom.size = (jobPrefix rom.toList).length := by
        rw [jobPrefix_length, Array.length_toList]
      simp only [h] at run
      exact JobTerminates.prepend (jobWalk_append run) (cleanup a' 0 ha' (Nat.zero_le _))
    · exact JobTerminates.prepend (jobWalk_append run) (job_drain _ _ a' 0)
  · have bad : b ≠ 0 ∨ a = 0 := by omega
    cases h : rom[pc]? with
    | none => simp [h] at valid
    | some op =>
      have loc := job_code_row (suffix := suffix) h (offset := 0) (by cases op <;> simp [romWidth])
      cases op with
      | inc d next =>
        simp [jobBlock] at loc
        exact job_bad_entry loc (Or.inl ⟨_, _, rfl⟩) bad
      | dec d y n =>
        simp [jobBlock] at loc
        exact job_bad_entry loc (Or.inr ⟨_, _, _, rfl⟩) bad
      | jump next =>
        simp [jobBlock] at loc
        exact job_bad_entry loc (Or.inl ⟨_, _, rfl⟩) bad
      | halt =>
        simp [jobBlock] at loc
        exact job_id loc (cleanup a b ha hb)

private theorem job_prefix_clock (rom : Array RomOp) (closed : romClosed rom)
    (suffix : List JobMacro) (M pc address next a b : ℕ) (r : ArithmeticRole) {op : RomOp}
    (h : rom[pc]? = some op) (edge : next ∈ op.labels)
    (line : (jobPrefix rom.toList ++ suffix)[address]? = some (.mul 251 (jobAddress rom.toList next)))
    (ha : a ≤ M) (hb : b ≤ M) (valid : legalMulRole 251 r)
    (cleanup : JobContinuation (jobPrefix rom.toList ++ suffix) M (jobPrefix rom.toList).length) :
    JobTerminates (jobPrefix rom.toList ++ suffix) M ⟨.row address r, a, b⟩ := by
  have bound := closed op (List.mem_of_getElem? (Array.getElem?_toList.trans h)) next edge
  have nextValid : rom[next]?.isSome := by rw [Array.getElem?_eq_getElem bound]; trivial
  exact job_mul_slot line (by decide) ha hb valid
    (job_prefix_header rom closed suffix M next nextValid cleanup)

/-- Any injected role in the ROM expansion reaches a stop once the cleanup
entry is known to terminate for arbitrary coordinates. -/
theorem job_prefix_roles_terminate (rom : Array RomOp) (closed : romClosed rom)
    (suffix : List JobMacro) (M address a b : ℕ) (r : ArithmeticRole)
    (inside : address < (jobPrefix rom.toList).length) (ha : a ≤ M) (hb : b ≤ M)
    (valid : EmittedJobRole (jobPrefix rom.toList ++ suffix) ⟨.row address r, a, b⟩)
    (cleanup : ∀ a b, a ≤ M → b ≤ M → JobTerminates (jobPrefix rom.toList ++ suffix) M
      ⟨.row (jobPrefix rom.toList).length .scratch, a, b⟩) :
    JobTerminates (jobPrefix rom.toList ++ suffix) M ⟨.row address r, a, b⟩ := by
  rw [jobPrefix_length] at inside
  obtain ⟨pc, offset, op, h, ho, rfl⟩ := jobAddress_cover rom.toList address inside
  rw [Array.getElem?_toList] at h
  let clock (address next a b : ℕ) (r : ArithmeticRole) :=
    job_prefix_clock rom closed suffix M pc address next a b r h
  cases op with
  | jump next =>
    have off : offset = 0 := by simpa [romWidth] using ho
    subst offset
    have line := job_code_row (suffix := suffix) h ho
    simp [jobBlock] at line valid ⊢
    exact clock _ next a b r (by simp [RomOp.labels]) line ha hb (job_valid_mul line valid) cleanup
  | inc operand next =>
    change offset < 2 at ho
    have first := job_code_row (suffix := suffix) h (offset := 0) (by simp [romWidth])
    have second := job_code_row (suffix := suffix) h (offset := 1) (by simp [romWidth])
    simp [jobBlock] at first second
    have clockEnds (a b : ℕ) (r : ArithmeticRole) (ha : a ≤ M) (hb : b ≤ M)
        (legal : legalMulRole 251 r) :=
      clock _ next a b r (by simp [RomOp.labels]) second ha hb legal cleanup
    interval_cases offset
    · simp only [Nat.add_zero] at valid ⊢
      exact job_mul_slot first (by simp [primeOperand]) ha hb (job_valid_mul first valid)
        (fun a b ha hb => clockEnds a b .scratch ha hb trivial)
    · exact clockEnds a b r ha hb (job_valid_mul second valid)
  | dec operand yes no =>
    change offset < 3 at ho
    have first := job_code_row (suffix := suffix) h (offset := 0) (by simp [romWidth])
    have second := job_code_row (suffix := suffix) h (offset := 1) (by simp [romWidth])
    have third := job_code_row (suffix := suffix) h (offset := 2) (by simp [romWidth])
    simp [jobBlock] at first second third
    have yesEnds (a b : ℕ) (r : ArithmeticRole) (ha : a ≤ M) (hb : b ≤ M)
        (legal : legalMulRole 251 r) :=
      clock _ yes a b r (by simp [RomOp.labels]) second ha hb legal cleanup
    have noEnds (a b : ℕ) (r : ArithmeticRole) (ha : a ≤ M) (hb : b ≤ M)
        (legal : legalMulRole 251 r) :=
      clock _ no a b r (by simp [RomOp.labels]) third ha hb legal cleanup
    interval_cases offset
    · simp only [Nat.add_zero] at valid ⊢
      exact job_div_slot first (by simp [primeOperand]) ha hb (job_valid_div first valid)
        (fun a b ha hb => yesEnds a b .scratch ha hb trivial)
        (fun a b ha hb => noEnds a b .scratch ha hb trivial)
    · exact yesEnds a b r ha hb (job_valid_mul second valid)
    · exact noEnds a b r ha hb (job_valid_mul third valid)
  | halt =>
    have off : offset = 0 := by simpa [romWidth] using ho
    subst offset
    have line := job_code_row (suffix := suffix) h ho
    simp [jobBlock] at line ⊢
    exact job_id line (cleanup a b ha hb)



private theorem job_strip_entry {code : List JobMacro} {M pc d : ℕ}
    (line : code[pc]? = some (.div d pc (pc + 1))) (hd : 1 < d)
    (done : JobContinuation code M (pc + 1)) (a b : ℕ) (ha : a ≤ M) (hb : b ≤ M) :
    JobTerminates code M ⟨.row pc .scratch, a, b⟩ := by
  by_cases normal : b = 0 ∧ 0 < a
  · obtain ⟨rfl, hp⟩ := normal
    have run := jobDiv_walk (a := a) line (M := M) (by omega) hp ha
    by_cases divides : d ∣ a
    · rw [ite_eq_left divides] at run
      exact JobTerminates.prepend run (job_strip_entry line hd done (a / d) 0
        ((Nat.div_le_self _ _).trans ha) hb)
    · rw [ite_eq_right divides] at run
      exact JobTerminates.prepend run (done a 0 ha hb)
  · exact job_bad_entry line (Or.inr ⟨_, _, _, rfl⟩) (by omega)
termination_by a
decreasing_by exact Nat.div_lt_self hp hd

private theorem job_exchange_entry {code : List JobMacro} {M pc d e finish : ℕ}
    (remove : code[pc]? = some (.div d (pc + 1) finish))
    (insert : code[pc + 1]? = some (.mul e pc))
    (hd : d.Prime) (he : 0 < e) (coprime : ¬ d ∣ e)
    (done : JobContinuation code M finish) (phase : Bool) (a b : ℕ)
    (ha : a ≤ M) (hb : b ≤ M) :
    JobTerminates code M ⟨.row (pc + phase.toNat) .scratch, a, b⟩ := by
  cases phase
  case false =>
    change JobTerminates code M ⟨.row pc .scratch, a, b⟩
    by_cases normal : b = 0 ∧ 0 < a
    · obtain ⟨rfl, hp⟩ := normal
      have run := jobDiv_walk (a := a) remove (M := M) hd.pos hp ha
      by_cases divides : d ∣ a
      · rw [ite_eq_left divides] at run
        have val : (a / d).factorization d + 1 = a.factorization d := by
          have hn := (Nat.div_pos (Nat.le_of_dvd hp divides) hd.pos).ne'
          calc
            (a / d).factorization d + 1 = (a / d * d).factorization d := by
              rw [Nat.factorization_mul hn hd.ne_zero, Finsupp.add_apply]
              rw [show d.factorization d = 1 by simp [hd.factorization]]
            _ = a.factorization d :=
              congrArg (fun n => n.factorization d) (Nat.div_mul_cancel divides)
        exact JobTerminates.prepend run (job_exchange_entry remove insert hd he coprime done true (a / d) 0
          ((Nat.div_le_self _ _).trans ha) hb)
      · rw [ite_eq_right divides] at run
        exact JobTerminates.prepend run (done a 0 ha hb)
    · exact job_bad_entry remove (Or.inr ⟨_, _, _, rfl⟩) (by omega)
  case true =>
    change JobTerminates code M ⟨.row (pc + 1) .scratch, a, b⟩
    by_cases normal : b = 0 ∧ 0 < a
    · obtain ⟨rfl, hp⟩ := normal
      have run := jobMul_walk (a := a) insert (M := M) he hp ha
      by_cases fit : a * e ≤ M
      · rw [ite_eq_left fit] at run
        have val : (a * e).factorization d = a.factorization d := by
          rw [Nat.factorization_mul hp.ne' he.ne', Finsupp.add_apply,
            Nat.factorization_eq_zero_of_not_dvd coprime, Nat.add_zero]
        exact JobTerminates.prepend run (job_exchange_entry remove insert hd he coprime done false (a * e) 0 fit hb)
      · rw [ite_eq_right fit] at run
        exact JobTerminates.prepend run (job_drain _ _ a 0)
    · exact job_bad_entry insert (Or.inl ⟨_, _, rfl⟩) (by omega)
termination_by 2 * a.factorization d + phase.toNat
decreasing_by
  · change 2 * (a / d).factorization d + 1 < 2 * a.factorization d + 0
    omega
  · change 2 * (a * e).factorization d + 0 < 2 * a.factorization d + 1
    omega

private theorem job_scratch_role (code : List JobMacro) (pc a b : ℕ) :
    EmittedJobRole code ⟨.row pc .scratch, a, b⟩ := by
  simp only [EmittedJobRole]
  cases code[pc]? with
  | none => trivial
  | some row => cases row <;> trivial

/-- The cleanup is a forward sequence of single rows, positive-prime strip
loops, and two-row exchanges that insert no factor of the removed prime. -/
private inductive CleanupTail (code : List JobMacro) : ℕ → Prop where
  | stop : CleanupTail code code.length
  | id {pc} : code[pc]? = some (.id (pc + 1)) → CleanupTail code (pc + 1) → CleanupTail code pc
  | down {pc} : code[pc]? = some (.down (pc + 1)) → CleanupTail code (pc + 1) → CleanupTail code pc
  | strip {pc d} : code[pc]? = some (.div d pc (pc + 1)) → 1 < d →
      CleanupTail code (pc + 1) → CleanupTail code pc
  | swap {pc d e} : code[pc]? = some (.div d (pc + 1) (pc + 2)) →
      code[pc + 1]? = some (.mul e pc) → d.Prime → 0 < e → (¬ d ∣ e) →
      CleanupTail code (pc + 2) → CleanupTail code pc

private theorem CleanupTail.terminates {code : List JobMacro} {M here address a b : ℕ} {r : ArithmeticRole}
    (tail : CleanupTail code here) (lo : here ≤ address) (ha : a ≤ M) (hb : b ≤ M)
    (valid : EmittedJobRole code ⟨.row address r, a, b⟩) :
    JobTerminates code M ⟨.row address r, a, b⟩ := by
  induction tail generalizing address a b r with
  | stop =>
    have line : code[address]? = none := List.getElem?_eq_none lo
    exact ⟨_, .refl, by simp [jobUnitStep, line]⟩
  | @id pc row _ ih =>
    by_cases h : address = pc
    · subst address
      exact job_id row (ih le_rfl ha hb (job_scratch_role ..))
    · exact ih (by omega) ha hb valid
  | @down pc row _ ih =>
    by_cases h : address = pc
    · subst address
      exact job_down row (ih le_rfl ((Nat.sub_le _ _).trans ha) hb (job_scratch_role ..))
    · exact ih (by omega) ha hb valid
  | @strip pc d row hd _ ih =>
    by_cases h : address = pc
    · subst address
      have done : JobContinuation code M (pc + 1) :=
        fun a b ha hb => ih le_rfl ha hb (job_scratch_role ..)
      exact job_div_slot row (by omega) ha hb (job_valid_div row valid)
        (job_strip_entry row hd done) done
    · exact ih (by omega) ha hb valid
  | @swap pc d e remove insert hd he coprime _ ih =>
    have done : JobContinuation code M (pc + 2) :=
      fun a b ha hb => ih le_rfl ha hb (job_scratch_role ..)
    have clean := job_exchange_entry remove insert hd he coprime done
    by_cases first : address = pc
    · subst address
      exact job_div_slot remove hd.pos ha hb (job_valid_div remove valid) (clean true) done
    · by_cases second : address = pc + 1
      · subst address
        exact job_mul_slot insert he ha hb (job_valid_mul insert valid) (clean false)
      · exact ih (by omega) ha hb valid

private theorem job_post_tail (interp : List JobMacro) (variant : Fin 3) :
    CleanupTail (interp ++ jobCleanup interp.length variant) (cleanupAddress interp + 2) := by
  have last := jobFinalAddress interp variant
  fin_cases variant
  · have h0 := afterScale_get interp 0 (i := 0) (by rfl)
    simp only [Nat.add_zero] at h0
    refine .id h0 ?_
    simpa [postRows] using (last ▸ (CleanupTail.stop (code := interp ++ jobCleanup interp.length 0)))
  · have h0 := afterScale_get interp 1 (i := 0) (by rfl)
    have h1 := afterScale_get interp 1 (i := 1) (by rfl)
    have h2 := afterScale_get interp 1 (i := 2) (by rfl)
    have h3 := afterScale_get interp 1 (i := 3) (by rfl)
    have h4 := afterScale_get interp 1 (i := 4) (by rfl)
    simp only [Nat.add_zero] at h0
    refine .down h0 (CleanupTail.swap (d := 5) (e := 7) h1 ?_ (by decide) (by decide) (by decide) ?_)
    · simpa [Nat.add_assoc] using h2
    · refine CleanupTail.swap (d := 7) (e := 10) ?_ ?_ (by decide) (by decide) (by decide) ?_
      · simpa [Nat.add_assoc] using h3
      · simpa [Nat.add_assoc] using h4
      · simpa [postRows, exchangeRows, Nat.add_assoc] using
          (last ▸ (CleanupTail.stop (code := interp ++ jobCleanup interp.length 1)))
  · have h0 := afterScale_get interp 2 (i := 0) (by rfl)
    have h1 := afterScale_get interp 2 (i := 1) (by rfl)
    have h2 := afterScale_get interp 2 (i := 2) (by rfl)
    have h3 := afterScale_get interp 2 (i := 3) (by rfl)
    have h4 := afterScale_get interp 2 (i := 4) (by rfl)
    have h5 := afterScale_get interp 2 (i := 5) (by rfl)
    simp only [Nat.add_zero] at h0
    refine .down h0 (.down h1 (CleanupTail.swap (d := 7) (e := 5) ?_ ?_ (by decide) (by decide) (by decide) ?_))
    · simpa [Nat.add_assoc] using h2
    · simpa [Nat.add_assoc] using h3
    · refine CleanupTail.swap (d := 5) (e := 14) ?_ ?_ (by decide) (by decide) (by decide) ?_
      · simpa [Nat.add_assoc] using h4
      · simpa [Nat.add_assoc] using h5
      · simpa [postRows, exchangeRows, Nat.add_assoc] using
          (last ▸ (CleanupTail.stop (code := interp ++ jobCleanup interp.length 2)))

private theorem job_post_and_scale (interp : List JobMacro) (variant : Fin 3) :
    CleanupTail (interp ++ jobCleanup interp.length variant) (cleanupAddress interp) := by
  have h0 := afterStrip_get interp variant (i := 0) (by rfl)
  have h1 := afterStrip_get interp variant (i := 1) (by rfl)
  simp only [Nat.add_zero] at h0
  refine .swap h0 h1 (by decide) ?_ ?_ (job_post_tail interp variant)
  · unfold exitFactor; split <;> decide
  · unfold exitFactor; split <;> decide

private theorem job_tail_strips {code : List JobMacro} (ps : List ℕ) (pc : ℕ)
    (factors : ∀ d ∈ ps, d.Prime)
    (look : ∀ i d, ps[i]? = some d → code[pc + i]? = some (.div d (pc + i) (pc + i + 1)))
    (tail : CleanupTail code (pc + ps.length)) :
    CleanupTail code pc := by
  induction ps generalizing pc with
  | nil => simpa using tail
  | cons d ps ih =>
    have line := look 0 d rfl
    simp only [Nat.add_zero] at line
    refine .strip line (factors d (by simp)).one_lt ?_
    apply ih (pc + 1) (fun q hq => factors q (List.mem_cons_of_mem _ hq))
    · intro i d hd
      simpa [Nat.add_assoc, Nat.add_comm i 1] using look (i + 1) d hd
    · simpa [Nat.add_assoc, Nat.add_comm ps.length 1] using tail

private theorem station_cleanup_tail (interp : List JobMacro) (variant : Fin 3) :
    CleanupTail (interp ++ jobCleanup interp.length variant) interp.length := by
  refine job_tail_strips cleanupPrimes interp.length cleanupPrimes_prime ?_
    (job_post_and_scale interp variant)
  intro i d hd
  have h := concat_get (interp := interp) (suffix :=
    exchangeRows (cleanupAddress interp) 19 (exitFactor variant) (cleanupAddress interp + 2) ++
      postRows (cleanupAddress interp + 2) variant) (stripRows_get interp.length hd)
  simpa [jobCleanup, cleanupAddress, exitFactor, List.append_assoc] using h

private theorem job_with_cleanup_terminates (rom : Array RomOp) (closed : romClosed rom)
    (variant : Fin 3) (M : ℕ) (s : JobUnitState) (ha : s.a ≤ M) (hb : s.b ≤ M)
    (valid : EmittedJobRole (jobPrefix rom.toList ++ jobCleanup (jobPrefix rom.toList).length variant) s) :
    JobTerminates (jobPrefix rom.toList ++ jobCleanup (jobPrefix rom.toList).length variant) M s := by
  let interp := jobPrefix rom.toList
  let suffix := jobCleanup interp.length variant
  have tail : CleanupTail (interp ++ suffix) interp.length := station_cleanup_tail interp variant
  change JobTerminates (interp ++ suffix) M s
  change EmittedJobRole (interp ++ suffix) s at valid
  obtain ⟨role, a, b⟩ := s
  cases role with
  | drainN => exact job_drain (interp ++ suffix) M a b
  | row address r =>
    by_cases inPrefix : address < interp.length
    · exact job_prefix_roles_terminate rom closed suffix M address a b r
        inPrefix ha hb valid (fun a b ha hb => tail.terminates le_rfl ha hb (job_scratch_role ..))
    · exact tail.terminates (Nat.le_of_not_gt inPrefix) ha hb valid

/-- All three addressed station jobs terminate on every finite square,
including arbitrary arithmetic roles and coordinate pairs. -/
theorem station_job_walks_terminate (variant : Fin 3) (M : ℕ) (s : JobUnitState)
    (ha : s.a ≤ M) (hb : s.b ≤ M) (valid : EmittedJobRole (fullStationJob variant) s) :
    JobTerminates (fullStationJob variant) M s :=
  job_with_cleanup_terminates printerROM printerROM_closed variant M s ha hb valid


/-- The final address encodes the Y drain. It lowers the scratch coordinate
until zero, just as the N drain does. -/
def jobStepWithY (code : List JobMacro) (M : ℕ) (s : JobUnitState) : Option JobUnitState :=
  if s.role = .row code.length .scratch then
    if s.b = 0 then none else some {s with b := s.b - 1}
  else jobUnitStep code M s

private theorem jobStepWithY_extends {code : List JobMacro} {M : ℕ} {s t : JobUnitState}
    (step : jobUnitStep code M s = some t) : jobStepWithY code M s = some t := by
  have ordinary : s.role ≠ .row code.length .scratch := by
    intro final
    simp [jobUnitStep, final] at step
  simpa [jobStepWithY, ordinary] using step

private theorem job_Y_drain (code : List JobMacro) (M a b : ℕ) :
    UnitReaches (jobStepWithY code M) ⟨.row code.length .scratch, a, b⟩
      (jobUnitEntry code.length a) := by
  induction b with
  | zero => exact .refl
  | succ b ih => exact .head (by simp [jobStepWithY]) ih

/-- Termination includes the two physical output drains, with Y represented
by the final address and both drains stopping at scratch coordinate zero. -/
theorem station_full_walks_terminate (variant : Fin 3) (M : ℕ) (s : JobUnitState)
    (ha : s.a ≤ M) (hb : s.b ≤ M) (valid : EmittedJobRole (fullStationJob variant) s) :
    ∃ t, UnitReaches (jobStepWithY (fullStationJob variant) M) s t ∧
      jobStepWithY (fullStationJob variant) M t = none := by
  let code := fullStationJob variant
  change ∃ t, UnitReaches (jobStepWithY code M) s t ∧ jobStepWithY code M t = none
  obtain ⟨t, walk, stop⟩ : JobTerminates code M s := station_job_walks_terminate variant M s ha hb valid
  have extended : UnitReaches (jobStepWithY code M) s t := by
    clear stop
    induction walk with
    | refl => exact .refl
    | tail _ step ih => exact ih.tail (jobStepWithY_extends step)
  by_cases final : t.role = .row code.length .scratch
  · obtain ⟨r, a, b⟩ := t
    change r = .row code.length .scratch at final
    subst r
    exact ⟨_, extended.trans (job_Y_drain code M a b), by simp [jobStepWithY, jobUnitEntry]⟩
  · exact ⟨t, extended, by simpa [jobStepWithY, final] using stop⟩



private def JobMacro.destinations : JobMacro → List ℕ
  | .mul _ next | .id next | .down next => [next]
  | .div _ yes no => [yes, no]

private abbrev JobTargetsPresent (code : List JobMacro) : Prop :=
  ∀ (pc : ℕ) (line : JobMacro), code[pc]? = some line → ∀ next ∈ line.destinations, next ≤ code.length

private theorem CleanupTail.targets {code : List JobMacro} {start : ℕ}
    (suffix : CleanupTail code start) {pc : ℕ} {row : JobMacro}
    (low : start ≤ pc) (line : code[pc]? = some row) (next : ℕ)
    (target : next ∈ row.destinations) : next ≤ code.length := by
  have inCode := (List.getElem?_eq_some_iff.mp line).1
  induction suffix with
  | stop => omega
  | @id first known _ ih =>
    by_cases h : pc = first
    · subst pc
      rw [known, Option.some.injEq] at line
      subst row
      simp [JobMacro.destinations] at target
      omega
    · exact ih (by omega)
  | @down first known _ ih =>
    by_cases h : pc = first
    · subst pc
      rw [known, Option.some.injEq] at line
      subst row
      simp [JobMacro.destinations] at target
      omega
    · exact ih (by omega)
  | @strip first d known _ _ ih =>
    by_cases h : pc = first
    · subst pc
      rw [known, Option.some.injEq] at line
      subst row
      simp [JobMacro.destinations] at target
      omega
    · exact ih (by omega)
  | @swap first d e remove insert _ _ _ _ ih =>
    have space := (List.getElem?_eq_some_iff.mp insert).1
    by_cases h : pc = first
    · subst pc
      rw [remove, Option.some.injEq] at line
      subst row
      simp [JobMacro.destinations] at target
      omega
    · by_cases h' : pc = first + 1
      · subst pc
        rw [insert, Option.some.injEq] at line
        subst row
        simp [JobMacro.destinations] at target
        omega
      · exact ih (by omega)

private theorem job_block_address {rom : Array RomOp} {pc offset : ℕ} {op : RomOp}
    (entry : rom[pc]? = some op) (bound : offset < romWidth op) :
    jobAddress rom.toList pc + offset < (jobPrefix rom.toList).length := by
  have lookup := job_code_row (suffix := []) entry bound
  simp only [List.append_nil] at lookup
  have written : offset < (jobBlock (jobAddress rom.toList) (jobPrefix rom.toList).length
      (jobAddress rom.toList pc) op).length := by simpa only [jobBlock_length] using bound
  rw [List.getElem?_eq_getElem written] at lookup
  exact (List.getElem?_eq_some_iff.mp lookup).1

private theorem job_rom_address {rom : Array RomOp} (closed : romClosed rom) {pc : ℕ} {op : RomOp}
    (entry : rom[pc]? = some op) {next : ℕ} (edge : next ∈ op.labels) :
    jobAddress rom.toList next < (jobPrefix rom.toList).length := by
  have inside := closed op (List.mem_of_getElem? (Array.getElem?_toList.trans entry)) next edge
  have lookup := Array.getElem?_eq_getElem (xs := rom) inside
  have h := job_block_address lookup (offset := 0) (by cases rom[next] <;> simp [romWidth])
  simpa only [Nat.add_zero] using h

private theorem job_with_cleanup_targets (rom : Array RomOp) (closed : romClosed rom) (variant : Fin 3) :
    JobTargetsPresent (jobPrefix rom.toList ++ jobCleanup (jobPrefix rom.toList).length variant) := by
  let interp := jobPrefix rom.toList
  let suffix := jobCleanup interp.length variant
  have core : ∀ t, t ≤ interp.length → t ≤ (interp ++ suffix).length := by
    intro t ht
    simp only [List.length_append]
    exact ht.trans (Nat.le_add_right _ _)
  intro atPC row line next edge
  change (interp ++ suffix)[atPC]? = some row at line
  change next ≤ (interp ++ suffix).length
  by_cases early : atPC < interp.length
  · rw [show interp.length = jobAddress rom.toList rom.toList.length from jobPrefix_length _] at early
    obtain ⟨pc, off, op, h, ho, rfl⟩ := jobAddress_cover rom.toList atPC early
    rw [Array.getElem?_toList] at h
    have loc := job_code_row (suffix := suffix) h ho
    rw [loc] at line
    have internal (i : ℕ) (inside : i < romWidth op) :
        jobAddress rom.toList pc + i ≤ interp.length := (job_block_address h inside).le
    have jump (t : ℕ) (dest : t ∈ op.labels) :
        jobAddress rom.toList t ≤ interp.length := (job_rom_address closed h dest).le
    apply core
    cases op with
    | halt =>
      have eq : off = 0 := by simpa [romWidth] using ho
      subst off
      simp [jobBlock] at line
      subst row
      simp [JobMacro.destinations] at edge
      exact edge.le
    | jump t =>
      have eq : off = 0 := by simpa [romWidth] using ho
      subst off
      simp [jobBlock] at line
      subst row
      simp [JobMacro.destinations] at edge
      rw [edge]
      exact jump t (by simp [RomOp.labels])
    | inc d t =>
      change off < 2 at ho
      interval_cases off <;> simp [jobBlock] at line <;> subst row <;>
        simp [JobMacro.destinations] at edge <;> rw [edge]
      · exact internal 1 (by simp [romWidth])
      · exact jump t (by simp [RomOp.labels])
    | dec d y n =>
      change off < 3 at ho
      interval_cases off <;> simp [jobBlock] at line <;> subst row <;>
        simp [JobMacro.destinations] at edge
      · rcases edge with h' | h'
        · rw [h']; exact internal 1 (by simp [romWidth])
        · rw [h']; exact internal 2 (by simp [romWidth])
      · rw [edge]; exact jump y (by simp [RomOp.labels])
      · rw [edge]; exact jump n (by simp [RomOp.labels])
  · exact (station_cleanup_tail interp variant).targets (Nat.le_of_not_gt early) line next edge



private def jobRolePresent (instruction : JobMacro) (r : ArithmeticRole) : Prop :=
  match instruction with
  | .mul d _ => (mulRow d r).isSome
  | .div d _ _ => (divRow d r).isSome
  | .id _ | .down _ => r = .scratch

/-- Actual role vertices exclude absent arithmetic rows. The address just
past the macro list is the Y drain. -/
def JobVertex (code : List JobMacro) (s : JobUnitState) : Prop :=
  match s.role with
  | .drainN => True
  | .row pc r => (pc = code.length ∧ r = .scratch) ∨
      ∃ op, code[pc]? = some op ∧ jobRolePresent op r

private theorem job_vertex_entry {code : List JobMacro} {pc : ℕ} (bound : pc ≤ code.length) (a b : ℕ) :
    JobVertex code ⟨.row pc .scratch, a, b⟩ := by
  by_cases final : pc = code.length
  · exact Or.inl ⟨final, rfl⟩
  · have inside := lt_of_le_of_ne bound final
    refine Or.inr ⟨code[pc], List.getElem?_eq_getElem inside, ?_⟩
    cases code[pc] <;> simp [jobRolePresent, mulRow, divRow]

private theorem job_arithmetic_vertex {code : List JobMacro} {M pc yes : ℕ} {no : Option ℕ}
    {op : JobMacro} {rows : ArithmeticRole → Option ArithmeticRow}
    (line : code[pc]? = some op) (roles : ∀ r, jobRolePresent op r ↔ (rows r).isSome)
    (checked : ArithmeticDestinations rows) (hy : yes ≤ code.length)
    (hn : ∀ n ∈ no, n ≤ code.length) {s t : ArithmeticState}
    (step : arithmeticStep rows M s = some t) : JobVertex code (routeUnit pc yes no t) := by
  have supported := arithmetic_step_destination checked step
  obtain ⟨r, a, b⟩ := t
  cases r
  case yes => exact job_vertex_entry hy _ _
  case no =>
    cases no with
    | none => trivial
    | some n => exact job_vertex_entry (hn n (by simp)) _ _
  case fault => trivial
  all_goals exact Or.inr ⟨op, line, (roles _).mpr supported⟩

private theorem job_vertex_step {code : List JobMacro} {M : ℕ}
    (closed : JobTargetsPresent code) {s t : JobUnitState}
    (vertex : JobVertex code s) (step : jobStepWithY code M s = some t) :
    JobVertex code t := by
  obtain ⟨r, a, b⟩ := s
  cases r with
  | drainN =>
    simp [jobStepWithY, jobUnitStep] at step
    obtain ⟨_, rfl⟩ := step
    trivial
  | row pc r =>
    rcases vertex with ⟨rfl, rfl⟩ | ⟨op, line, present⟩
    · simp [jobStepWithY] at step
      obtain ⟨_, rfl⟩ := step
      exact Or.inl ⟨rfl, rfl⟩
    · have inside := (List.getElem?_eq_some_iff.mp line).1
      have ordinary : JobRole.row pc r ≠ .row code.length .scratch := by
        intro eq
        exact (Nat.ne_of_lt inside) (JobRole.row.inj eq).1
      have target := closed pc op line
      cases op with
      | mul d yes =>
        have move := arithmetic_has_step (rows := mulRow d) (M := M)
          (s := ⟨r, a, b⟩) present
        obtain ⟨u, move⟩ := move
        simp only [jobStepWithY, ite_eq_right (by exact ordinary), jobUnitStep,
          line, move, Option.map_some, Option.some.injEq] at step
        subst t
        exact job_arithmetic_vertex line (fun _ => Iff.rfl) (mul_destinations _)
          (target _ (by simp [JobMacro.destinations])) (by simp) move
      | div d yes no =>
        obtain ⟨u, move⟩ := arithmetic_has_step (rows := divRow d) (M := M)
          (s := ⟨r, a, b⟩) present
        simp only [jobStepWithY, ite_eq_right (by exact ordinary), jobUnitStep,
          line, move, Option.map_some, Option.some.injEq] at step
        subst t
        exact job_arithmetic_vertex line (fun _ => Iff.rfl) (div_destinations _)
          (target _ (by simp [JobMacro.destinations]))
          (fun n hn => by
            have h : no = n := by simpa using hn
            subst n
            exact target _ (by simp [JobMacro.destinations])) move
      | id next =>
        simp [jobStepWithY, ordinary, jobUnitStep, line] at step
        subst t
        exact job_vertex_entry (target _ (by simp [JobMacro.destinations])) _ _
      | down next =>
        simp [jobStepWithY, ordinary, jobUnitStep, line] at step
        split at step
        · have eq := Option.some.inj step
          subst t
          trivial
        · have eq := Option.some.inj step
          subst t
          exact job_vertex_entry (target _ (by simp [JobMacro.destinations])) _ _

private theorem job_vertex_stop {code : List JobMacro} {M : ℕ} {t : JobUnitState}
    (vertex : JobVertex code t) (stop : jobStepWithY code M t = none) :
    t.b = 0 ∧ (t.role = .drainN ∨ t.role = .row code.length .scratch) := by
  obtain ⟨r, a, b⟩ := t
  cases r with
  | drainN =>
    simp [jobStepWithY, jobUnitStep] at stop
    exact ⟨stop, Or.inl rfl⟩
  | row pc r =>
    rcases vertex with ⟨rfl, rfl⟩ | ⟨op, line, present⟩
    · simp [jobStepWithY] at stop
      exact ⟨stop, Or.inr rfl⟩
    · have inside := (List.getElem?_eq_some_iff.mp line).1
      have ordinary : JobRole.row pc r ≠ .row code.length .scratch := by
        intro eq
        exact (Nat.ne_of_lt inside) (JobRole.row.inj eq).1
      cases op with
      | mul d yes =>
        obtain ⟨u, move⟩ := arithmetic_has_step (rows := mulRow d) (M := M)
          (s := ⟨r, a, b⟩) present
        simp [jobStepWithY, ordinary, jobUnitStep, line, move] at stop
      | div d yes no =>
        obtain ⟨u, move⟩ := arithmetic_has_step (rows := divRow d) (M := M)
          (s := ⟨r, a, b⟩) present
        simp [jobStepWithY, ordinary, jobUnitStep, line, move] at stop
      | id next => simp [jobStepWithY, ordinary, jobUnitStep, line] at stop
      | down next =>
        simp [jobStepWithY, ordinary, jobUnitStep, line] at stop
        split at stop <;> contradiction

/-- Every emitted station vertex in the square reaches the designated Y or N
stop at scratch coordinate zero. -/
theorem station_walks_reach_drains (variant : Fin 3) (M : ℕ) (s : JobUnitState)
    (ha : s.a ≤ M) (hb : s.b ≤ M) (valid : EmittedJobRole (fullStationJob variant) s)
    (vertex : JobVertex (fullStationJob variant) s) :
    ∃ t, UnitReaches (jobStepWithY (fullStationJob variant) M) s t ∧ t.b = 0 ∧
      (t.role = .drainN ∨ t.role = .row (fullStationJob variant).length .scratch) := by
  let code := fullStationJob variant
  have closed : JobTargetsPresent code := job_with_cleanup_targets printerROM printerROM_closed variant
  obtain ⟨t, path, stop⟩ := station_full_walks_terminate variant M s ha hb valid
  change JobVertex code s at vertex
  change UnitReaches (jobStepWithY code M) s t at path
  have atT : JobVertex code t := by
    clear stop
    induction path with
    | refl => exact vertex
    | tail _ edge ih => exact job_vertex_step closed ih edge
  exact ⟨t, path, job_vertex_stop atT stop⟩


end LocalField

