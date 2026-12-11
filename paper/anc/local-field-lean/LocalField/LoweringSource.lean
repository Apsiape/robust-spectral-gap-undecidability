import LocalField.LoweringDivision

namespace LocalField
namespace Lowering

/-- The named source registers all lie below the compiler's first scratch operand A. -/
abbrev User := Fin 189
abbrev UserFile := User → ℕ
abbrev SourceState := ℕ × UserFile

def User.reg (p : User) : Reg := ⟨p.val, p.isLt.trans (by decide)⟩

def view (s : File) : UserFile := fun p => s (User.reg p)

def Ready (s : File) : Prop := s G = 0 ∧ s H = 0

@[simp] theorem view_write (s : File) (p : User) (v : ℕ) :
    view (write s (User.reg p) v) = Function.update (view s) p v := by
  funext q
  by_cases h : q = p
  · subst q
    simp [view]
  · have e : User.reg q ≠ User.reg p := fun he => h (Fin.ext (congrArg (fun r : Reg => r.val) he))
    simp [h, view, e]

theorem user_ne_scratch (p : User) (q : Reg) (h : 189 ≤ q.val) : User.reg p ≠ q := by
  intro e
  have hp := p.isLt
  have eq := congrArg Fin.val e
  change p.val = q.val at eq
  omega

theorem view_writeScratch (s : File) (p : Reg) (v : ℕ) (h : 189 ≤ p.val) :
    view (write s p v) = view s := by
  funext q
  exact write_other s (user_ne_scratch q p h) v

theorem view_quotFile (s : File) (a c d e : ℕ) : view (quotFile s a c d e) = view s := by
  funext p
  exact quotFile_other s a c d e (user_ne_scratch p A (by decide))
    (user_ne_scratch p C (by decide)) (user_ne_scratch p D (by decide))
    (user_ne_scratch p E (by decide))

theorem ready_write (s : File) {p : Reg} (g : G ≠ p) (h : H ≠ p) (v : ℕ) :
    Ready (write s p v) ↔ Ready s := by simp [Ready, g, h]

theorem ready_quotFile (s : File) (a c d e : ℕ) : Ready (quotFile s a c d e) ↔ Ready s := Iff.rfl

inductive Arith where
  | add | sub | mul | div | mod | pow
  deriving DecidableEq

def Arith.eval : Arith → ℕ → ℕ → ℕ
  | .add => (· + ·)
  | .sub => (· - ·)
  | .mul => (· * ·)
  | .div => (· / ·)
  | .mod => (· % ·)
  | .pow => sourcePower

def Arith.defined : Arith → ℕ → Prop
  | .div | .mod => (0 < ·)
  | _ => fun _ => True

instance (op : Arith) (n : ℕ) : Decidable (op.defined n) := by
  cases op <;> unfold Arith.defined <;> infer_instance

def Arith.output : Arith → Reg
  | .add | .sub | .mod => A
  | _ => C

private def Arith.block : Arith → Block
  | .add => move B A
  | .sub => subFrom A B
  | .mul => product A B C G H
  | .pow => power A B C D G H
  | _ => .incs A 0

def Arith.rows (op : Arith) (pc : ℕ) : List RomOp :=
  match op with
  | .div | .mod => quotRows pc
  | _ => op.block.rows pc

def Arith.width : Arith → ℕ
  | .div | .mod => 22
  | op => op.block.size

@[simp] theorem Arith.rows_length (op : Arith) (pc : ℕ) :
    (op.rows pc).length = op.width := by
  cases op <;> simp [Arith.rows, Arith.width]

inductive SourceInstr where
  | set (dst : User) (n : ℕ)
  | copy (dst src : User)
  | bin (op : Arith) (dst x y : User)
  | branch (src : User) (onZero : ℕ)
  | jump (dst : ℕ)
  | halt
  deriving DecidableEq

def SourceInstr.next : SourceInstr → SourceState → Option SourceState
  | .set dst n, (pc, s) => some (pc + 1, Function.update s dst n)
  | .copy dst src, (pc, s) => some (pc + 1, Function.update s dst (s src))
  | .bin op dst x y, (pc, s) =>
    if op.defined (s y) then some (pc + 1, Function.update s dst (op.eval (s x) (s y))) else none
  | .branch src z, (pc, s) => some (if s src = 0 then z else pc + 1, s)
  | .jump dst, (_, s) => some (dst, s)
  | .halt, _ => none

def capture (p q : User) : Block := clone (User.reg p) A H ;; clone (User.reg q) B H
def commit (p : Reg) (dst : User) : Block := clear (User.reg dst) ;; move p (User.reg dst)

def SourceInstr.rows (instruction : SourceInstr) (entry : ℕ → ℕ) (pc : ℕ) : List RomOp :=
  match instruction with
  | .set dst n => (clear (User.reg dst) ;; .incs (User.reg dst) n).rows pc
  | .copy dst src => (clone (User.reg src) A H ;; commit A dst).rows pc
  | .bin op dst x y =>
    let arith := pc + (capture x y).size
    (capture x y).rows pc ++ op.rows arith ++ (commit op.output dst).rows (arith + op.width)
  | .branch src z => [.dec (User.reg src) (pc + 1) (entry z), .inc (User.reg src) (pc + 2)]
  | .jump dst => [.jump (entry dst)]
  | .halt => [.halt]

private theorem capture_run {code : Array RomOp} {pc : ℕ} {p q : User}
    (fits : Fits code pc (capture p q)) (s : File) (hs : Ready s) :
    Advances code (pc, s)
      (pc + (capture p q).size, write (write s A (view s p)) B (view s q)) := by
  obtain ⟨left, right⟩ := fits.seq
  have h1 := run_clone left (user_ne_scratch p A (by decide))
    (user_ne_scratch p H (by decide)) (by decide) s hs.2
  have h2 := run_clone right (user_ne_scratch q B (by decide))
    (user_ne_scratch q H (by decide)) (by decide) (write s A (view s p))
    (by simpa [write_other _ (show H ≠ A by decide)] using hs.2)
  rw [write_other _ (user_ne_scratch q A (by decide))] at h2
  simpa [capture, Block.size, Nat.add_assoc, view] using h1.trans h2

private theorem commit_run {code : Array RomOp} {pc : ℕ} {p : Reg} {dst : User}
    (fits : Fits code pc (commit p dst))
    (hp : 189 ≤ p.val) (pg : G ≠ p) (ph : H ≠ p)
    (s : File) (hs : Ready s) :
    ∃ t, Advances code (pc, s) (pc + (commit p dst).size, t) ∧ Ready t ∧
      view t = Function.update (view s) dst (s p) := by
  obtain ⟨clr, transfer⟩ := fits.seq
  have hne := user_ne_scratch dst p hp
  have h1 := run_clear clr s
  have h2 := run_move transfer hne.symm (write s (User.reg dst) 0)
  have e : moveOut (write s (User.reg dst) 0) p (User.reg dst) =
      write (write s p 0) (User.reg dst) (s p) := by
    simp [moveOut, hne.symm, write_comm _ hne _ 0, write_write]
  rw [e] at h2
  refine ⟨_, by simpa [commit, Block.size, Nat.add_assoc] using h1.trans h2, ?_, ?_⟩
  · rwa [ready_write _ (user_ne_scratch dst G (by decide)).symm
      (user_ne_scratch dst H (by decide)).symm, ready_write _ pg ph]
  · rw [view_write, view_writeScratch _ _ _ hp]

private theorem arith_result {code : Array RomOp} {pc : ℕ} (op : Arith)
    (fits : RowsAt code pc (op.rows pc))
    (s : File) (hs : Ready s) (pos : op.defined (s B)) :
    ∃ t, Advances code (pc, s) (pc + op.width, t) ∧ Ready t ∧
      view t = view s ∧ t op.output = op.eval (s A) (s B) := by
  cases op
  · have path := run_move fits (show B ≠ A by decide) s
    refine ⟨_, path, ?_, ?_, ?_⟩
    · simpa [moveOut, ready_write _ (show G ≠ A by decide) (show H ≠ A by decide),
        ready_write _ (show G ≠ B by decide) (show H ≠ B by decide)] using hs
    · rw [moveOut, view_writeScratch _ A _ (by decide), view_writeScratch _ B _ (by decide)]
    · simp [Arith.output, Arith.eval, moveOut]
  · have path := run_subFrom fits (show A ≠ B by decide) s
    refine ⟨_, path, ?_, ?_, ?_⟩
    · simpa [ready_write _ (show G ≠ A by decide) (show H ≠ A by decide),
        ready_write _ (show G ≠ B by decide) (show H ≠ B by decide)] using hs
    · rw [view_writeScratch _ A _ (by decide), view_writeScratch _ B _ (by decide)]
    · rfl
  · have path := run_product fits (show A ≠ B by decide) (show A ≠ C by decide)
      (show A ≠ G by decide) (show A ≠ H by decide) (show B ≠ C by decide)
      (show B ≠ G by decide) (show B ≠ H by decide) (show C ≠ G by decide)
      (show C ≠ H by decide) (show G ≠ H by decide) s hs.1 hs.2
    refine ⟨_, path, ?_, ?_, ?_⟩
    · simpa [ready_write _ (show G ≠ C by decide) (show H ≠ C by decide),
        ready_write _ (show G ≠ A by decide) (show H ≠ A by decide)] using hs
    · rw [view_writeScratch _ C _ (by decide), view_writeScratch _ A _ (by decide)]
    · rfl
  · exact ⟨_, run_quot fits s hs.2 pos, (ready_quotFile ..).2 hs, view_quotFile .., rfl⟩
  · exact ⟨_, run_quot fits s hs.2 pos, (ready_quotFile ..).2 hs, view_quotFile .., rfl⟩
  · have path := run_power fits (show A ≠ B by decide) (show A ≠ C by decide)
      (show A ≠ D by decide) (show A ≠ G by decide) (show A ≠ H by decide)
      (show B ≠ C by decide) (show B ≠ D by decide) (show B ≠ G by decide)
      (show B ≠ H by decide) (show C ≠ D by decide) (show C ≠ G by decide)
      (show C ≠ H by decide) (show D ≠ G by decide) (show D ≠ H by decide)
      (show G ≠ H by decide) s hs.1 hs.2
    refine ⟨_, path, ?_, ?_, ?_⟩
    · simpa [ready_write _ (show G ≠ D by decide) (show H ≠ D by decide),
        ready_write _ (show G ≠ C by decide) (show H ≠ C by decide),
        ready_write _ (show G ≠ B by decide) (show H ≠ B by decide)] using hs
    · rw [view_writeScratch _ D _ (by decide), view_writeScratch _ C _ (by decide),
        view_writeScratch _ B _ (by decide)]
    · simp [Arith.eval, Arith.output, sourcePower, write_other _ (show C ≠ D by decide)]

/-- The exit of a fall-through fragment is the next source entry. Branch targets
are resolved through the same entry map used by the per-row certificates. -/
def RowFits (code : Array RomOp) (entry : ℕ → ℕ) (i : ℕ) (op : SourceInstr) : Prop :=
  let pc := entry i
  RowsAt code pc (op.rows entry pc) ∧ entry (i + 1) = pc + (op.rows entry pc).length

theorem row_step {code : Array RomOp} {entry : ℕ → ℕ} {i : ℕ} {op : SourceInstr}
    (layout : RowFits code entry i op) (s : File) (hs : Ready s) {x : SourceState}
    (step : op.next (i, view s) = some x) :
    ∃ t, Advances code (entry i, s) (entry x.1, t) ∧ Ready t ∧ view t = x.2 := by
  obtain ⟨fits, fall⟩ := layout
  cases op with
  | halt => simp [SourceInstr.next] at step
  | jump dst =>
    simp only [SourceInstr.next, Option.some.injEq] at step
    subst x
    exact ⟨s, .single (step_jump fits.1 s), hs, rfl⟩
  | branch p dst =>
    simp only [SourceInstr.next, Option.some.injEq] at step
    subst x
    have pop : code[entry i]? = some (.dec (User.reg p) (entry i + 1) (entry dst)) := fits.1
    have push : code[entry i + 1]? = some (.inc (User.reg p) (entry i + 2)) := fits.2.1
    by_cases h : view s p = 0
    · simp only [h, ite_true]
      exact ⟨s, .single (step_dec_zero pop h), hs, rfl⟩
    · simp only [ite_eq_right h, fall]
      have popStep := step_dec_pos pop h
      have pushStep := step_inc push (write s (User.reg p) (s (User.reg p) - 1))
      have e : s (User.reg p) - 1 + 1 = s (User.reg p) := by
        change s (User.reg p) ≠ 0 at h
        omega
      exact ⟨s, by simpa [e, SourceInstr.rows] using
        (Relation.TransGen.single popStep).tail pushStep, hs, rfl⟩
  | set dst n =>
    simp only [SourceInstr.next, Option.some.injEq] at step
    subst x
    have fit : Fits code (entry i) (clear (User.reg dst) ;; .incs (User.reg dst) n) := fits
    obtain ⟨clr, inc⟩ := fit.seq
    simp only [SourceInstr.rows, Block.rows_length] at fall
    refine ⟨write s (User.reg dst) n, ?_, ?_, view_write ..⟩
    · rw [fall]
      have clrPath := run_clear clr s
      have incPath := run_incs inc (write s (User.reg dst) 0)
      simpa [Block.size, write_write, Nat.add_assoc] using
        Relation.TransGen.trans_left clrPath incPath
    · exact (ready_write _ (user_ne_scratch dst G (by decide)).symm
        (user_ne_scratch dst H (by decide)).symm _).2 hs
  | copy dst src =>
    simp only [SourceInstr.next, Option.some.injEq] at step
    subst x
    have fit : Fits code (entry i) (clone (User.reg src) A H ;; commit A dst) := fits
    obtain ⟨copy, save⟩ := fit.seq
    have path := run_clone copy (user_ne_scratch src A (by decide))
      (user_ne_scratch src H (by decide)) (by decide) s hs.2
    obtain ⟨t, run, ready, out⟩ := commit_run save (show 189 ≤ A.val by decide)
      (by decide) (by decide) (write s A (view s src))
      ((ready_write _ (show G ≠ A by decide) (show H ≠ A by decide) _).2 hs)
    simp only [view_writeScratch _ A _ (by decide), write_same] at out
    refine ⟨t, ?_, ready, out⟩
    rw [fall]
    simpa [SourceInstr.rows, Block.size, Nat.add_assoc] using path.trans run
  | bin ar dst x' y =>
    by_cases pos : ar.defined (view s y)
    · simp only [SourceInstr.next, ite_eq_left pos, Option.some.injEq] at step
      subst x
      have facts := RowsAt.append.mp fits
      obtain ⟨capt, arithFit⟩ := RowsAt.append.mp facts.1
      simp only [Block.rows_length] at arithFit
      have save := facts.2
      simp only [List.length_append, Block.rows_length, Arith.rows_length, Nat.add_assoc] at save
      let captured := write (write s A (view s x')) B (view s y)
      have sReady : Ready captured := by
        dsimp only [captured]
        rw [ready_write _ (show G ≠ B by decide) (show H ≠ B by decide),
          ready_write _ (show G ≠ A by decide) (show H ≠ A by decide)]
        exact hs
      obtain ⟨v, runV, readyV, viewV, outV⟩ := arith_result ar arithFit captured sReady (by simpa [captured] using pos)
      have hp : 189 ≤ ar.output.val := by cases ar <;> decide
      have pg : G ≠ ar.output := by cases ar <;> decide
      have ph : H ≠ ar.output := by cases ar <;> decide
      have save' : Fits code (entry i + (capture x' y).size + ar.width) (commit ar.output dst) := by
        simpa only [Nat.add_assoc] using save
      obtain ⟨t, runT, readyT, outT⟩ := commit_run save' hp pg ph v readyV
      refine ⟨t, ?_, readyT, ?_⟩
      · rw [fall]
        simpa only [SourceInstr.rows, List.length_append, Block.rows_length,
          Arith.rows_length, Nat.add_assoc] using (capture_run capt s hs).trans (runV.trans runT)
      · rw [outT, viewV, outV]
        simp [captured, view_writeScratch _ A _ (by decide), view_writeScratch _ B _ (by decide),
          write_other _ (show A ≠ B by decide)]
    · simp [SourceInstr.next, pos] at step

theorem row_halt {code : Array RomOp} {entry : ℕ → ℕ} {i : ℕ}
    (layout : RowFits code entry i .halt) (s : File) :
    Halted code (entry i, s) := layout.1.1

private theorem arith_zero_no_eval {code : Array RomOp} {pc : ℕ} (op : Arith)
    (fit : RowsAt code pc (op.rows pc)) (s : File) (hs : Ready s)
    (bad : ¬ op.defined (s B)) (t : State) : t ∉ StateTransition.eval (next code) (pc, s) := by
  cases op with
  | add | sub | mul | pow => exact False.elim (bad trivial)
  | div | mod => exact quot_zero_no_eval fit s hs.2 (by simpa [Arith.defined] using bad) t

theorem row_inactive_no_eval {code : Array RomOp} {entry : ℕ → ℕ} {i : ℕ} {op : SourceInstr}
    (layout : RowFits code entry i op) (s : File) (hs : Ready s)
    (noStep : op.next (i, view s) = none) (noHalt : op ≠ .halt)
    (t : State) : t ∉ StateTransition.eval (next code) (entry i, s) := by
  cases op with
  | halt => exact False.elim (noHalt rfl)
  | set | copy | branch | jump => simp [SourceInstr.next] at noStep
  | bin ar dst x y =>
    have bad : ¬ ar.defined (view s y) := by simpa [SourceInstr.next] using noStep
    have fits := RowsAt.append.mp (RowsAt.append.mp layout.1).1
    simp only [Block.rows_length] at fits
    let captured := write (write s A (view s x)) B (view s y)
    have hready : Ready captured := by
      dsimp only [captured]
      rwa [ready_write _ (show G ≠ B by decide) (show H ≠ B by decide),
        ready_write _ (show G ≠ A by decide) (show H ≠ A by decide)]
    have no := arith_zero_no_eval ar fits.2 captured hready (by simpa [captured] using bad) t
    rwa [← StateTransition.reaches_eval (capture_run fits.1 s hs).to_reflTransGen] at no

def srcNext (program : Array SourceInstr) (s : SourceState) : Option SourceState :=
  (program[s.1]?).bind fun op => op.next s

def SourceHalted (program : Array SourceInstr) (s : SourceState) : Prop :=
  program[s.1]? = some .halt

/-- Source and ROM runs agree on acceptance and on all user registers at
success. The backward direction uses a nonempty run for every enabled source
instruction, so an infinite source run cannot reach a finite ROM halt. -/
theorem program_accepts_iff (code : Array RomOp) (program : Array SourceInstr)
    (entry : ℕ → ℕ)
    (layout : ∀ i op, program[i]? = some op → RowFits code entry i op)
    (missing : ∀ i, program[i]? = none → code[entry i]? = none)
    (i : ℕ) (r : File) (ready : Ready r) (P : UserFile → Prop) :
    (∃ s, StateTransition.Reaches (srcNext program) (i, view r) s ∧
        SourceHalted program s ∧ P s.2) ↔
    ∃ t, Reaches code (entry i, r) t ∧ Halted code t ∧ P (view t.2) := by
  constructor
  · rintro ⟨s, reach, halt, out⟩
    have lifted : ∃ t : File, Reaches code (entry i, r) (entry s.1, t) ∧
        Ready t ∧ view t = s.2 := by
      clear halt out
      induction reach with
      | refl => exact ⟨r, .refl, ready, rfl⟩
      | @tail x y _ step ih =>
        obtain ⟨u, path, hu, same⟩ := ih
        obtain ⟨j, f⟩ := x
        cases hop : program[j]? with
        | none => simp [srcNext, hop] at step
        | some op =>
          have e : op.next (j, view u) = some y := by
            rw [same]
            simpa [srcNext, hop] using step
          obtain ⟨v, hpath, hv, heq⟩ := row_step (layout j op hop) u hu e
          exact ⟨v, path.trans hpath.to_reflTransGen, hv, heq⟩
    obtain ⟨t, ht, _, eq⟩ := lifted
    exact ⟨(entry s.1, t), ht, row_halt (layout s.1 .halt halt) t, eq ▸ out⟩
  · rintro ⟨t, reach, halt, out⟩
    have evaluated : t ∈ StateTransition.eval (next code) (entry i, r) :=
      StateTransition.mem_eval.mpr ⟨reach, halted_stop halt⟩
    let Goal (x : State) := ∀ j u, x = (entry j, u) → Ready u →
      ∃ s, StateTransition.Reaches (srcNext program) (j, view u) s ∧
        SourceHalted program s ∧ P s.2
    suffices proof : Goal (entry i, r) from proof i r rfl ready
    refine eval_induction_advances evaluated ?_
    rintro x hx ih j u rfl hu
    cases hop : program[j]? with
    | none =>
      have hnone := missing j hop
      have stop : next code (entry j, u) = none := by simp [next, hnone]
      have eq := Part.mem_unique hx (StateTransition.mem_eval.mpr ⟨.refl, stop⟩)
      subst t
      have impossible : (none : Option RomOp) = some .halt := hnone.symm.trans halt
      contradiction
    | some op =>
      have fit := layout j op hop
      by_cases isHalt : op = .halt
      · subst op
        have stop := halted_stop (row_halt fit u)
        have eq := Part.mem_unique hx (StateTransition.mem_eval.mpr ⟨.refl, stop⟩)
        subst t
        exact ⟨(j, view u), .refl, hop, out⟩
      · cases he : op.next (j, view u) with
        | none => exact False.elim (row_inactive_no_eval fit u hu he isHalt t hx)
        | some y =>
          obtain ⟨v, path, hv, same⟩ := row_step fit u hu he
          obtain ⟨s, hs, hhalt, hout⟩ := ih (entry y.1, v) path y.1 v rfl hv
          rw [same] at hs
          have step : srcNext program (j, view u) = some y := by simp [srcNext, hop, he]
          exact ⟨s, hs.head step, hhalt, hout⟩


end Lowering
end LocalField

