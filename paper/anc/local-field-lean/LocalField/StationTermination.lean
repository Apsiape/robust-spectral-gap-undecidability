import LocalField.StationArithmetic

namespace LocalField

inductive AxisPotential where
  | a | b | reverseA | reverseB | flat
  deriving DecidableEq

inductive UnitMovement where
  | incA | decA | incB | decB | stay
  deriving DecidableEq

def SquareAction.movement (action : SquareAction) (success : Bool) : UnitMovement :=
  if success then
    match action with
    | .incA => .incA
    | .decA => .decA
    | .incB => .incB
    | .decB => .decB
    | .zeroA | .zeroB => .stay
  else .stay

private def UnitMovement.follows (move : UnitMovement) (source target : ArithmeticState) : Prop :=
  match move with
  | .incA => target.a = source.a + 1 ∧ target.b = source.b
  | .decA => source.a = target.a + 1 ∧ target.b = source.b
  | .incB => target.a = source.a ∧ target.b = source.b + 1
  | .decB => target.a = source.a ∧ source.b = target.b + 1
  | .stay => target.a = source.a ∧ target.b = source.b

private def AxisPotential.value (axis : AxisPotential) (M : ℕ) (s : ArithmeticState) : ℕ :=
  match axis with
  | .a => s.a
  | .b => s.b
  | .reverseA => M - s.a
  | .reverseB => M - s.b
  | .flat => 0

private def AxisPotential.delta : AxisPotential → UnitMovement → ℤ
  | .a, .incA | .b, .incB | .reverseA, .decA | .reverseB, .decB => 1
  | .a, .decA | .b, .decB | .reverseA, .incA | .reverseB, .incB => -1
  | _, _ => 0

structure UnitCertificate where
  phase : ℕ
  axis : AxisPotential
  tie : ℕ

/-- The finite edge check compares phases, then a coordinate potential, then a tie breaker. -/
def UnitCertificate.edge (source target : UnitCertificate) (move : UnitMovement) : Prop :=
  target.phase < source.phase ∨
    (target.phase = source.phase ∧ target.axis = source.axis ∧
      (source.axis.delta move < 0 ∨ (source.axis.delta move = 0 ∧ target.tie < source.tie)))

instance (source target : UnitCertificate) (move : UnitMovement) :
    Decidable (source.edge target move) := by unfold UnitCertificate.edge; infer_instance

def UnitRowsCertified (rows : ArithmeticRole → Option ArithmeticRow)
    (legal : ArithmeticRole → Prop) (cert : ArithmeticRole → UnitCertificate) : Prop :=
  ∀ r row, legal r → rows r = some row →
    legal row.success ∧ legal row.blocked ∧
      (cert r).edge (cert row.success) (row.action.movement true) ∧
      (cert r).edge (cert row.blocked) (row.action.movement false)

def UnitInSquare (M : ℕ) (s : ArithmeticState) : Prop := s.a ≤ M ∧ s.b ≤ M

private theorem arithmeticStep_branch {rows : ArithmeticRole → Option ArithmeticRow} {M : ℕ}
    {s t : ArithmeticState} (inside : UnitInSquare M s) (step : arithmeticStep rows M s = some t) :
    ∃ row, rows s.role = some row ∧ UnitInSquare M t ∧
      ((t.role = row.success ∧ (row.action.movement true).follows s t) ∨
        (t.role = row.blocked ∧ (row.action.movement false).follows s t)) := by
  obtain ⟨r, a, b⟩ := s
  obtain ⟨ha, hb⟩ := inside
  dsimp at ha hb
  cases hrow : rows r with
  | none => simp [arithmeticStep, hrow] at step
  | some row =>
    refine ⟨row, rfl, ?_⟩
    cases action : row.action
    all_goals
      simp [arithmeticStep, hrow, action] at step
      split at step <;> subst t
      all_goals
        constructor
        · unfold UnitInSquare
          dsimp
          omega
        · first
          | (left; constructor <;> simp [SquareAction.movement, UnitMovement.follows] <;> omega)
          | (right; constructor <;> simp [SquareAction.movement, UnitMovement.follows] <;> omega)

private abbrev RankOrder :=
  Prod.Lex (fun x y : ℕ => x < y)
    (Prod.Lex (fun x y : ℕ => x < y) (fun x y : ℕ => x < y))

private def unitRank (M : ℕ) (cert : ArithmeticRole → UnitCertificate) (s : ArithmeticState) :
    ℕ × ℕ × ℕ :=
  let c := cert s.role
  (c.phase, c.axis.value M s, c.tie)

private theorem value_delta (axis : AxisPotential) (move : UnitMovement) {M : ℕ}
    {s t : ArithmeticState} (hs : UnitInSquare M s) (ht : UnitInSquare M t)
    (follows : move.follows s t) :
    (axis.value M t : ℤ) = (axis.value M s : ℤ) + axis.delta move := by
  obtain ⟨ha, hb⟩ := hs
  obtain ⟨ha', hb'⟩ := ht
  cases axis <;> cases move <;>
    simp only [AxisPotential.value, AxisPotential.delta, UnitMovement.follows] at follows ⊢ <;> omega

private theorem certified_step {rows : ArithmeticRole → Option ArithmeticRow} {M : ℕ}
    {legal : ArithmeticRole → Prop} {cert : ArithmeticRole → UnitCertificate}
    (checked : UnitRowsCertified rows legal cert) {s t : ArithmeticState}
    (hs : UnitInSquare M s) (hl : legal s.role) (h : arithmeticStep rows M s = some t) :
    legal t.role ∧ UnitInSquare M t ∧ RankOrder (unitRank M cert t) (unitRank M cert s) := by
  obtain ⟨row, hrow, ht, hbranch⟩ := arithmeticStep_branch hs h
  obtain ⟨hp, hq, hyes, hno⟩ := checked _ _ hl hrow
  have decrease (move : UnitMovement) (hstep : move.follows s t)
      (edge : (cert s.role).edge (cert t.role) move) :
      RankOrder (unitRank M cert t) (unitRank M cert s) := by
    dsimp [unitRank]
    rcases edge with phase | ⟨phase, axis, reduced | ⟨flat, tie⟩⟩
    · exact Prod.Lex.left _ _ phase
    · rw [phase, axis]
      apply Prod.Lex.right
      apply Prod.Lex.left
      have hv := value_delta (cert s.role).axis move hs ht hstep
      omega
    · rw [phase, axis]
      apply Prod.Lex.right
      have hv := value_delta (cert s.role).axis move hs ht hstep
      have heq : (cert s.role).axis.value M t = (cert s.role).axis.value M s := by omega
      rw [heq]
      exact Prod.Lex.right _ tie
  rcases hbranch with ⟨he, hd⟩ | ⟨he, hd⟩
  · exact ⟨he ▸ hp, ht, decrease _ hd (he ▸ hyes)⟩
  · exact ⟨he ▸ hq, ht, decrease _ hd (he ▸ hno)⟩

/-- Soundness of the unit-row termination checker, with no restriction on entry role or
scratch contents beyond the finite square and the legal role list. -/
theorem unitCertificate_terminates (rows : ArithmeticRole → Option ArithmeticRow)
    (legal : ArithmeticRole → Prop) (cert : ArithmeticRole → UnitCertificate)
    (check : UnitRowsCertified rows legal cert) (M : ℕ) (s : ArithmeticState)
    (inside : UnitInSquare M s) (valid : legal s.role) :
    ∃ t, UnitReaches (arithmeticStep rows M) s t ∧ arithmeticStep rows M t = none := by
  have hw : WellFounded RankOrder :=
    (Prod.lex Nat.lt_wfRel (Prod.lex Nat.lt_wfRel Nat.lt_wfRel)).wf
  refine (InvImage.wf (unitRank M cert) hw).induction
    (C := fun p => UnitInSquare M p → legal p.role →
      ∃ t, UnitReaches (arithmeticStep rows M) p t ∧ arithmeticStep rows M t = none)
    s ?_ inside valid
  intro p ih hp hr
  cases h : arithmeticStep rows M p with
  | none => exact ⟨p, .refl, h⟩
  | some q =>
    obtain ⟨hq, hsq, rank⟩ := certified_step check hp hr h
    obtain ⟨t, hqt, ht⟩ := ih q rank hsq hq
    exact ⟨t, .head h hqt, ht⟩

/-- Evaluate the edge certificate on a finite list of roles. Both targets of every
listed row must remain in the list, including the terminal roles. -/
def checkUnitRows (roles : List ArithmeticRole) (rows : ArithmeticRole → Option ArithmeticRow)
    (cert : ArithmeticRole → UnitCertificate) : Bool :=
  roles.all fun r => (rows r).elim true fun row =>
    decide (row.success ∈ roles ∧ row.blocked ∈ roles ∧
      (cert r).edge (cert row.success) (row.action.movement true) ∧
      (cert r).edge (cert row.blocked) (row.action.movement false))

theorem checkUnitRows_terminates (roles : List ArithmeticRole)
    (rows : ArithmeticRole → Option ArithmeticRow) (cert : ArithmeticRole → UnitCertificate)
    (checked : checkUnitRows roles rows cert = true)
    (M : ℕ) (s : ArithmeticState) (inside : UnitInSquare M s) (valid : s.role ∈ roles) :
    ∃ t, UnitReaches (arithmeticStep rows M) s t ∧ arithmeticStep rows M t = none := by
  apply unitCertificate_terminates rows (· ∈ roles) cert _ M s inside valid
  intro r row hr hrow
  have h := List.all_eq_true.mp checked r hr
  rw [hrow] at h
  exact of_decide_eq_true h

def legalMulRole (d : ℕ) : ArithmeticRole → Prop
  | .scratch | .input | .returnA | .returnB | .undoA | .rollbackA | .yes | .no | .fault => True
  | .take i => i = 0
  | .add i | .rollback i => i < d
  | .undo i => 0 < i ∧ i < d
  | _ => False

private def mulCertificate (d : ℕ) : ArithmeticRole → UnitCertificate
  | .scratch => ⟨6, .flat, 0⟩
  | .input => ⟨5, .flat, 0⟩
  | .take _ => ⟨4, .a, 0⟩
  | .add i => ⟨4, .a, d - i⟩
  | .returnB => ⟨3, .b, 0⟩
  | .returnA => ⟨3, .b, 1⟩
  | .undo _ => ⟨2, .b, 1⟩
  | .undoA => ⟨2, .b, 0⟩
  | .rollback _ => ⟨1, .b, 0⟩
  | .rollbackA => ⟨1, .b, 1⟩
  | _ => ⟨0, .flat, 0⟩

private theorem mulCertificate_pass (d : ℕ) (hd : 0 < d) :
    UnitRowsCertified (mulRow d) (legalMulRole d) (mulCertificate d) := by
  intro r row h hr
  cases r with
  | add j =>
    cases j <;> simp [mulRow, undoRole] at hr <;> subst row
    all_goals
      split_ifs <;>
        simp_all [legalMulRole, mulCertificate, UnitCertificate.edge, SquareAction.movement,
          AxisPotential.delta] <;> omega
  | undo j =>
    cases j with
    | zero => simp [legalMulRole] at h
    | succ j =>
      simp [mulRow, undoRole] at hr
      subst row
      split_ifs <;> simp_all [legalMulRole, mulCertificate, UnitCertificate.edge, SquareAction.movement,
          AxisPotential.delta] <;> omega
  | rollback j =>
    simp [mulRow, undoRole] at hr
    subst row
    split_ifs <;>
      simp_all [legalMulRole, mulCertificate, UnitCertificate.edge, SquareAction.movement,
        AxisPotential.delta] <;> omega
  | _ =>
    simp [mulRow, undoRole] at hr <;> subst row <;>
      simp_all [legalMulRole, mulCertificate, UnitCertificate.edge, SquareAction.movement,
        AxisPotential.delta]

/-- Every MUL role terminates on every finite square, including dirty scratch and entries
inside a take batch or rollback. -/
theorem unitMul_terminates (M d : ℕ) (s : ArithmeticState) (hd : 0 < d)
    (inside : UnitInSquare M s) (legal : legalMulRole d s.role) :
    ∃ t, UnitReaches (arithmeticStep (mulRow d) M) s t ∧
      arithmeticStep (mulRow d) M t = none :=
  unitCertificate_terminates _ _ _ (mulCertificate_pass d hd) M s inside legal

def legalDivRole (d : ℕ) (floor : Bool) : ArithmeticRole → Prop
  | .scratch | .input | .returnA | .returnB | .yes | .no | .fault => True
  | .take i => i < d
  | .add i => i = 0
  | .restore i => floor = false ∧ 0 < i ∧ i < d
  | .restoreB => floor = false
  | .restoreA i => floor = false ∧ i < d
  | _ => False

private def divCertificate (d : ℕ) : ArithmeticRole → UnitCertificate
  | .scratch => ⟨6, .flat, 0⟩
  | .input => ⟨5, .flat, 0⟩
  | .take _ => ⟨4, .a, 0⟩
  | .add _ => ⟨4, .a, 1⟩
  | .returnB => ⟨3, .b, 0⟩
  | .returnA => ⟨3, .b, 1⟩
  | .restore j => ⟨2, .flat, j⟩
  | .restoreB => ⟨1, .b, 0⟩
  | .restoreA j => ⟨1, .b, d - j⟩
  | _ => ⟨0, .flat, 0⟩

private theorem divCertificate_pass (floor : Bool) (d : ℕ) (hd : 0 < d) :
    UnitRowsCertified (divisionRows floor d) (legalDivRole d floor) (divCertificate d) := by
  intro r row h hr
  cases floor <;> cases r <;> simp [divisionRows, floorRow, divRow, restoreRole] at hr <;> subst row
  all_goals try split_ifs
  all_goals simp_all [legalDivRole, divCertificate, UnitCertificate.edge, SquareAction.movement,
    AxisPotential.delta] <;> omega

/-- Every DIV or FLOOR role terminates from arbitrary coordinates on every finite square. -/
theorem unitDivision_terminates (floor : Bool) (M d : ℕ) (s : ArithmeticState) (hd : 0 < d)
    (inside : UnitInSquare M s) (legal : legalDivRole d floor s.role) :
    ∃ t, UnitReaches (arithmeticStep (divisionRows floor d) M) s t ∧
      arithmeticStep (divisionRows floor d) M t = none :=
  unitCertificate_terminates _ _ _ (divCertificate_pass floor d hd) M s inside legal

end LocalField
