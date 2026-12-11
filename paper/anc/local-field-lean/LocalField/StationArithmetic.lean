import LocalField.StationMachine

namespace LocalField

/-- Local rows of the MUL and DIV templates, with the batch position made explicit.
The role order is the order of the corresponding rows in the printer table. -/
inductive ArithmeticRole where
  | scratch | input | take (done : ℕ) | add (done : ℕ)
  | returnB | returnA | undo (left : ℕ) | undoA
  | rollback (done : ℕ) | rollbackA | restore (left : ℕ)
  | restoreB | restoreA (done : ℕ)
  | yes | no | fault
  deriving DecidableEq, Repr

inductive SquareAction where
  | incA | decA | incB | decB | zeroA | zeroB
  deriving DecidableEq, Repr

structure ArithmeticRow where
  action : SquareAction
  success : ArithmeticRole
  blocked : ArithmeticRole
  deriving DecidableEq, Repr

structure ArithmeticState where
  role : ArithmeticRole
  a : ℕ
  b : ℕ
  deriving DecidableEq, Repr

def undoRole (n : ℕ) : ArithmeticRole := if n = 0 then .undoA else .undo n

def restoreRole (n : ℕ) : ArithmeticRole := if n = 0 then .restoreB else .restore n

def mulRow (d : ℕ) : ArithmeticRole → Option ArithmeticRow
  | .scratch => some ⟨.zeroB, .input, .fault⟩
  | .input => some ⟨.zeroA, .fault, .take 0⟩
  | .take _ => some ⟨.decA, .add 0, .returnB⟩
  | .add j => some ⟨.incB, if j + 1 = d then .take 0 else .add (j + 1), undoRole j⟩
  | .returnB => some ⟨.decB, .returnA, .yes⟩
  | .returnA => some ⟨.incA, .returnB, .fault⟩
  | .undo j => some ⟨.decB, undoRole (j - 1), .fault⟩
  | .undoA => some ⟨.incA, .rollback 0, .fault⟩
  | .rollback j => some ⟨.decB, if j + 1 = d then .rollbackA else .rollback (j + 1),
      if j = 0 then .no else .fault⟩
  | .rollbackA => some ⟨.incA, .rollback 0, .fault⟩
  | _ => none

def divRow (d : ℕ) : ArithmeticRole → Option ArithmeticRow
  | .scratch => some ⟨.zeroB, .input, .fault⟩
  | .input => some ⟨.zeroA, .fault, .take 0⟩
  | .take j => some ⟨.decA, if j + 1 = d then .add 0 else .take (j + 1),
      if j = 0 then .returnB else restoreRole j⟩
  | .add _ => some ⟨.incB, .take 0, .fault⟩
  | .returnB => some ⟨.decB, .returnA, .yes⟩
  | .returnA => some ⟨.incA, .returnB, .fault⟩
  | .restore j => some ⟨.incA, restoreRole (j - 1), .fault⟩
  | .restoreB => some ⟨.decB, .restoreA 0, .no⟩
  | .restoreA j => some ⟨.incA, if j + 1 = d then .restoreB else .restoreA (j + 1), .fault⟩
  | _ => none

def floorRow (d : ℕ) : ArithmeticRole → Option ArithmeticRow
  | .take j => some ⟨.decA, if j + 1 = d then .add 0 else .take (j + 1), .returnB⟩
  | .restore _ | .restoreB | .restoreA _ => none
  | r => divRow d r

def divisionRows (floor : Bool) (d : ℕ) : ArithmeticRole → Option ArithmeticRow :=
  if floor then floorRow d else divRow d

def arithmeticStep (rows : ArithmeticRole → Option ArithmeticRow) (M : ℕ)
    (s : ArithmeticState) : Option ArithmeticState :=
  (rows s.role).map fun r => match r.action with
    | .incA => if s.a < M then ⟨r.success, s.a + 1, s.b⟩ else ⟨r.blocked, s.a, s.b⟩
    | .decA => if s.a = 0 then ⟨r.blocked, s.a, s.b⟩ else ⟨r.success, s.a - 1, s.b⟩
    | .incB => if s.b < M then ⟨r.success, s.a, s.b + 1⟩ else ⟨r.blocked, s.a, s.b⟩
    | .decB => if s.b = 0 then ⟨r.blocked, s.a, s.b⟩ else ⟨r.success, s.a, s.b - 1⟩
    | .zeroA => ⟨if s.a = 0 then r.success else r.blocked, s.a, s.b⟩
    | .zeroB => ⟨if s.b = 0 then r.success else r.blocked, s.a, s.b⟩

abbrev UnitReaches {σ : Type} (step : σ → Option σ) :=
  Relation.ReflTransGen (fun a b => step a = some b)

private theorem walkRange {σ : Type} {step : σ → Option σ} (state : ℕ → σ) (n : ℕ)
    (link : ∀ j < n, step (state j) = some (state (j + 1))) :
    UnitReaches step (state 0) (state n) := by
  induction n with
  | zero => exact .refl
  | succ n ih => exact .tail (ih fun j hj => link j (by omega)) (link n (by omega))

private theorem arithmeticEntry (rows : ArithmeticRole → Option ArithmeticRow)
    (hs : rows .scratch = some ⟨.zeroB, .input, .fault⟩)
    (hi : rows .input = some ⟨.zeroA, .fault, .take 0⟩)
    (M a : ℕ) (ha : 0 < a) :
    UnitReaches (arithmeticStep rows M) ⟨.scratch, a, 0⟩ ⟨.take 0, a, 0⟩ :=
  .head (show arithmeticStep rows M ⟨.scratch, a, 0⟩ = some ⟨.input, a, 0⟩ by
    simp [arithmeticStep, hs]) (.single (by simp [arithmeticStep, hi, Nat.ne_of_gt ha]))

private theorem arithmeticReturn (rows : ArithmeticRole → Option ArithmeticRow)
    (hb : rows .returnB = some ⟨.decB, .returnA, .yes⟩)
    (ha : rows .returnA = some ⟨.incA, .returnB, .fault⟩)
    (M a b : ℕ) (hM : a + b ≤ M) :
    UnitReaches (arithmeticStep rows M) ⟨.returnB, a, b⟩ ⟨.yes, a + b, 0⟩ := by
  induction b generalizing a with
  | zero =>
    exact .single (by simp [arithmeticStep, hb])
  | succ b ih =>
    refine .head (show arithmeticStep rows M ⟨.returnB, a, b + 1⟩ =
      some ⟨.returnA, a, b⟩ by simp [arithmeticStep, hb]) ?_
    have hlt : a < M := by omega
    refine .head (show arithmeticStep rows M ⟨.returnA, a, b⟩ =
      some ⟨.returnB, a + 1, b⟩ by simp [arithmeticStep, ha, hlt]) ?_
    rw [show a + (b + 1) = a + 1 + b by omega]
    exact ih (a + 1) (by omega)

private theorem mulAdd_path (M d a b n : ℕ) (hd : 0 < d)
    (hn : n ≤ d) (hM : b + n ≤ M) :
    UnitReaches (arithmeticStep (mulRow d) M) ⟨.add 0, a, b⟩
      ⟨if n = d then .take 0 else .add n, a, b + n⟩ := by
  let s (i : ℕ) : ArithmeticState := ⟨if i = d then .take 0 else .add i, a, b + i⟩
  have h := walkRange (step := arithmeticStep (mulRow d) M) s n (fun j hj => by
    have hne : j ≠ d := by omega
    have hlt : b + j < M := by omega
    simp [s, hne, arithmeticStep, mulRow, hlt, Nat.add_assoc])
  simpa [s, Nat.ne_of_lt hd] using h

private theorem mulTake_path (M d a b n : ℕ) (hd : 0 < d) (hn : n ≤ a)
    (hM : b + n * d ≤ M) :
    UnitReaches (arithmeticStep (mulRow d) M) ⟨.take 0, a, b⟩
      ⟨.take 0, a - n, b + n * d⟩ := by
  induction n with
  | zero => simpa using (Relation.ReflTransGen.refl (a := (⟨.take 0, a, b⟩ : ArithmeticState)))
  | succ n ih =>
    have hmul : n * d ≤ (n + 1) * d := Nat.mul_le_mul_right d (by omega)
    have hpos : a - n ≠ 0 := by omega
    refine (ih (by omega) (by omega)).trans ?_
    refine .head (show arithmeticStep (mulRow d) M ⟨.take 0, a - n, b + n * d⟩ =
      some ⟨.add 0, a - (n + 1), b + n * d⟩ by
        simp [arithmeticStep, mulRow, hpos]; omega) ?_
    simpa [Nat.add_mul, Nat.add_assoc] using
      mulAdd_path M d (a - (n + 1)) (b + n * d) d hd le_rfl (by
        rw [Nat.add_mul, Nat.one_mul] at hM
        omega)

private theorem mulUndo_path (M d a b n : ℕ) (hn : n ≤ b) :
    UnitReaches (arithmeticStep (mulRow d) M) ⟨undoRole n, a, b⟩
      ⟨.undoA, a, b - n⟩ := by
  induction n generalizing b with
  | zero => exact .refl
  | succ n ih =>
    have hpos : b ≠ 0 := by omega
    refine .head (show arithmeticStep (mulRow d) M ⟨undoRole (n + 1), a, b⟩ =
      some ⟨undoRole n, a, b - 1⟩ by simp [undoRole, arithmeticStep, mulRow, hpos]) ?_
    simpa only [Nat.sub_sub, Nat.add_comm 1 n] using ih (b - 1) (by omega)

private theorem mulRollback_batch (M d a b : ℕ) (hd : 0 < d) :
    UnitReaches (arithmeticStep (mulRow d) M) ⟨.rollback 0, a, b + d⟩
      ⟨.rollbackA, a, b⟩ := by
  let s (i : ℕ) : ArithmeticState :=
    ⟨if i = d then .rollbackA else .rollback i, a, b + d - i⟩
  have h := walkRange (step := arithmeticStep (mulRow d) M) s d (fun j hj => by
    have hne : j ≠ d := by omega
    have hp : b + d - j ≠ 0 := by omega
    simp only [s, ite_eq_right hne, arithmeticStep, mulRow, Option.map_some, ite_eq_right hp]
    rw [Nat.sub_sub]
  )
  simpa [s, Nat.ne_of_lt hd] using h

private theorem mulRollback_path (M d a n : ℕ) (hd : 0 < d) (hM : a + n ≤ M) :
    UnitReaches (arithmeticStep (mulRow d) M) ⟨.rollback 0, a, n * d⟩
      ⟨.no, a + n, 0⟩ := by
  induction n generalizing a with
  | zero => exact .single (by simp [arithmeticStep, mulRow])
  | succ n ih =>
    rw [Nat.succ_mul]
    refine (mulRollback_batch M d a (n * d) hd).trans ?_
    have ha : a < M := by omega
    refine .head (show arithmeticStep (mulRow d) M ⟨.rollbackA, a, n * d⟩ =
      some ⟨.rollback 0, a + 1, n * d⟩ by simp [arithmeticStep, mulRow, ha]) ?_
    rw [show a + (n + 1) = a + 1 + n by omega]
    exact ih (a + 1) (by omega)

/-- The actual MUL unit moves reach the success exit at the product if it fits. If a move is
blocked, they restore the input and exit on the failure edge, with zero scratch in either case. -/
theorem unitMul_realizes (M d a : ℕ) (hd : 0 < d) (ha : 0 < a) (hM : a ≤ M) :
    UnitReaches (arithmeticStep (mulRow d) M) ⟨.scratch, a, 0⟩
      (if a * d ≤ M then ⟨.yes, a * d, 0⟩ else ⟨.no, a, 0⟩) := by
  refine (arithmeticEntry (mulRow d) rfl rfl M a ha).trans ?_
  by_cases hm : a * d ≤ M
  · rw [ite_eq_left hm]
    have h := mulTake_path M d a 0 a hd le_rfl (by simpa)
    simp only [Nat.sub_self, Nat.zero_add] at h
    refine h.trans (.head (show arithmeticStep (mulRow d) M ⟨.take 0, 0, a * d⟩ =
      some ⟨.returnB, 0, a * d⟩ by rfl) ?_)
    simpa using arithmeticReturn (mulRow d) rfl rfl M 0 (a * d) (by simpa)
  · rw [ite_eq_right hm]
    let q := M / d
    let r := M % d
    have hq : q < a := (Nat.div_lt_iff_lt_mul hd).mpr (Nat.lt_of_not_ge hm)
    have hr : r < d := Nat.mod_lt _ hd
    have hqr : q * d + r = M := by
      simpa [q, r, Nat.mul_comm, Nat.add_comm] using Nat.mod_add_div M d
    have hfit : q * d ≤ M := by omega
    have h := mulTake_path M d a 0 q hd (Nat.le_of_lt hq) (by simpa)
    simp only [Nat.zero_add] at h
    refine h.trans (.head (show arithmeticStep (mulRow d) M ⟨.take 0, a - q, q * d⟩ =
      some ⟨.add 0, a - q - 1, q * d⟩ by
        simp [arithmeticStep, mulRow, show a - q ≠ 0 by omega]) ?_)
    have hadd := mulAdd_path M d (a - q - 1) (q * d) r hd (Nat.le_of_lt hr) (by omega)
    rw [ite_eq_right (Nat.ne_of_lt hr), hqr] at hadd
    refine hadd.trans (.head (show arithmeticStep (mulRow d) M ⟨.add r, a - q - 1, M⟩ =
      some ⟨undoRole r, a - q - 1, M⟩ by simp [arithmeticStep, mulRow]) ?_)
    have hu := mulUndo_path M d (a - q - 1) M r (by omega)
    rw [show M - r = q * d by omega] at hu
    have hroom : a - q - 1 < M := by
      have hpos : 0 < a - q := Nat.sub_pos_of_lt hq
      exact (Nat.sub_lt hpos (by decide)).trans_le ((Nat.sub_le _ _).trans hM)
    have hrestore : a - q - 1 + 1 = a - q := by
      exact Nat.sub_add_cancel (Nat.sub_pos_of_lt hq)
    refine hu.trans (.head (show arithmeticStep (mulRow d) M ⟨.undoA, a - q - 1, q * d⟩ =
      some ⟨.rollback 0, a - q, q * d⟩ by
        simp [arithmeticStep, mulRow, hroom, hrestore]) ?_)
    rw [← Nat.sub_add_cancel (Nat.le_of_lt hq)] at hM
    have hw := mulRollback_path M d (a - q) q hd hM
    rwa [Nat.sub_add_cancel (Nat.le_of_lt hq)] at hw

private theorem divTake_part (floor : Bool) (M d a b n : ℕ) (hd : 0 < d) (hn : n ≤ d)
    (hna : n ≤ a) :
    UnitReaches (arithmeticStep (divisionRows floor d) M) ⟨.take 0, a, b⟩
      ⟨if n = d then .add 0 else .take n, a - n, b⟩ := by
  let s (i : ℕ) : ArithmeticState := ⟨if i = d then .add 0 else .take i, a - i, b⟩
  have h := walkRange (step := arithmeticStep (divisionRows floor d) M) s n (fun j hj => by
    have hne : j ≠ d := by omega
    have hp : a - j ≠ 0 := by omega
    cases floor <;> simp [s, hne, arithmeticStep, divisionRows, floorRow, divRow, hp, Nat.sub_sub])
  simpa [s, Nat.ne_of_lt hd] using h

private theorem divTake_path (floor : Bool) (M d a b n : ℕ) (hd : 0 < d) (hn : n * d ≤ a)
    (hM : b + n ≤ M) :
    UnitReaches (arithmeticStep (divisionRows floor d) M) ⟨.take 0, a, b⟩
      ⟨.take 0, a - n * d, b + n⟩ := by
  induction n with
  | zero => simp only [Nat.zero_mul, Nat.sub_zero, Nat.add_zero]; exact .refl
  | succ n ih =>
    rw [Nat.succ_mul] at hn ⊢
    refine (ih (by omega) (by omega)).trans ?_
    have hpart := divTake_part floor M d (a - n * d) (b + n) d hd le_rfl (by omega)
    simp only [ite_true, Nat.sub_sub] at hpart
    refine hpart.tail ?_
    cases floor <;> simp [arithmeticStep, divisionRows, floorRow, divRow, show b + n < M by omega, Nat.add_assoc]

private theorem divRestore_rem (M d a b n : ℕ) (hM : a + n ≤ M) :
    UnitReaches (arithmeticStep (divRow d) M) ⟨restoreRole n, a, b⟩
      ⟨.restoreB, a + n, b⟩ := by
  induction n generalizing a with
  | zero => exact .refl
  | succ n ih =>
    have ha : a < M := by omega
    refine .head (show arithmeticStep (divRow d) M ⟨restoreRole (n + 1), a, b⟩ =
      some ⟨restoreRole n, a + 1, b⟩ by simp [restoreRole, arithmeticStep, divRow, ha]) ?_
    rw [show a + (n + 1) = a + 1 + n by omega]
    exact ih (a + 1) (by omega)

private theorem divRestore_batch (M d a b : ℕ) (hd : 0 < d) (hM : a + d ≤ M) :
    UnitReaches (arithmeticStep (divRow d) M) ⟨.restoreA 0, a, b⟩
      ⟨.restoreB, a + d, b⟩ := by
  let s (i : ℕ) : ArithmeticState :=
    ⟨if i = d then .restoreB else .restoreA i, a + i, b⟩
  have h := walkRange (step := arithmeticStep (divRow d) M) s d (fun j hj => by
    have hne : j ≠ d := by omega
    have hp : a + j < M := by omega
    simp [s, hne, arithmeticStep, divRow, hp, Nat.add_assoc])
  simpa [s, Nat.ne_of_lt hd] using h

private theorem divRestore_path (M d a n : ℕ) (hd : 0 < d) (hM : a + n * d ≤ M) :
    UnitReaches (arithmeticStep (divRow d) M) ⟨.restoreB, a, n⟩
      ⟨.no, a + n * d, 0⟩ := by
  induction n generalizing a with
  | zero => exact .single (by simp [arithmeticStep, divRow])
  | succ n ih =>
    rw [Nat.succ_mul] at hM ⊢
    refine .head (show arithmeticStep (divRow d) M ⟨.restoreB, a, n + 1⟩ =
      some ⟨.restoreA 0, a, n⟩ by simp [arithmeticStep, divRow]) ?_
    refine (divRestore_batch M d a n hd (by omega)).trans ?_
    rw [show a + (n * d + d) = a + d + n * d by omega]
    exact ih (a + d) (by omega)

/-- DIV walks to the quotient on exact division and restores the input on the other edge. -/
theorem unitDiv_realizes (M d a : ℕ) (hd : 0 < d) (ha : 0 < a) (hM : a ≤ M) :
    UnitReaches (arithmeticStep (divRow d) M) ⟨.scratch, a, 0⟩
      (if d ∣ a then ⟨.yes, a / d, 0⟩ else ⟨.no, a, 0⟩) := by
  refine (arithmeticEntry (divRow d) rfl rfl M a ha).trans ?_
  let q := a / d
  let r := a % d
  have hr : r < d := Nat.mod_lt _ hd
  have hqr : r + q * d = a := by
    simpa [q, r, Nat.mul_comm] using Nat.mod_add_div a d
  have hq : q ≤ M := (Nat.div_le_self _ _).trans hM
  have h := divTake_path false M d a 0 q hd (by omega) (by simpa)
  rw [show a - q * d = r by omega, Nat.zero_add] at h
  refine h.trans ?_
  by_cases hz : r = 0
  · have he : d ∣ a := Nat.dvd_of_mod_eq_zero hz
    rw [ite_eq_left he, hz]
    refine .head (show arithmeticStep (divRow d) M ⟨.take 0, 0, q⟩ =
      some ⟨.returnB, 0, q⟩ by rfl) ?_
    simpa [divisionRows] using arithmeticReturn (divRow d) rfl rfl M 0 q (by simpa)
  · have he : ¬ d ∣ a := fun h => hz (Nat.mod_eq_zero_of_dvd h)
    rw [ite_eq_right he]
    have hpart := divTake_part false M d r q r hd (Nat.le_of_lt hr) le_rfl
    rw [ite_eq_right (Nat.ne_of_lt hr), Nat.sub_self] at hpart
    refine hpart.trans (.head (show arithmeticStep (divRow d) M ⟨.take r, 0, q⟩ =
      some ⟨restoreRole r, 0, q⟩ by simp [arithmeticStep, divRow, hz]) ?_)
    have hrM : r ≤ M := by omega
    have hrem := divRestore_rem M d 0 q r (by simpa)
    rw [Nat.zero_add] at hrem
    refine hrem.trans ?_
    have hback := divRestore_path M d r q hd (by omega)
    rwa [hqr] at hback

/-- FLOOR discards the incomplete batch and returns the floor quotient on Y,
with the scratch coordinate empty, including the case a < d. -/
theorem unitFloor_realizes (M d a : ℕ) (hd : 0 < d) (ha : 0 < a) (hM : a ≤ M) :
    UnitReaches (arithmeticStep (floorRow d) M) ⟨.scratch, a, 0⟩ ⟨.yes, a / d, 0⟩ := by
  refine (arithmeticEntry (floorRow d) rfl rfl M a ha).trans ?_
  let q := a / d
  let r := a % d
  have hr : r < d := Nat.mod_lt _ hd
  have hqr : r + q * d = a := by
    simpa [q, r, Nat.mul_comm] using Nat.mod_add_div a d
  have hq : q ≤ M := (Nat.div_le_self _ _).trans hM
  have h := divTake_path true M d a 0 q hd (by omega) (by simpa)
  rw [show a - q * d = r by omega, Nat.zero_add] at h
  have tailTake := divTake_part true M d r q r hd (Nat.le_of_lt hr) le_rfl
  rw [ite_eq_right (Nat.ne_of_lt hr), Nat.sub_self] at tailTake
  refine (h.trans tailTake).trans (.head (show arithmeticStep (floorRow d) M ⟨.take r, 0, q⟩ =
    some ⟨.returnB, 0, q⟩ by rfl) ?_)
  simpa [divisionRows] using arithmeticReturn (floorRow d) rfl rfl M 0 q (by simpa)


end LocalField
