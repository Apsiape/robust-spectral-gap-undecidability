import LocalField.BankWalks
import Mathlib.Data.Nat.Log

namespace LocalField
namespace Banks

def saturationExponent (base M input : ℕ) : ℕ := Nat.log base (M / input)

def Saturated (base M input n : ℕ) : Prop :=
  input * base ^ n ≤ M ∧ M < input * base ^ (n + 1)

theorem saturationExponent_spec (base M input : ℕ)
    (hbase : 1 < base) (hi : 0 < input) (fit : input ≤ M) :
    Saturated base M input (saturationExponent base M input) := by
  have qpos : M / input ≠ 0 := (Nat.div_pos fit hi).ne'
  have lo := (Nat.le_div_iff_mul_le hi).mp (Nat.pow_log_le_self base qpos)
  have hi' := Nat.lt_pow_succ_log_self hbase (M / input)
  have notFits : ¬ base ^ (saturationExponent base M input + 1) * input ≤ M := by
    exact fun h => (not_le_of_gt hi') ((Nat.le_div_iff_mul_le hi).mpr h)
  exact ⟨by simpa [saturationExponent, Nat.mul_comm] using lo,
    by simpa [Nat.mul_comm] using Nat.lt_of_not_ge notFits⟩

theorem saturation_unique {base M input n m : ℕ} (hbase : 0 < base)
    (hn : Saturated base M input n) (hm : Saturated base M input m) : n = m := by
  apply le_antisymm
  · by_contra! gt
    have hpow := Nat.pow_le_pow_right hbase (Nat.succ_le_of_lt gt)
    exact (not_le_of_gt hm.2) ((Nat.mul_le_mul_left _ hpow).trans hn.1)
  · by_contra! gt
    have hpow := Nat.pow_le_pow_right hbase (Nat.succ_le_of_lt gt)
    exact (not_le_of_gt hn.2) ((Nat.mul_le_mul_left _ hpow).trans hm.1)

private theorem pow_value_mono {q a i j : ℕ} (hq : 0 < q) (le : i ≤ j) :
    a * q ^ i ≤ a * q ^ j := Nat.mul_le_mul_left a (Nat.pow_le_pow_right hq le)

theorem walk_saturate_from {program : List MacroRow} {M q period start input n phase : ℕ}
    {blocked : ℕ → Target}
    (rows : ∀ r < period, program[start + r]? =
      some ⟨.mul q, .row (start + (r + 1) % period), blocked r⟩)
    (hq : 0 < q) (hphase : phase < period) (ha : 0 < input) (spec : Saturated q M input n) :
    Walk program M (entry (.row (start + phase)) input 0)
      (entry (blocked ((phase + n) % period)) (input * q ^ n) 0) := by
  have hp : 0 < period := (Nat.zero_le phase).trans_lt hphase
  have progress (k : ℕ) (hk : k ≤ n) :
      Walk program M (entry (.row (start + phase)) input 0)
        (entry (.row (start + (phase + k) % period)) (input * q ^ k) 0) := by
    induction k with
    | zero => simp [Nat.mod_eq_of_lt hphase]; exact .refl
    | succ k ih =>
      have next := walk_mul (M := M) (a := input * q ^ k)
        (rows _ (Nat.mod_lt (phase + k) hp)) hq (by positivity)
        ((pow_value_mono hq (by omega : k ≤ n)).trans spec.1)
      have hfit : input * q ^ k * q ≤ M := by
        rw [Nat.mul_assoc, ← pow_succ]
        exact (pow_value_mono hq hk).trans spec.1
      rw [ite_eq_left hfit, Nat.mul_assoc, ← pow_succ,
        Nat.mod_add_mod, Nat.add_assoc] at next
      exact (ih (by omega)).trans next
  have stop := walk_mul (M := M) (a := input * q ^ n)
    (rows _ (Nat.mod_lt (phase + n) hp)) hq (by positivity) spec.1
  have fail : ¬ input * q ^ n * q ≤ M := by
    rw [Nat.mul_assoc, ← pow_succ]
    exact not_le_of_gt spec.2
  rw [ite_eq_right fail] at stop
  exact (progress n le_rfl).trans stop

/-- A cyclic string of multiplication rows stops at the phase corresponding to
its exact number of successful multiplications, with restoration at overflow. -/
theorem walk_saturate {program : List MacroRow} {M q period start input n : ℕ}
    {blocked : ℕ → Target}
    (rows : ∀ r < period, program[start + r]? =
      some ⟨.mul q, .row (start + (r + 1) % period), blocked r⟩)
    (hq : 0 < q) (hp : 0 < period) (ha : 0 < input) (spec : Saturated q M input n) :
    Walk program M (entry (.row start) input 0)
      (entry (blocked (n % period)) (input * q ^ n) 0) :=
  by simpa only [Nat.add_zero, Nat.zero_add] using
    walk_saturate_from (phase := 0) rows hq (by simpa using hp) ha spec

/-- Exact stripping of the saturation prime. The residual input is coprime
to that prime, so the first failed division has the specified value. -/
theorem walk_strip {program : List MacroRow} {M pc q input n : ℕ} {out : Target}
    (row : program[pc]? = some ⟨.div q, .row pc, out⟩)
    (hq : 0 < q) (ha : 0 < input) (notDvd : ¬ q ∣ input) (cap : input * q ^ n ≤ M) :
    Walk program M (entry (.row pc) (input * q ^ n) 0) (entry out input 0) := by
  induction n with
  | zero =>
    simp only [pow_zero, Nat.mul_one] at cap ⊢
    simpa only [ite_eq_right notDvd] using walk_div row hq ha cap
  | succ n ih =>
    have hval : input * q ^ (n + 1) = (input * q ^ n) * q := by rw [pow_succ, Nat.mul_assoc]
    have divides : q ∣ input * q ^ (n + 1) := by rw [hval]; exact dvd_mul_left _ _
    have path := walk_div (a := input * q ^ (n + 1)) row hq (by positivity) cap
    rw [ite_eq_left divides, hval, Nat.mul_div_cancel _ hq] at path
    rw [hval]
    exact path.trans (ih ((pow_value_mono hq (Nat.le_succ n)).trans cap))

def affine (u : ℕ) : ℕ := 1 + 22 * u

theorem affine_prime_to_11 (u : ℕ) : ¬ 11 ∣ affine u := by
  unfold affine
  omega

theorem walk_affine {program : List MacroRow} {M pc u : ℕ} {out : Target}
    (mul : program[pc]? = some ⟨.mul 22, .row (pc + 1), .fault⟩)
    (inc : program[pc + 1]? = some ⟨.up, out, .fault⟩)
    (hu : 0 < u) (fit : affine u ≤ M) :
    Walk program M (entry (.row pc) u 0) (entry out (affine u) 0) := by
  have cap : u ≤ M := by unfold affine at fit; omega
  have room : u * 22 < M := by unfold affine at fit; omega
  have mulPath := walk_mul mul (by decide) hu cap
  have incPath := walk_up (M := M) (a := u * 22) (b := 0) inc
  rw [ite_eq_left (Nat.le_of_lt room)] at mulPath
  rw [ite_eq_left room, show u * 22 + 1 = affine u by unfold affine; omega] at incPath
  exact mulPath.trans incPath

structure CountLayout (program : List MacroRow) (pc stride : ℕ) (even odd : Target) : Prop where
  mul : program[pc]? = some ⟨.mul 22, .row (pc + 1), .fault⟩
  inc : program[pc + 1]? = some ⟨.up, .row (pc + 2), .fault⟩
  sat : ∀ r : Fin (2 * stride), program[pc + 2 + r.val]? =
    some ⟨.mul 11, .row (pc + 2 + (r.val + 1) % (2 * stride)),
      .row (pc + 2 + 2 * stride + 3 * (r.val / stride))⟩
  strip : ∀ bit : Fin 2, program[pc + 2 + 2 * stride + 3 * bit.val]? =
    some ⟨.div 11, .row (pc + 2 + 2 * stride + 3 * bit.val),
      .row (pc + 2 + 2 * stride + 3 * bit.val + 1)⟩
  down : ∀ bit : Fin 2, program[pc + 2 + 2 * stride + 3 * bit.val + 1]? =
    some ⟨.down, .row (pc + 2 + 2 * stride + 3 * bit.val + 2), .fault⟩
  inverse : ∀ bit : Fin 2, program[pc + 2 + 2 * stride + 3 * bit.val + 2]? =
    some ⟨.div 22, if bit.val = 0 then even else odd, .fault⟩

/-- The count test computes the parity at the selected stride and restores its
input column. This covers both the count bank and the three bin-scan calls. -/
theorem countTest_realizes {program : List MacroRow} {pc stride M u : ℕ} {even odd : Target}
    (layout : CountLayout program pc stride even odd)
    (hs : 0 < stride) (hu : 0 < u) (cap : affine u ≤ M) :
    Walk program M (entry (.row pc) u 0)
      (entry (if saturationExponent 11 M (affine u) / stride % 2 = 0 then even else odd) u 0) := by
  let a := affine u
  let n := saturationExponent 11 M a
  have positive : 0 < a := by unfold a affine; omega
  have phase : n % (2 * stride) / stride = n / stride % 2 := Nat.mod_mul_left_div_self n stride 2
  let bit : Fin 2 := ⟨n / stride % 2, Nat.mod_lt _ (by decide)⟩
  have saturates := saturationExponent_spec 11 M a (by decide) positive cap
  have walks := walk_saturate (program := program) (M := M) (q := 11) (period := 2 * stride)
    (start := pc + 2) (input := a) (n := n)
    (blocked := fun r => .row (pc + 2 + 2 * stride + 3 * (r / stride)))
    (fun r hr => layout.sat ⟨r, hr⟩) (by decide) (by omega) positive saturates
  rw [phase] at walks
  have forward := (walk_affine layout.mul layout.inc hu cap).trans walks
  have undo := walk_strip (layout.strip bit) (by decide) positive (affine_prime_to_11 u) saturates.1
  have sub := walk_down (M := M) (a := a) (b := 0) (layout.down bit)
  rw [ite_eq_right positive.ne', show a - 1 = u * 22 by unfold a affine; omega] at sub
  have out := walk_div (M := M) (a := u * 22) (layout.inverse bit) (by decide)
    (by positivity) (by unfold affine at cap; omega)
  rw [ite_eq_left (dvd_mul_left 22 u), Nat.mul_div_cancel _ (by decide : 0 < 22)] at out
  exact (forward.trans undo).trans (sub.trans out)

set_option maxRecDepth 6000 in
theorem countLayout : CountLayout (emittedRouting .count) 0 16 .fault .yes := by
  refine ⟨rfl, rfl, ?_, ?_, ?_, ?_⟩ <;> intro r <;> fin_cases r <;> rfl

set_option maxRecDepth 6000 in
theorem binFirstCountLayout : CountLayout (emittedRouting .bin) 68 1 (.row 78) (.row 89) := by
  refine ⟨rfl, rfl, ?_, ?_, ?_, ?_⟩ <;> intro r <;> fin_cases r <;> rfl

set_option maxRecDepth 6000 in
theorem binEvenCountLayout : CountLayout (emittedRouting .bin) 79 1 (.row 68) (.row 100) := by
  refine ⟨rfl, rfl, ?_, ?_, ?_, ?_⟩ <;> intro r <;> fin_cases r <;> rfl

set_option maxRecDepth 6000 in
theorem binOddCountLayout : CountLayout (emittedRouting .bin) 90 1 (.row 100) (.row 68) := by
  refine ⟨rfl, rfl, ?_, ?_, ?_, ?_⟩ <;> intro r <;> fin_cases r <;> rfl

theorem count_report (M u : ℕ) (hu : 0 < u) (cap : affine u ≤ M) :
    Walk (emittedRouting .count) M (entry (.row 0) u 0)
      (entry (if saturationExponent 11 M (affine u) / 16 % 2 = 0 then .fault else .yes) u 0) :=
  countTest_realizes countLayout (by decide) hu cap

/-- Each move graph forms its affine starting column and saturates with 7,
returning the last successful value. -/
theorem move_report (M u : ℕ) (j : Fin 3) (hu : 0 < u) (cap : affine u + j.val ≤ M) :
    Walk (emittedRouting (.move j)) M (entry (.row 0) u 0)
      (entry .yes ((affine u + j.val) * 7 ^ saturationExponent 7 M (affine u + j.val)) 0) := by
  let code := emittedRouting (.move j)
  have mul : code[0]? = some ⟨.mul 22, .row 1, .fault⟩ := by fin_cases j <;> rfl
  have inc : code[1]? = some ⟨.up, .row 2, .fault⟩ := by fin_cases j <;> rfl
  have start := walk_affine (M := M) mul inc hu (by omega : affine u ≤ M)
  have bumps : Walk code M (entry (.row 2) (affine u) 0)
      (entry (.row (2 + j.val)) (affine u + j.val) 0) := by
    fin_cases j
    · exact .refl
    · have row : code[2]? = some ⟨.up, .row 3, .fault⟩ := rfl
      have step := walk_up (M := M) (a := affine u) (b := 0) row
      change affine u + 1 ≤ M at cap
      simpa only [ite_eq_left (show affine u < M by omega)] using step
    · have row1 : code[2]? = some ⟨.up, .row 3, .fault⟩ := rfl
      have row2 : code[3]? = some ⟨.up, .row 4, .fault⟩ := rfl
      have first := walk_up (M := M) (a := affine u) (b := 0) row1
      have second := walk_up (M := M) (a := affine u + 1) (b := 0) row2
      change affine u + 2 ≤ M at cap
      rw [ite_eq_left (show affine u < M by omega)] at first
      rw [ite_eq_left (show affine u + 1 < M by omega)] at second
      exact first.trans second
  have satRow : code[2 + j.val]? = some ⟨.mul 7, .row (2 + j.val), .yes⟩ := by fin_cases j <;> rfl
  have positive : 0 < affine u + j.val := by unfold affine; omega
  have sat := saturationExponent_spec 7 M (affine u + j.val) (by decide) positive cap
  have walk := walk_saturate (program := code) (q := 7) (period := 1) (start := 2 + j.val)
    (blocked := fun _ => .yes) (fun r hr => by
      have e : r = 0 := by omega
      simpa [e] using satRow) (by decide) (by decide) positive sat
  exact (start.trans bumps).trans walk


private theorem move_last_row (j : Fin 3) :
    (emittedRouting (.move j))[j.val + 2]? = some ⟨.mul 7, .row (j.val + 2), .yes⟩ := by
  fin_cases j <;> rfl

private theorem move_up_row (j : Fin 3) (pc : ℕ) (low : 0 < pc) (high : pc < j.val + 2) :
    (emittedRouting (.move j))[pc]? = some ⟨.up, .row (pc + 1), .fault⟩ := by
  fin_cases j
  · change pc < 2 at high
    interval_cases pc <;> rfl
  · change pc < 3 at high
    interval_cases pc <;> rfl
  · change pc < 4 at high
    interval_cases pc <;> rfl

private theorem move_suffix_terminates (M : ℕ) (j : Fin 3) (pc a b : ℕ)
    (low : 0 < pc) (high : pc ≤ j.val + 2) (inside : a ≤ M) :
    Terminates (emittedRouting (.move j)) M (entry (.row pc) a b) := by
  by_cases last : pc = j.val + 2
  · subst pc
    by_cases legal : b = 0 ∧ 0 < a
    · obtain ⟨rfl, hp⟩ := legal
      have sat := saturationExponent_spec 7 M a (by decide) hp inside
      have run := walk_saturate (program := emittedRouting (.move j)) (q := 7)
        (period := 1) (start := j.val + 2) (blocked := fun _ => .yes) (fun r hr => by
          have e : r = 0 := by omega
          simpa [e] using move_last_row j)
        (by decide) (by decide) hp sat
      exact ⟨_, run, stop_yes ..⟩
    · exact mul_bad_entry (move_last_row j) (by omega)
  · have row := move_up_row j pc low (by omega)
    have run := walk_up (M := M) (a := a) (b := b) row
    by_cases room : a < M
    · rw [ite_eq_left room] at run
      exact Terminates.prepend run (move_suffix_terminates M j (pc + 1) (a + 1) b (by omega)
        (by omega) (by omega))
    · rw [ite_eq_right room] at run
      exact Terminates.prepend run (drain_terminates _ _ _ _ .fault (Or.inr rfl))
termination_by j.val + 2 - pc
decreasing_by omega

/-- The move programs terminate from any emitted role and any coordinates in
the square, including mid-multiplication injections. -/
theorem move_walks_terminate (M : ℕ) (j : Fin 3) (s : UnitState)
    (ha : s.a ≤ M) (hb : s.b ≤ M) (valid : EmittedRole (emittedRouting (.move j)) s) :
    Terminates (emittedRouting (.move j)) M s := by
  obtain ⟨role, a, b⟩ := s
  cases role with
  | drainY => exact drain_terminates _ _ _ _ .yes (Or.inl rfl)
  | drainN => exact drain_terminates _ _ _ _ .fault (Or.inr rfl)
  | row pc r =>
    by_cases start : pc = 0
    · subst pc
      have first : (emittedRouting (.move j))[0]? = some ⟨.mul 22, .row 1, .fault⟩ := by
        fin_cases j <;> rfl
      exact mul_slot_terminates first (by decide) ha hb (valid_mul first valid)
        (fun a b h _ => move_suffix_terminates M j 1 a b (by decide) (by omega) h)
        (fun a b _ _ => drain_terminates _ _ a b .fault (Or.inr rfl))
    · by_cases last : pc = j.val + 2
      · subst pc
        exact mul_slot_terminates (move_last_row j) (by decide) ha hb (valid_mul (move_last_row j) valid)
          (fun a b h _ => move_suffix_terminates M j (j.val + 2) a b (by omega) le_rfl h)
          (fun a b _ _ => drain_terminates _ _ a b .yes (Or.inl rfl))
      · by_cases inside : pc < j.val + 2
        · by_cases entryRole : r = .scratch
          · subst r
            exact move_suffix_terminates M j pc a b (Nat.pos_of_ne_zero start) (Nat.le_of_lt inside) ha
          · have row := move_up_row j pc (Nat.pos_of_ne_zero start) inside
            exact ⟨_, .refl, by simp [unitStep, row, rowStep, entryRole]⟩
        · have len : (emittedRouting (.move j)).length = j.val + 3 := by fin_cases j <;> rfl
          have absent : (emittedRouting (.move j))[pc]? = none := List.getElem?_eq_none (by rw [len]; omega)
          exact ⟨_, .refl, by simp [unitStep, absent]⟩


private abbrev StopFrom (program : List MacroRow) (M : ℕ) (out : Target) :=
  ∀ a b, a ≤ M → b ≤ M → Terminates program M (entry out a b)

private def resetPC (pc stride : ℕ) (bit : Fin 2) : ℕ := pc + 2 + 2 * stride + 3 * bit.val

private theorem count_inverse_ends {program : List MacroRow} {pc stride M : ℕ} {even odd : Target}
    (layout : CountLayout program pc stride even odd)
    (evEnds : StopFrom program M even) (oddEnds : StopFrom program M odd)
    (bit : Fin 2) (a b : ℕ) (r : ArithmeticRole) (ha : a ≤ M) (hb : b ≤ M)
    (legal : legalDivRole 22 false r) :
    Terminates program M ⟨.row (resetPC pc stride bit + 2) r, a, b⟩ := by
  refine div_slot_terminates (layout.inverse bit) (by decide) ha hb legal ?_ ?_
  · by_cases zero : bit.val = 0
    · simpa only [ite_eq_left zero] using evEnds
    · simpa only [ite_eq_right zero] using oddEnds
  · exact fun a b _ _ => drain_terminates _ _ a b .fault (Or.inr rfl)

private theorem count_down_ends {program : List MacroRow} {pc stride M : ℕ} {even odd : Target}
    (layout : CountLayout program pc stride even odd)
    (evEnds : StopFrom program M even) (oddEnds : StopFrom program M odd)
    (bit : Fin 2) (a b : ℕ) (r : ArithmeticRole) (ha : a ≤ M) (hb : b ≤ M) :
    Terminates program M ⟨.row (resetPC pc stride bit + 1) r, a, b⟩ :=
  legal_role_down (layout.down bit)
    (fun _ => count_inverse_ends layout evEnds oddEnds bit _ _ .scratch
      ((Nat.sub_le _ _).trans ha) hb trivial)
    (fun _ => drain_terminates _ _ a b .fault (Or.inr rfl))

private theorem count_strip_starts {program : List MacroRow} {pc stride M : ℕ} {even odd : Target}
    (layout : CountLayout program pc stride even odd)
    (evEnds : StopFrom program M even) (oddEnds : StopFrom program M odd)
    (bit : Fin 2) (a b : ℕ) (ha : a ≤ M) (hb : b ≤ M) :
    Terminates program M (entry (.row (resetPC pc stride bit)) a b) := by
  by_cases valid : b = 0 ∧ 0 < a
  · obtain ⟨rfl, hp⟩ := valid
    have step := walk_div (a := a) (layout.strip bit) (by decide) hp ha
    by_cases divides : 11 ∣ a
    · rw [ite_eq_left divides] at step
      exact Terminates.prepend step (count_strip_starts layout evEnds oddEnds bit (a / 11) 0
        ((Nat.div_le_self _ _).trans ha) hb)
    · rw [ite_eq_right divides] at step
      exact Terminates.prepend step (count_down_ends layout evEnds oddEnds bit a 0 .scratch ha hb)
  · exact div_bad_entry (layout.strip bit) (by omega)
termination_by a
decreasing_by exact Nat.div_lt_self hp (by decide)

private theorem count_saturation_starts {program : List MacroRow} {pc stride M : ℕ} {even odd : Target}
    (layout : CountLayout program pc stride even odd)
    (evEnds : StopFrom program M even) (oddEnds : StopFrom program M odd)
    (phase : Fin (2 * stride)) (a b : ℕ) (ha : a ≤ M) (hb : b ≤ M) :
    Terminates program M (entry (.row (pc + 2 + phase.val)) a b) := by
  by_cases valid : b = 0 ∧ 0 < a
  · obtain ⟨rfl, hp⟩ := valid
    have sat := saturationExponent_spec 11 M a (by decide) hp ha
    let n := saturationExponent 11 M a
    let out := (phase.val + n) % (2 * stride)
    have hs : 0 < stride := by have := phase.isLt; omega
    have hphase : out < 2 * stride := Nat.mod_lt _ (by omega)
    have hbit : out / stride < 2 := (Nat.div_lt_iff_lt_mul hs).mpr hphase
    let bit : Fin 2 := ⟨out / stride, hbit⟩
    have run := walk_saturate_from (program := program) (M := M) (q := 11)
      (start := pc + 2) (phase := phase.val) (period := 2 * stride)
      (blocked := fun r => .row (pc + 2 + 2 * stride + 3 * (r / stride)))
      (fun r hr => layout.sat ⟨r, hr⟩) (by decide) phase.isLt hp sat
    exact Terminates.prepend run
      (count_strip_starts layout evEnds oddEnds bit (a * 11 ^ n) 0 sat.1 hb)
  · exact mul_bad_entry (layout.sat phase) (by omega)

/-- Termination of any emitted role in an affine count slice, reduced to
termination from its two possible successful continuations. -/
theorem count_slice_terminates {program : List MacroRow} {pc stride M addr a b : ℕ}
    {even odd : Target} {r : ArithmeticRole}
    (layout : CountLayout program pc stride even odd) (evEnds : StopFrom program M even)
    (oddEnds : StopFrom program M odd) (hs : 0 < stride)
    (lo : pc ≤ addr) (hi : addr < pc + 2 + 2 * stride + 6)
    (ha : a ≤ M) (hb : b ≤ M) (valid : EmittedRole program ⟨.row addr r, a, b⟩) :
    Terminates program M ⟨.row addr r, a, b⟩ := by
  let halt (a b : ℕ) := drain_terminates program M a b .fault (Or.inr rfl)
  have start : ∀ a b, a ≤ M → b ≤ M → ∀ r,
      Terminates program M ⟨.row (pc + 1) r, a, b⟩ := by
    intro x y hx hy r'
    exact legal_role_up layout.inc
      (fun cap => by
        simpa only [Nat.add_zero] using count_saturation_starts layout evEnds oddEnds
          (⟨0, by omega⟩ : Fin (2 * stride)) (x + 1) y (by omega) hy)
      (fun _ => halt x y)
  by_cases init : addr = pc
  · subst addr
    exact mul_slot_terminates layout.mul (by decide) ha hb (valid_mul layout.mul valid)
      (fun a b ha hb => start a b ha hb .scratch) (fun a b _ _ => halt a b)
  · by_cases next : addr = pc + 1
    · subst addr
      exact start a b ha hb r
    · by_cases sat : addr < pc + 2 + 2 * stride
      · let phase : Fin (2 * stride) := ⟨addr - (pc + 2), by omega⟩
        have addr_eq : addr = pc + 2 + phase.val := by dsimp [phase]; omega
        have line := layout.sat phase
        rw [← addr_eq] at line
        refine mul_slot_terminates line (by decide) ha hb (valid_mul line valid) ?_ ?_
        · intro a b ha hb
          have positive : 0 < 2 * stride := by omega
          let phase' : Fin (2 * stride) :=
            ⟨(phase.val + 1) % (2 * stride), Nat.mod_lt _ positive⟩
          exact count_saturation_starts layout evEnds oddEnds phase' a b ha hb
        · intro a b ha hb
          have hbit : phase.val / stride < 2 := (Nat.div_lt_iff_lt_mul hs).mpr phase.isLt
          exact count_strip_starts layout evEnds oddEnds ⟨_, hbit⟩ a b ha hb
      · let k := addr - (pc + 2 + 2 * stride)
        have hk : k < 6 := by dsimp [k]; omega
        let bit : Fin 2 := ⟨k / 3, by omega⟩
        have splitAddr : addr = resetPC pc stride bit + k % 3 := by dsimp [resetPC, bit, k]; omega
        have residue : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
        rcases residue with h0 | h1 | h2
        · rw [h0, Nat.add_zero] at splitAddr
          rw [splitAddr] at valid ⊢
          have line := layout.strip bit
          change program[resetPC pc stride bit]? =
            some ⟨.div 11, .row (resetPC pc stride bit), .row (resetPC pc stride bit + 1)⟩ at line
          exact div_slot_terminates line (by decide) ha hb (valid_div line valid)
            (count_strip_starts layout evEnds oddEnds bit)
            (fun a b ha hb => count_down_ends layout evEnds oddEnds bit a b .scratch ha hb)
        · rw [h1] at splitAddr
          rw [splitAddr]
          exact count_down_ends layout evEnds oddEnds bit a b r ha hb
        · rw [h2] at splitAddr
          have line := layout.inverse bit
          change program[resetPC pc stride bit + 2]? =
            some ⟨.div 22, if bit.val = 0 then even else odd, .fault⟩ at line
          rw [← splitAddr] at line
          rw [splitAddr]
          exact count_inverse_ends layout evEnds oddEnds bit a b r ha hb (valid_div line valid)

/-- The count graph terminates throughout the square even when entered at an
arbitrary emitted multiplication, division, or transfer role. -/
theorem count_walks_terminate (M : ℕ) (s : UnitState)
    (ha : s.a ≤ M) (hb : s.b ≤ M) (valid : EmittedRole (emittedRouting .count) s) :
    Terminates (emittedRouting .count) M s := by
  obtain ⟨r, a, b⟩ := s
  cases r with
  | drainY => exact drain_terminates _ _ _ _ .yes (Or.inl rfl)
  | drainN => exact drain_terminates _ _ _ _ .fault (Or.inr rfl)
  | row pc r =>
    by_cases inside : pc < 40
    · exact count_slice_terminates countLayout
        (fun a b _ _ => drain_terminates _ _ a b .fault (Or.inr rfl))
        (fun a b _ _ => drain_terminates _ _ a b .yes (Or.inl rfl))
        (by decide) (Nat.zero_le _) inside ha hb valid
    · have absent : (emittedRouting .count)[pc]? = none :=
        List.getElem?_eq_none (by change 40 ≤ pc; omega)
      exact ⟨_, .refl, by simp [unitStep, absent]⟩


end Banks
end LocalField

