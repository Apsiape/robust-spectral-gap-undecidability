import LocalField.StationMachine
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.ModEq

namespace LocalField
namespace StationSelection

/-- The seed printed for positive station index i has input valuation floor(log₇(11^i)). -/
def seedExponent (i : ℕ) : ℕ := Nat.log 7 (11 ^ i)

theorem seedExponent_brackets (i : ℕ) (hi : 0 < i) :
    11 ^ (i - 1) < 7 ^ seedExponent i ∧ 7 ^ seedExponent i ≤ 11 ^ i := by
  have h := Nat.lt_pow_succ_log_self (by decide : 1 < 7) (11 ^ i)
  change 11 ^ i < 7 ^ (seedExponent i + 1) at h
  rw [pow_succ] at h
  have e : (11 : ℕ)^i = 11 ^ (i - 1) * 11 := by
    conv_lhs => rw [← Nat.sub_add_cancel (show 1 ≤ i from hi)]
    rw [pow_succ]
  rw [e] at h
  exact ⟨by omega, Nat.pow_log_le_self 7 (by positivity)⟩

theorem recoverSeedIndex (i j : ℕ) (hi : 0 < i) (hj : 0 < j) :
    (11 ^ (j - 1) < 7 ^ seedExponent i ∧ 7 ^ seedExponent i ≤ 11 ^ j) ↔ j = i := by
  constructor
  · rintro ⟨lo, high⟩
    have facts := seedExponent_brackets i hi
    apply le_antisymm
    · by_contra! lt
      have h : (11 : ℕ)^i ≤ 11 ^ (j - 1) := Nat.pow_le_pow_right (by decide) (by omega)
      exact (not_lt_of_ge (facts.2.trans h)) lo
    · by_contra! lt
      have h : (11 : ℕ)^j ≤ 11 ^ (i - 1) := Nat.pow_le_pow_right (by decide) (by omega)
      exact (not_lt_of_ge (high.trans h)) facts.1
  · rintro rfl
    exact seedExponent_brackets _ hj

theorem seedExponent_strictMono : StrictMono seedExponent := by
  intro i j hij
  have hj := seedExponent_brackets j (by omega)
  have hi : (7 : ℕ)^seedExponent i ≤ 11 ^ i := Nat.pow_log_le_self 7 (by positivity)
  have le : (11 : ℕ)^i ≤ 11 ^ (j - 1) := Nat.pow_le_pow_right (by decide) (by omega)
  by_contra! h
  exact (not_lt_of_ge ((Nat.pow_le_pow_right (by decide : 0 < (7 : ℕ)) h).trans
    (hi.trans le))) hj.1

def ell (n : ℕ) : ℕ := 32 + n
def modulus5 (n : ℕ) : ℕ := 4 * 5 ^ ell n
def modulus7 (n : ℕ) : ℕ := 3 * 7 ^ ell n
def residue5 (n : ℕ) : ℕ := 4 * 5 ^ (ell n - 1)
def residue7 (n : ℕ) : ℕ := 1 + 3 * 7 ^ (ell n - 1)

theorem modulus5_pos (n : ℕ) : 0 < modulus5 n := by unfold modulus5; positivity
theorem modulus7_pos (n : ℕ) : 0 < modulus7 n := by unfold modulus7; positivity

private theorem ell_step (n : ℕ) : ell n = ell n - 1 + 1 := by unfold ell; omega

theorem modulus5_scale (n : ℕ) : modulus5 n = residue5 n * 5 := by
  unfold modulus5 residue5
  conv_lhs => rw [ell_step n, pow_succ]
  rw [Nat.mul_assoc]

theorem modulus7_scale (n : ℕ) : modulus7 n = (residue7 n - 1) * 7 := by
  unfold modulus7 residue7
  conv_lhs => rw [ell_step n, pow_succ]
  rw [Nat.add_sub_cancel_left, Nat.mul_assoc]

theorem residue5_lt (n : ℕ) : residue5 n < modulus5 n := by
  have h : 0 < residue5 n := by unfold residue5; positivity
  rw [modulus5_scale]
  omega

theorem residue7_lt (n : ℕ) : residue7 n < modulus7 n := by
  have hp : 0 < 3 * (7 : ℕ) ^ (ell n - 1) := by positivity
  have h : 1 < residue7 n := by unfold residue7; omega
  rw [modulus7_scale]
  omega

theorem moduli_coprime (n : ℕ) : (modulus5 n).Coprime (modulus7 n) := by
  unfold modulus5 modulus7
  rw [Nat.coprime_mul_iff_left, Nat.coprime_mul_iff_right, Nat.coprime_mul_iff_right]
  exact ⟨⟨by decide, (show (4 : ℕ).Coprime 7 by decide).pow_right _⟩,
    ⟨(show (5 : ℕ).Coprime 3 by decide).pow_left _,
      Nat.Coprime.pow _ _ (by decide : (5 : ℕ).Coprime 7)⟩⟩

def ExponentSpec (n lower T : ℕ) : Prop :=
  lower < T ∧ T % modulus5 n = residue5 n ∧ T % modulus7 n = residue7 n

instance (n lower T : ℕ) : Decidable (ExponentSpec n lower T) := by
  unfold ExponentSpec
  infer_instance

private theorem exponent_exists (n lower : ℕ) : ∃ T, ExponentSpec n lower T := by
  let a := modulus5 n
  let b := modulus7 n
  obtain ⟨T, h5, h7⟩ := Nat.chineseRemainder (moduli_coprime n) (residue5 n) (residue7 n)
  change T ≡ residue5 n [MOD a] at h5
  change T ≡ residue7 n [MOD b] at h7
  let shift := (lower + 1) * (a * b)
  have one : 1 ≤ a * b := Nat.mul_pos (modulus5_pos n) (modulus7_pos n)
  have shift_big : lower + 1 ≤ shift := by
    simpa [shift] using Nat.mul_le_mul_left (lower + 1) one
  have div5 : a ∣ shift := ⟨(lower + 1) * b, by dsimp [shift]; ac_rfl⟩
  have div7 : b ∣ shift := ⟨(lower + 1) * a, by dsimp [shift]; ac_rfl⟩
  have same5 := h5.add (Nat.modEq_zero_iff_dvd.mpr div5)
  have same7 := h7.add (Nat.modEq_zero_iff_dvd.mpr div7)
  dsimp only [a] at same5
  dsimp only [b] at same7
  exact ⟨T + shift, by omega,
    by simpa [Nat.ModEq, Nat.mod_eq_of_lt (residue5_lt n)] using same5,
    by simpa [Nat.ModEq, Nat.mod_eq_of_lt (residue7_lt n)] using same7⟩

/-- The successive least CRT exponent in the paper is characterized by its
lower bound, its two residues, and minimality among natural solutions. -/
noncomputable def leastExponent (n lower : ℕ) : ℕ := Nat.find (exponent_exists n lower)

theorem leastExponent_spec (n lower : ℕ) :
    ExponentSpec n lower (leastExponent n lower) := Nat.find_spec (exponent_exists n lower)

theorem leastExponent_le {n lower T : ℕ} (h : ExponentSpec n lower T) :
    leastExponent n lower ≤ T := Nat.find_min' (exponent_exists n lower) h

/-- Every candidate in the first residue class is its representative plus a
natural multiple of the first modulus. -/
theorem firstResidue_iff (n T : ℕ) :
    T % modulus5 n = residue5 n ↔ ∃ j, T = residue5 n + modulus5 n * j := by
  constructor
  · intro h
    exact ⟨T / modulus5 n, by rw [← h]; exact (Nat.mod_add_div _ _).symm⟩
  · rintro ⟨j, rfl⟩
    rw [Nat.add_mod, Nat.mul_mod_right, Nat.add_zero, Nat.mod_mod,
      Nat.mod_eq_of_lt (residue5_lt n)]

private theorem four_dvd_two_pow {n : ℕ} (hn : 2 ≤ n) : 4 ∣ sourcePower 2 n :=
  pow_dvd_pow (2 : ℕ) hn

private theorem four_dvd_exponent : 4 ∣ largeExponent :=
  four_dvd_two_pow (n := sourcePower 2 64) (by decide)
 
private theorem count_power (J k : ℕ) (hJ : 4 ∣ J) :
    2 ^ (3 * J * k / 4) = 2 ^ ((J * 3 / 4) * k) := by
  have h3 : 4 ∣ 3 * J := dvd_mul_of_dvd_right hJ 3
  rcases h3 with ⟨a, ha⟩
  rw [Nat.mul_comm J 3, ha, Nat.mul_assoc,
    Nat.mul_div_cancel_left _ (by decide : 0 < 4), Nat.mul_div_cancel_left _ (by decide : 0 < 4)]

theorem ordinaryCount_exact (n : ℕ) :
    ordinaryCount n = 2 ^ ((largeExponent * 3 / 4) * stationLength n) :=
  count_power largeExponent (stationLength n) four_dvd_exponent

def tierSize (n : ℕ) : ℕ := ordinaryCount n + 1

theorem tierSize_pos (n : ℕ) : 0 < tierSize n := Nat.succ_pos _

attribute [local irreducible] tierSize ordinaryCount largeExponent

private def precedingWith (size : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => precedingWith size n + size n

def preceding : ℕ → ℕ := precedingWith tierSize

theorem preceding_succ (n : ℕ) : preceding (n + 1) = preceding n + tierSize n := rfl

structure Cursor where
  tier : ℕ
  remaining : ℕ
  previous : ℕ

def firstCursor : Cursor := ⟨0, tierSize 0, 0⟩

def Cursor.bound (c : Cursor) : ℕ := max (1000 * stationLength c.tier) (c.previous + 100)

noncomputable def Cursor.output (c : Cursor) : ℕ := leastExponent c.tier c.bound

private noncomputable def Cursor.advanceWith (size : ℕ → ℕ) (c : Cursor) : Cursor :=
  if c.remaining = 1 then ⟨c.tier + 1, size (c.tier + 1), c.output⟩
  else ⟨c.tier, c.remaining - 1, c.output⟩

noncomputable def Cursor.advance : Cursor → Cursor := Cursor.advanceWith tierSize

theorem Cursor.advance_next {c : Cursor} (h : c.remaining = 1) :
    c.advance = ⟨c.tier + 1, tierSize (c.tier + 1), c.output⟩ := by
  simp only [Cursor.advance, Cursor.advanceWith, ite_eq_left h]

theorem Cursor.advance_same {c : Cursor} (h : c.remaining ≠ 1) :
    c.advance = ⟨c.tier, c.remaining - 1, c.output⟩ := by
  simp only [Cursor.advance, Cursor.advanceWith, ite_eq_right h]

private noncomputable def cursorWith (size : ℕ → ℕ) : ℕ → Cursor
  | 0 => ⟨0, size 0, 0⟩
  | i + 1 => (cursorWith size i).advanceWith size

/-- Cursor number 0 describes positive station index 1. Each advance computes
an exponent without consulting the tape language. -/
noncomputable def cursor : ℕ → Cursor := cursorWith tierSize

theorem cursor_zero : cursor 0 = firstCursor := by
  unfold cursor firstCursor
  rw [cursorWith]

theorem cursor_succ (i : ℕ) : cursor (i + 1) = (cursor i).advance := rfl

private theorem cursor_position_aux (size : ℕ → ℕ) (pos : ∀ n, 0 < size n) (i : ℕ) :
    let c := cursorWith size i
    0 < c.remaining ∧ c.remaining ≤ size c.tier ∧
      precedingWith size c.tier + (size c.tier - c.remaining) = i := by
  induction i with
  | zero => simp [cursorWith, precedingWith, pos]
  | succ i ih =>
    let c := cursorWith size i
    change 0 < c.remaining ∧ c.remaining ≤ size c.tier ∧
      precedingWith size c.tier + (size c.tier - c.remaining) = i at ih
    change 0 < (c.advanceWith size).remaining ∧
      (c.advanceWith size).remaining ≤ size (c.advanceWith size).tier ∧
      precedingWith size (c.advanceWith size).tier +
        (size (c.advanceWith size).tier - (c.advanceWith size).remaining) = i + 1
    by_cases endTier : c.remaining = 1
    · simp [Cursor.advanceWith, endTier, precedingWith, pos]
      omega
    · simp only [Cursor.advanceWith, ite_eq_right endTier]
      exact ⟨by omega, by omega, by omega⟩

theorem cursor_position (i : ℕ) :
    let c := cursor i
    0 < c.remaining ∧ c.remaining ≤ tierSize c.tier ∧
      preceding c.tier + (tierSize c.tier - c.remaining) = i :=
  cursor_position_aux tierSize tierSize_pos i

/-- Exactly the last of the consecutive tier indices is optional. -/
theorem cursor_tier_bounds (i : ℕ) :
    preceding (cursor i).tier < i + 1 ∧ i + 1 ≤ preceding ((cursor i).tier + 1) ∧
      ((cursor i).remaining = 1 ↔ i + 1 = preceding ((cursor i).tier + 1)) := by
  obtain ⟨pos, le, h⟩ := cursor_position i
  simp only [preceding_succ]
  omega

def SelectedAccepts (i : ℕ) : Prop :=
  let c := cursor i
  c.remaining = 1 → physicalBlankHalts c.tier

end StationSelection
end LocalField

