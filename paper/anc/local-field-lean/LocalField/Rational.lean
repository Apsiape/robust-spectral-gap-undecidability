import RobustGap.Comp
import Mathlib.Tactic

namespace LocalField

open RobustGap

/-- A rational number stored as a difference of naturals over a positive denominator. The
denominator is stored less one, so every code denotes a rational number. -/
abbrev RatCode := (ℕ × ℕ) × ℕ

namespace RatCode

noncomputable def val (x : RatCode) : ℝ := ((x.1.1 : ℝ) - x.1.2) / ((x.2 : ℝ) + 1)

def nat (n : ℕ) : RatCode := ((n, 0), 0)

def frac (num denMinusOne : ℕ) : RatCode := ((num, 0), denMinusOne)

def neg (x : RatCode) : RatCode := ((x.1.2, x.1.1), x.2)

def add (x y : RatCode) : RatCode :=
  ((x.1.1 * (y.2 + 1) + y.1.1 * (x.2 + 1),
    x.1.2 * (y.2 + 1) + y.1.2 * (x.2 + 1)), x.2 * (y.2 + 1) + y.2)

def sub (x y : RatCode) : RatCode := x.add y.neg

def mul (x y : RatCode) : RatCode :=
  ((x.1.1 * y.1.1 + x.1.2 * y.1.2, x.1.1 * y.1.2 + x.1.2 * y.1.1),
    x.2 * (y.2 + 1) + y.2)

def lt (x y : RatCode) : Bool :=
  decide (x.1.1 * (y.2 + 1) + y.1.2 * (x.2 + 1) <
    y.1.1 * (x.2 + 1) + x.1.2 * (y.2 + 1))

@[simp] theorem val_frac (a b : ℕ) : (frac a b).val = (a : ℝ) / ((b : ℝ) + 1) := by
  simp [frac, val]

@[simp] theorem val_nat (a : ℕ) : (nat a).val = a := by simp [nat, val]

@[simp] theorem val_neg (x : RatCode) : x.neg.val = -x.val := by
  simp [neg, val, ← neg_div, neg_sub]

@[simp] theorem val_add (x y : RatCode) : (x.add y).val = x.val + y.val := by
  simp only [add, val, Nat.cast_add, Nat.cast_mul, Nat.cast_one]
  have hd : (x.2 : ℝ) * (y.2 + 1) + y.2 + 1 = (x.2 + 1) * (y.2 + 1) := by ring
  rw [hd]
  field_simp
  ring

@[simp] theorem val_sub (x y : RatCode) : (x.sub y).val = x.val - y.val := by
  simp [sub, sub_eq_add_neg]

@[simp] theorem val_mul (x y : RatCode) : (x.mul y).val = x.val * y.val := by
  simp only [mul, val, Nat.cast_add, Nat.cast_mul, Nat.cast_one]
  have hd : (x.2 : ℝ) * (y.2 + 1) + y.2 + 1 = (x.2 + 1) * (y.2 + 1) := by ring
  rw [hd]
  field_simp
  ring

@[simp] theorem lt_true (x y : RatCode) : x.lt y = true ↔ x.val < y.val := by
  simp only [lt, decide_eq_true_eq, ← Nat.cast_lt (α := ℝ), Nat.cast_add, Nat.cast_mul,
    Nat.cast_one, val]
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  constructor <;> intro h <;> nlinarith

theorem primrec_frac : Primrec₂ frac :=
  (Primrec.fst.pair (Primrec.const 0)).pair Primrec.snd

theorem primrec_nat : Primrec nat :=
  (Primrec.id.pair (Primrec.const 0)).pair (Primrec.const 0)

theorem primrec_neg : Primrec neg :=
  ((Primrec.snd.comp Primrec.fst).pair (Primrec.fst.comp Primrec.fst)).pair Primrec.snd

private theorem arithmetic_primitives
    {f g : RatCode × RatCode → ℕ} (hf : Primrec f) (hg : Primrec g) :
    Primrec (fun xy => ((f xy, g xy), xy.1.2 * (xy.2.2 + 1) + xy.2.2)) := by
  let d₁ : Primrec (fun xy : RatCode × RatCode => xy.1.2) := Primrec.snd.comp Primrec.fst
  let d₂ : Primrec (fun xy : RatCode × RatCode => xy.2.2) := Primrec.snd.comp Primrec.snd
  exact (hf.pair hg).pair (Primrec.nat_add.comp
    (Primrec.nat_mul.comp d₁ (Primrec.succ.comp d₂)) d₂)

theorem primrec_add : Primrec₂ add := by
  let x₁ : Primrec (fun xy : RatCode × RatCode => xy.1.1.1) :=
    Primrec.fst.comp (Primrec.fst.comp Primrec.fst)
  let x₂ : Primrec (fun xy : RatCode × RatCode => xy.1.1.2) :=
    Primrec.snd.comp (Primrec.fst.comp Primrec.fst)
  let y₁ : Primrec (fun xy : RatCode × RatCode => xy.2.1.1) :=
    Primrec.fst.comp (Primrec.fst.comp Primrec.snd)
  let y₂ : Primrec (fun xy : RatCode × RatCode => xy.2.1.2) :=
    Primrec.snd.comp (Primrec.fst.comp Primrec.snd)
  let d₁ : Primrec (fun xy : RatCode × RatCode => xy.1.2 + 1) :=
    Primrec.succ.comp (Primrec.snd.comp Primrec.fst)
  let d₂ : Primrec (fun xy : RatCode × RatCode => xy.2.2 + 1) :=
    Primrec.succ.comp (Primrec.snd.comp Primrec.snd)
  exact arithmetic_primitives
    (Primrec.nat_add.comp (Primrec.nat_mul.comp x₁ d₂) (Primrec.nat_mul.comp y₁ d₁))
    (Primrec.nat_add.comp (Primrec.nat_mul.comp x₂ d₂) (Primrec.nat_mul.comp y₂ d₁))

theorem primrec_sub : Primrec₂ sub :=
  primrec_add.comp Primrec.fst (primrec_neg.comp Primrec.snd)

theorem primrec_mul : Primrec₂ mul := by
  let x₁ : Primrec (fun xy : RatCode × RatCode => xy.1.1.1) :=
    Primrec.fst.comp (Primrec.fst.comp Primrec.fst)
  let x₂ : Primrec (fun xy : RatCode × RatCode => xy.1.1.2) :=
    Primrec.snd.comp (Primrec.fst.comp Primrec.fst)
  let y₁ : Primrec (fun xy : RatCode × RatCode => xy.2.1.1) :=
    Primrec.fst.comp (Primrec.fst.comp Primrec.snd)
  let y₂ : Primrec (fun xy : RatCode × RatCode => xy.2.1.2) :=
    Primrec.snd.comp (Primrec.fst.comp Primrec.snd)
  exact arithmetic_primitives
    (Primrec.nat_add.comp (Primrec.nat_mul.comp x₁ y₁) (Primrec.nat_mul.comp x₂ y₂))
    (Primrec.nat_add.comp (Primrec.nat_mul.comp x₁ y₂) (Primrec.nat_mul.comp x₂ y₁))

theorem primrec_lt : Primrec₂ lt := by
  have h : Primrec fun x : ℕ × ℕ => decide (x.1 < x.2) :=
    (primrecRel_iff_primrec_decide).mp Primrec.nat_lt
  have k := primrec_sub.comp Primrec.snd Primrec.fst
  exact (h.comp ((Primrec.snd.comp (Primrec.fst.comp k)).pair
    (Primrec.fst.comp (Primrec.fst.comp k)))).of_eq (fun x => by
      rcases x with ⟨x, y⟩
      simp only [sub, add, neg, lt]
      simp [Nat.add_comm])

end RatCode

/-- Cauchy representation with uniform dyadic error using rational approximants. -/
def ComputableReal (x : ℝ) : Prop :=
  ∃ a : ℕ → RatCode, Computable a ∧ ∀ k, |(a k).val - x| ≤ 1 / 2 ^ k

end LocalField

