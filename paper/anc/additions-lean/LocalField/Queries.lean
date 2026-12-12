import LocalField.Rational

namespace LocalField

/-- All fractions in [0,1] are represented. Redundant codes are allowed. -/
noncomputable def unitFrac (c : ℕ) : ℝ :=
  ((min c.unpair.1 (c.unpair.2 + 1) : ℕ) : ℝ) / ((c.unpair.2 : ℝ) + 1)

noncomputable def scaleAt (c : ℕ) : ℝ := 1 + unitFrac c / 100

noncomputable def priceAt (cap : ℝ) (c : ℕ) : ℝ := cap * (2 * unitFrac c - 1)

def queryIndex (u q : ℕ) : ℕ := Nat.pair u q

@[simp] theorem unpair_queryIndex (u q : ℕ) : (queryIndex u q).unpair = (u, q) :=
  Nat.unpair_pair u q

theorem primrec_queryIndex : Primrec₂ queryIndex := Primrec₂.natPair

theorem unitFrac_pair (a b : ℕ) (h : a ≤ b + 1) :
    unitFrac (Nat.pair a b) = (a : ℝ) / ((b : ℝ) + 1) := by
  rw [unitFrac, Nat.unpair_pair]
  simp only [min_eq_left h]

theorem unitFrac_bounds (c : ℕ) : 0 ≤ unitFrac c ∧ unitFrac c ≤ 1 := by
  constructor
  · unfold unitFrac
    positivity
  · refine (div_le_one (by positivity)).mpr ?_
    exact_mod_cast min_le_right c.unpair.1 (c.unpair.2 + 1)

theorem scaleAt_bounds (c : ℕ) : 1 ≤ scaleAt c ∧ scaleAt c ≤ 101/100 := by
  unfold scaleAt
  obtain ⟨h₀, h₁⟩ := unitFrac_bounds c
  constructor <;> linarith

theorem priceAt_bounds (cap : ℝ) (h : 0 ≤ cap) (c : ℕ) :
    -cap ≤ priceAt cap c ∧ priceAt cap c ≤ cap := by
  unfold priceAt
  obtain ⟨h₀, h₁⟩ := unitFrac_bounds c
  constructor <;> nlinarith

def denominator (n : ℕ) : ℕ := 2 ^ n

theorem primrec_denominator : Primrec denominator :=
  (Primrec₂.unpaired'.mp Nat.Primrec.pow).comp (Primrec.const 2) Primrec.id

/-- Query the midpoint of dyadic cell j at level k. -/
def midpoint (k j : ℕ) : ℕ := Nat.pair (2 * j + 1) (denominator (k + 1) - 1)

theorem primrec_midpoint : Primrec₂ midpoint :=
  Primrec₂.natPair.comp
    (Primrec.succ.comp (Primrec.nat_mul.comp (Primrec.const 2) Primrec.snd))
    (Primrec.nat_sub.comp (primrec_denominator.comp (Primrec.succ.comp Primrec.fst))
      (Primrec.const 1))

/-- Boolean responses select closed halves. Either response at an exact tie retains the root. -/
def cell (S : ℕ → Bool) (u : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => bif S (queryIndex u (midpoint k (cell S u k))) then
      2 * cell S u k else 2 * cell S u k + 1

theorem computable_cell (S : ℕ → Bool) (hS : Computable S) : Computable₂ (cell S) := by
  have hstep : Computable₂ fun (uk : ℕ × ℕ) (kj : ℕ × ℕ) =>
      bif S (queryIndex uk.1 (midpoint kj.1 kj.2)) then 2 * kj.2 else 2 * kj.2 + 1 := by
    let u : Computable (fun x : (ℕ × ℕ) × (ℕ × ℕ) => x.1.1) :=
      Computable.fst.comp Computable.fst
    let j : Computable (fun x : (ℕ × ℕ) × (ℕ × ℕ) => x.2.2) :=
      Computable.snd.comp Computable.snd
    let j₂ := Primrec.nat_mul.to_comp.comp (Computable.const 2) j
    exact Computable.cond
      (hS.comp (primrec_queryIndex.to_comp.comp u
        (primrec_midpoint.to_comp.comp (Computable.fst.comp Computable.snd) j)))
      j₂ (Primrec.succ.to_comp.comp j₂)
  exact (Computable.nat_rec Computable.snd (Computable.const 0) hstep).of_eq (by
    rintro ⟨u, k⟩

    induction k with
    | zero => rfl
    | succ k ih => simp only [cell, ih])

/-- Left endpoint of the rational bracket, in physical price units. -/
def approxRoot (cap : RatCode) (S : ℕ → Bool) (u k : ℕ) : RatCode :=
  cap.mul (((RatCode.frac (2 * cell S u k) (denominator k - 1))).sub (RatCode.nat 1))

theorem computable_approxRoot (cap : RatCode) (S : ℕ → Bool) (hS : Computable S) :
    Computable₂ (approxRoot cap S) :=
  RatCode.primrec_mul.to_comp.comp (Computable.const cap)
    (RatCode.primrec_sub.to_comp.comp
      (RatCode.primrec_frac.to_comp.comp
        (Primrec.nat_mul.to_comp.comp (Computable.const 2) (computable_cell S hS))
        (Primrec.nat_sub.to_comp.comp
          (primrec_denominator.to_comp.comp Computable.snd) (Computable.const 1)))
      (Computable.const (RatCode.nat 1)))

noncomputable def leftEndpoint (cap : ℝ) (k j : ℕ) : ℝ :=
  cap * (2 * (j : ℝ) / 2 ^ k - 1)

theorem approxRoot_val (cap : RatCode) (S : ℕ → Bool) (u k : ℕ) :
    (approxRoot cap S u k).val = leftEndpoint cap.val k (cell S u k) := by
  have h : 1 ≤ denominator k := by exact Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ (by decide))
  simp only [approxRoot, leftEndpoint, RatCode.val_mul, RatCode.val_sub,
    RatCode.val_frac, RatCode.val_nat, Nat.cast_mul, Nat.cast_ofNat]
  have he : ((denominator k - 1 : ℕ) : ℝ) + 1 = (2 : ℝ)^k := by
    exact_mod_cast Nat.sub_add_cancel h
  rw [he, Nat.cast_one]

theorem priceAt_midpoint (cap : ℝ) {k j : ℕ} (hj : j < denominator k) :
    priceAt cap (midpoint k j) = leftEndpoint cap (k + 1) (2 * j + 1) := by
  have h : 1 ≤ denominator (k + 1) := by exact Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ (by decide))
  have h' : 2*j + 1 ≤ denominator (k+1) := by
    unfold denominator at *
    rw [pow_succ]
    omega
  unfold priceAt midpoint leftEndpoint
  rw [unitFrac_pair _ _ (by simpa only [Nat.sub_add_cancel h] using h')]
  have he : ((denominator (k+1) - 1 : ℕ) : ℝ) + 1 = (2 : ℝ)^(k+1) := by
    exact_mod_cast Nat.sub_add_cancel h
  rw [he, mul_div_assoc]

theorem leftEndpoint_double (cap : ℝ) (k j : ℕ) :
    leftEndpoint cap (k+1) (2*j) = leftEndpoint cap k j := by
  unfold leftEndpoint
  push_cast
  rw [pow_succ]
  ring

theorem cell_brackets (cap : ℝ) (S : ℕ → Bool) (u : ℕ) (x : ℝ)
    (hx : -cap ≤ x ∧ x ≤ cap)
    (high : ∀ q, x < priceAt cap q → S (queryIndex u q) = true)
    (low : ∀ q, priceAt cap q < x → S (queryIndex u q) = false) :
    ∀ k, cell S u k < denominator k ∧
      leftEndpoint cap k (cell S u k) ≤ x ∧ x ≤ leftEndpoint cap k (cell S u k + 1) := by
  intro k
  induction k with
  | zero => norm_num [denominator, cell, leftEndpoint]; exact hx
  | succ k ih =>
    let j := cell S u k
    have hj : j < denominator k := ih.1
    have hm := priceAt_midpoint cap hj
    have hn : denominator (k+1) = 2 * denominator k := by
      simp [denominator, pow_succ, Nat.mul_comm]
    change (bif S (queryIndex u (midpoint k j)) then 2*j else 2*j+1) < _ ∧ 
      leftEndpoint cap (k+1) (bif S (queryIndex u (midpoint k j)) then 2*j else 2*j+1) ≤ x ∧
      x ≤ leftEndpoint cap (k+1) ((bif S (queryIndex u (midpoint k j)) then 2*j else 2*j+1)+1)
    -- The branch inequalities use strict queries and therefore allow either tie response.
    cases h : S (queryIndex u (midpoint k j)) with
    | false =>
      have hle : priceAt cap (midpoint k j) ≤ x := le_of_not_gt fun hlt => by
        rw [high _ hlt] at h
        contradiction

      change 2*j+1 < _ ∧ leftEndpoint cap (k+1) (2*j+1) ≤ x ∧
        x ≤ leftEndpoint cap (k+1) (2*j+1+1)
      refine ⟨by omega, hm ▸ hle, ?_⟩
      rw [show 2*j+1+1 = 2*(j+1) by omega, leftEndpoint_double]
      exact ih.2.2
    | true =>
      have hle : x ≤ priceAt cap (midpoint k j) := le_of_not_gt fun hlt => by
        rw [low _ hlt] at h
        contradiction

      change 2*j < _ ∧ leftEndpoint cap (k+1) (2*j) ≤ x ∧
        x ≤ leftEndpoint cap (k+1) (2*j+1)
      exact ⟨by omega, (leftEndpoint_double cap k j).symm ▸ ih.2.1, hm ▸ hle⟩

theorem approxRoot_error (cap : RatCode) (S : ℕ → Bool) (u : ℕ) (x : ℝ)
    (hx : -cap.val ≤ x ∧ x ≤ cap.val)
    (high : ∀ q, x < priceAt cap.val q → S (queryIndex u q) = true)
    (low : ∀ q, priceAt cap.val q < x → S (queryIndex u q) = false) (k : ℕ) :
    |(approxRoot cap S u k).val - x| ≤ 2 * cap.val / 2 ^ k := by
  obtain ⟨_, hl, hr⟩ := cell_brackets cap.val S u x hx high low k
  rw [approxRoot_val, abs_of_nonpos (sub_nonpos.mpr hl)]

  have hstep : leftEndpoint cap.val k (cell S u k + 1) =
      leftEndpoint cap.val k (cell S u k) + 2 * cap.val / 2 ^ k := by
    unfold leftEndpoint
    push_cast
    ring
  linarith

end LocalField

