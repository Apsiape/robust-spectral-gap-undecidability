import Additions.Tables

open RobustGap LocalField
namespace Additions
noncomputable section

/-- The level parameters of B and F. level n is u_(n+1), starting with u_1. -/
structure Powers where
  B : ℕ
  n₀ : ℕ
  a : ℕ
  E : ℕ

def level (P : Powers) : ℕ → ℕ := Nat.rec 10 fun n x => 16 * (n+1+P.n₀)^P.B * x

def cost (P : Powers) (j : ℕ) := (level P j ^ P.a) ^ P.E
def tolerance (P : Powers) (lam : ℚ) (j : ℕ) : ℝ := (lam : ℝ) / 2^(cost P j)
def width (j : ℕ) : ℕ := 2^(j^3)
def mesh (P : Powers) (c j : ℕ) : ℕ := 2^(c + cost P j)

theorem primrec_width : Primrec width :=
  primrec_denominator.comp (primrec_pow.comp Primrec.id (Primrec.const 3))

theorem primrec_cost (P : Powers) : Primrec (cost P) := by
  have h : Primrec (level P) := Primrec.nat_rec₁ 10
    (Primrec.nat_mul.comp (Primrec.nat_mul.comp (Primrec.const 16)
      (primrec_pow.comp (Primrec.nat_add.comp (Primrec.succ.comp Primrec.fst)
        (Primrec.const P.n₀)) (Primrec.const P.B))) Primrec.snd)
  exact primrec_pow.comp (primrec_pow.comp h (Primrec.const P.a)) (Primrec.const P.E)

theorem primrec_mesh (P : Powers) (c : ℕ) : Primrec (mesh P c) :=
  primrec_denominator.comp (Primrec.nat_add.comp (Primrec.const c) (primrec_cost P))

theorem level_bound (P : Powers) (j : ℕ) :
    level P j ≤ 2^(4 + (4+(j+P.n₀)*P.B)*j) := by
  induction j with
  | zero => change 10 ≤ _; norm_num
  | succ j ih =>
    have h := Nat.lt_two_pow_self (n := j+1+P.n₀)
    have hinc : 4+(j+P.n₀)*P.B ≤ 4+(j+1+P.n₀)*P.B := by gcongr; omega
    change 16 * (j+1+P.n₀)^P.B * level P j ≤ _
    calc
      _ ≤ 2^4 * (2^(j+1+P.n₀))^P.B * 2^(4+(4+(j+1+P.n₀)*P.B)*j) := by
        exact Nat.mul_le_mul (Nat.mul_le_mul_left 16 (Nat.pow_le_pow_left h.le _))
          (ih.trans (Nat.pow_le_pow_right (by decide) (Nat.add_le_add_left
            (Nat.mul_le_mul_right j hinc) 4)))
      _ = _ := by rw [← pow_mul, ← pow_add, ← pow_add]; congr 1; ring

def quadratic (P : Powers) := (8+2*P.B)*P.a*P.E

theorem cost_bound (P : Powers) (j : ℕ) (hj : 1 ≤ j) (hn : P.n₀ ≤ j) :
    cost P j ≤ 2^(quadratic P * j^2) := by
  have h : 4+(4+(j+P.n₀)*P.B)*j ≤ (8+2*P.B)*j^2 := by
    have h1 : j ≤ j^2 := by nlinarith
    have h2 : 4 ≤ 4*j^2 := by omega
    have h3 : 4*j ≤ 4*j^2 := by omega
    have h4 := Nat.mul_le_mul_right (P.B*j) (show j+P.n₀ ≤ 2*j by omega)
    nlinarith
  unfold cost quadratic
  calc
    _ ≤ ((2^((8+2*P.B)*j^2)) ^ P.a) ^ P.E := by
      exact Nat.pow_le_pow_left (Nat.pow_le_pow_left
        ((level_bound P j).trans (Nat.pow_le_pow_right (by decide) h)) _) _
    _ = _ := by rw [← pow_mul, ← pow_mul]; congr 1; ring

theorem mesh_exists (P : Powers) (D : ℕ) (lam : ℚ) (hl : 0 < lam) :
    ∃ c : ℕ, ∀ j, 4 ≤ mesh P c j ∧
      (D : ℝ)*D*(2/mesh P c j) < 1/16 ∧
      (D : ℝ)*D*(2/mesh P c j) < tolerance P lam j / 4 := by
  have hl' : (0 : ℝ) < lam := by exact_mod_cast hl
  obtain ⟨c,hc⟩ := exists_nat_gt (max 4 (max (32*(D:ℝ)*D) (8*D*D/lam)))
  have hc' : (c : ℝ) < 2^c := by exact_mod_cast (Nat.lt_two_pow_self (n := c))
  obtain ⟨h4, hD, hlam⟩ := (show (4 : ℝ) < 2^c ∧ 32*(D:ℝ)*D < 2^c ∧
      8*(D:ℝ)*D/lam < 2^c by simpa [max_lt_iff] using hc.trans hc')
  rw [div_lt_iff₀ hl'] at hlam
  refine ⟨c, fun j => ?_⟩
  have hm : (2 : ℝ)^c ≤ (mesh P c j : ℝ) := by
    unfold mesh
    push_cast
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have hp : 0 < (mesh P c j : ℝ) := by linarith
  refine ⟨by exact_mod_cast (h4.trans_le hm).le, ?_, ?_⟩
  · rw [← mul_div_assoc, div_lt_iff₀ hp]
    linarith
  · unfold mesh tolerance
    push_cast
    rw [pow_add]
    field_simp
    linarith

/-- Strict counting bound including duplicates, without taking logarithms.
The entire dyadic grid fits below the number of possible width-j rows. -/
theorem net_fits (P : Powers) (D c j : ℕ) (hn : P.n₀ ≤ j)
    (hj : quadratic P + (c+3)*(2*D*D) < j) :
    (net D (mesh P c j)).length < 2^(width j) := by
  have hj1 : 1 ≤ j := by omega
  let d := 2*D*D
  let b := quadratic P * j^2
  let t := c + cost P j
  have hpow : 1 ≤ 2^b := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have h1 : t+2 ≤ (c+3)*2^b := by
    have hx : cost P j ≤ 2^b := cost_bound P j hj1 hn
    dsimp [t]
    nlinarith
  have h2 : (c+3)*d + b < j^3 := by
    have hmul := Nat.mul_lt_mul_of_pos_right hj (show 0 < j^2 by positivity)
    have hh := Nat.mul_le_mul_left ((c+3)*d) (show 1 ≤ j^2 by nlinarith)
    dsimp [b, d] at *
    nlinarith
  have h3 : (t+2)*d < width j := by
    calc
      _ ≤ (c+3)*2^b*d := Nat.mul_le_mul_right d h1
      _ = (c+3)*d*2^b := by ring
      _ ≤ 2^((c+3)*d)*2^b := Nat.mul_le_mul_right _ Nat.lt_two_pow_self.le
      _ < width j := by
        rw [← pow_add]
        exact Nat.pow_lt_pow_right (by decide) h2
  apply (net_card D _).trans_lt
  have ht : 2*mesh P c j + 1 ≤ 2^(t+2) := by
    change 2*2^t+1 ≤ _
    rw [pow_add _ t 2]
    have : 0 < (2:ℕ)^t := by positivity
    omega
  calc
    _ ≤ (2^(t+2))^d := Nat.pow_le_pow_left ht _
    _ < _ := by rw [← pow_mul]; exact Nat.pow_lt_pow_right (by decide) h3

end
end Additions
