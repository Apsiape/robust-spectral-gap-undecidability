import ChainGap.Definitions
import RobustGap.Diag
import Mathlib.Analysis.Complex.ExponentialBounds

namespace ChainGap
open RobustGap

/-- Power-of-two version of the integer order threshold in §17.1. The
majorant includes the short-interval spectral bounds supplied by the
analytic construction. -/
def orderThreshold (C Q : ℕ) : ℕ := 2 ^ ((2 + Q) ^ C)

def radiusPrecision (C : ℕ) (Q : ℕ → ℕ) (k : ℕ) : ℕ :=
  4 * orderThreshold C (Q k) + k

theorem radiusPrecision_computable (C : ℕ) (Q : ℕ → ℕ) (hQ : Computable Q) :
    Computable (radiusPrecision C Q) :=
  Primrec.nat_add.to_comp.comp
    (Primrec.nat_mul.to_comp.comp (Computable.const 4)
      (primrec_pow.to_comp.comp (Computable.const 2)
        (primrec_pow.to_comp.comp (Primrec.nat_add.to_comp.comp (Computable.const 2) hQ)
          (Computable.const C)))) Computable.id

theorem radiusMargin (C : ℕ) (Q : ℕ → ℕ) (k : ℕ) :
    4 * epsilon (radiusPrecision C Q) k * Real.exp (2 * orderThreshold C (Q k)) < 1 := by
  let A := orderThreshold C (Q k)
  have hexp : Real.exp 1 ≤ 4 := Real.exp_one_lt_d9.le.trans (by norm_num)
  have he : Real.exp (2 * A) ≤ (2 : ℝ) ^ (4 * A) := by
    calc
      _ = Real.exp (((2 * A : ℕ) : ℝ) * 1) := by push_cast; ring_nf
      _ = (Real.exp 1) ^ (2 * A) := Real.exp_nat_mul 1 (2 * A)
      _ ≤ (4 : ℝ) ^ (2 * A) := pow_le_pow_left₀ (by positivity) hexp _
      _ = _ := by
        rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, ← pow_mul]
        congr 1
        omega
  change 4 * (1 / (2 : ℝ) ^ (4 * A + k + 4)) * Real.exp (2 * A) < 1
  refine (mul_le_mul_of_nonneg_left he (by positivity)).trans_lt ?_
  rw [show 4 * A + k + 4 = 4 * A + (k + 4) by omega, pow_add]
  have hA : 0 < (2 : ℝ) ^ (4 * A) := by positivity
  have hk : 4 < (2 : ℝ) ^ (k + 4) := by
    exact (by norm_num : (4 : ℝ) < 2 ^ (4 : ℕ)).trans_le
      (pow_le_pow_right₀ (by norm_num) (by omega))
  rw [mul_one_div, div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
  simpa only [one_mul, mul_comm (4 : ℝ)] using mul_lt_mul_of_pos_left hk hA

end ChainGap
