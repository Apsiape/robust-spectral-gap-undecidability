import ChainGap.Finite
import RobustGap.Diag

namespace ChainGap
open RobustGap

set_option maxRecDepth 6000

def volumeBudget (n : ℕ) : ℕ := 2 ^ 100 * (n + 2 ^ 20 + 1) ^ 144
def sweepBudget (n : ℕ) : ℕ := (n + 2 ^ 20) ^ 128

theorem blockFits (n : ℕ) : 2 ^ 16 * blockSize n < 2 ^ fieldWidth n := by
  let v := n + 2 ^ 20
  change 2 ^ 16 * v ^ 2048 < 2 ^ (2048 * v.size + 16)
  calc
    _ < 2 ^ 16 * (2 ^ v.size) ^ 2048 := Nat.mul_lt_mul_of_pos_left
      (Nat.pow_lt_pow_left (Nat.lt_size_self v) (by norm_num)) (by norm_num)
    _ = _ := by rw [← pow_mul, ← pow_add]; congr 1; omega

theorem wordFits (n : ℕ) : 256 * fieldWidth n ≤ (n + 2 ^ 20) ^ 2 := by
  rw [pow_two]
  have hv : 256 ≤ n + 2 ^ 20 := by omega
  exact Nat.mul_le_mul hv (wordWidthBound n)

private theorem sizeDouble (v : ℕ) (hv : 0 < v) :
    2048 * (v+1).size + 16 ≤ 2 * (2048 * v.size + 16) := by
  have h : (v + 1).size ≤ v.size + 1 := by
    apply Nat.size_le.mpr
    rw [pow_succ]
    have hs := Nat.lt_size_self v
    omega
  have hp := Nat.size_pos.mpr hv
  omega

theorem nextWidth (n : ℕ) : fieldWidth (n + 1) ≤ 2 * fieldWidth n := by
  have eq : n + 1 + 2 ^ 20 = (n + 2 ^ 20) + 1 := by ac_rfl
  unfold fieldWidth
  rw [eq]
  exact sizeDouble _ (by omega)

theorem blockLarge (n : ℕ) : 20 * 1000 + 100 ≤ blockSize n := by
  unfold blockSize
  have h : 1 ≤ n + 2 ^ 20 := by omega
  exact (show 20100 ≤ n + 2 ^ 20 by omega).trans
    (Nat.le_self_pow (by decide) _)

theorem periodPos (k : ℕ) : 0 < period k := by
  unfold period blockSize
  positivity

theorem blockSize_primrec : Primrec blockSize :=
  primrec_pow.comp (Primrec.nat_add.comp Primrec.id (Primrec.const (2^20))) (Primrec.const 2048)

theorem period_primrec : Primrec period := by
  have step : Primrec₂ (fun (_ : Unit) (s : ℕ × ℕ) => s.2 * blockSize (s.1 + 1)) :=
    (Primrec.nat_mul.comp (Primrec.snd.comp Primrec.snd)
      (blockSize_primrec.comp (Primrec.succ.comp (Primrec.fst.comp Primrec.snd)))).to₂
  have base := (Primrec.nat_rec (Primrec.const (1 : ℕ)) step).to₂
  refine (base.comp (Primrec.const ()) Primrec.id).of_eq fun k => ?_
  induction k with
  | zero => simp [period]
  | succ k ih =>
    change Nat.rec 1 (fun n value => value * blockSize (n + 1)) k = period k at ih
    change Nat.rec 1 (fun n value => value * blockSize (n + 1)) k * blockSize (k+1) = _
    rw [ih]
    simp only [period, Finset.prod_range_succ]

end ChainGap
