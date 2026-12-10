import PlanarGap.Controller
import PlanarGap.Definitions

/-! Length division and physical addresses for the northwest tap chain. -/
namespace PlanarGap

theorem levelSide_step (C₀ L k : ℕ) :
    levelSide C₀ L (k + 1) = levelSide C₀ L k / zoom C₀ k := by
  simp only [levelSide, period, Nat.div_div_eq_div_mul, Nat.mul_comm]

theorem levelSide_pos {C₀ L k : ℕ} (h : period C₀ k ≤ L) : 0 < levelSide C₀ L k :=
  Nat.div_pos h (lt_of_lt_of_le (Nat.zero_lt_succ k) (period_ge_succ C₀ k))

theorem levelSide_zero {C₀ L k : ℕ} (h : L < period C₀ k) : levelSide C₀ L k = 0 :=
  Nat.div_eq_of_lt h

/-- Each fixed finite height occurs on all sufficiently large squares. -/
theorem level_present_eventually (C₀ k : ℕ) : ∃ L₀, ∀ L ≥ L₀, 0 < levelSide C₀ L k :=
  ⟨period C₀ k, fun _ h => levelSide_pos h⟩

/-- Each finite board terminates. This uses the same exact floor division as §3.1. -/
theorem level_terminates (C₀ L : ℕ) : levelSide C₀ L L = 0 :=
  levelSide_zero (lt_of_lt_of_le (Nat.lt_succ_self L) (period_ge_succ C₀ L))

theorem tap_in_macro {C₀ k i : ℕ} (hC : 16 ≤ C₀) (hi : i ≤ 2) : tap C₀ k i < zoom C₀ k := by
  have hD : 1 ≤ vertices C₀ k := Nat.succ_le_of_lt (pow_pos (by decide) _)
  have hExp : (C₀ + k) / 4 + 10 ≤ C₀ + k := by omega
  have hZoom : 1024 * vertices C₀ k ≤ 2 ^ (C₀ + k) := by
    simpa [vertices, pow_add, Nat.mul_comm] using Nat.pow_le_pow_right (by decide : 0 < 2) hExp
  have hLane : 128 + 64 * (4 * vertices C₀ k + i) < 2 ^ (C₀ + k) + 1 := by omega
  unfold tap zoom boxSide
  omega

theorem lowerAddress_lt_period {C₀ : ℕ} (hC : 16 ≤ C₀) (k : ℕ) :
    lowerAddress C₀ k < period C₀ k := by
  induction k with
  | zero => simp [lowerAddress, period]
  | succ k ih =>
    have hmul := Nat.mul_le_mul_left (period C₀ k)
      (show tap C₀ k 0 + 1 ≤ zoom C₀ k from tap_in_macro hC (by decide))
    rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm (period C₀ k) (zoom C₀ k)] at hmul
    simp only [period, lowerAddress]
    omega

theorem address_in_macro {C₀ : ℕ} (hC : 16 ≤ C₀) (p : ℕ) :
    address C₀ p < period C₀ (p + 1) := by
  have lower := lowerAddress_lt_period hC p
  have hmul := Nat.mul_le_mul_left (period C₀ p)
    (show tap C₀ p 1 + 1 ≤ zoom C₀ p from tap_in_macro hC (by decide))
  rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm (period C₀ p) (zoom C₀ p)] at hmul
  unfold address
  rw [period]
  omega

theorem answer_in_macro {C₀ : ℕ} (hC : 16 ≤ C₀) : tap C₀ 0 2 < zoom C₀ 0 :=
  tap_in_macro hC le_rfl

theorem sizeParam_ge_succ (C₀ p : ℕ) : p + 1 ≤ sizeParam C₀ p := by
  have h₁ := period_ge_succ C₀ p
  have ht : 1 ≤ tap C₀ p 1 := by unfold tap; omega
  have h₂ := Nat.mul_le_mul_left (period C₀ p) ht
  rw [Nat.mul_one] at h₂
  unfold sizeParam threshold address
  omega

end PlanarGap
