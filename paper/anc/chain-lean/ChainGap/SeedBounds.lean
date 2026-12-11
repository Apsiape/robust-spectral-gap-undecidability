import ChainGap.Physical
import ChainGap.SizeBounds

namespace ChainGap
open RobustGap
open scoped Matrix.Norms.L2Operator

set_option maxRecDepth 6000
set_option maxHeartbeats 1000000

private theorem abs_delta (row target : Word) (a : ℚ) :
    |deltaEntry row target a| ≤ |a| := by
  unfold deltaEntry
  split <;> simp

private theorem flag_bound (p : Prop) [Decidable p] : |flag p| ≤ (1 : ℚ) := by
  unfold flag
  split <;> norm_num

private theorem sign_bound (p : Prop) [Decidable p] : |sign p| = (1 : ℚ) := by
  unfold sign
  split <;> norm_num

private theorem abs_sum_const {α : Type*} [Fintype α] (f : α → ℚ) (C : ℚ)
    (h : ∀ i, |f i| ≤ C) : |∑ i, f i| ≤ Fintype.card α * C := by
  calc
    |∑ i, f i| ≤ ∑ i, |f i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : α, C := Finset.sum_le_sum fun i _ => h i
    _ = _ := by simp

private theorem t_bound (k : ℕ) : |tPrice k| ≤ 1 := by
  rw [tPrice, abs_of_nonneg (by positivity)]
  exact (div_le_one (by positivity)).mpr (one_le_pow₀ (by norm_num))

private theorem z_le (k : ℕ) : zPrice k ≤ 1 := by
  unfold zPrice
  exact (div_le_one (by positivity)).mpr (one_le_pow₀ (by norm_num))

private theorem line_bound (k : ℕ) (b : Bool) (row col : Word) (i : Fin 4) :
    |lineEntry k b row col i| ≤ 2 := by
  dsimp only [lineEntry]
  by_cases hi : letter (col i) < 2
  · simp [hi]
  · rw [ite_eq_right hi]
    apply (abs_sum_const (α := Fin 2) _ 1 ?_).trans (by simp)
    intro j
    apply (abs_delta _ _ _).trans
    rw [abs_mul, sign_bound, one_mul]
    cases b
    · norm_num
    · simp only [Bool.true_eq, ite_true]
      rw [abs_of_nonneg (by unfold zPrice; positivity)]
      apply (div_le_one (by positivity)).mpr
      exact (pow_le_one₀ (by unfold zPrice; positivity) (z_le k)).trans (le_add_of_nonneg_right (sq_nonneg (zPrice k)))

private theorem pad_bound (row col : Word) : |padEntry row col| ≤ (2 : ℚ)^52 := by
  apply (abs_delta _ _ _).trans
  rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℚ) ≤ 2 ^ 50)]
  refine (mul_le_mul_of_nonneg_left (abs_add_le _ _) (by positivity)).trans ?_
  have h₁ : |(if col 0 = 0 then -1 else if col 0 = 1 then 2 else 0 : ℚ)| ≤ 2 := by
    split_ifs <;> norm_num
  have h₂ : |(if col 3 = 1 then -1 else if col 3 = 0 then 2 else 0 : ℚ)| ≤ 2 := by
    split_ifs <;> norm_num
  linarith only [h₁,h₂]

private theorem unit_bound (k : ℕ) (row col : Word) (i : Fin 4) :
    |unitEntry k row col i| ≤ 2 := by
  dsimp only [unitEntry]
  split
  · norm_num
  · rw [abs_div, abs_of_nonneg (by norm_num : (0 : ℚ) ≤ 4)]
    apply (div_le_iff₀ (by norm_num)).mpr
    refine (abs_add_le _ _).trans (add_le_add ((abs_delta _ _ _).trans
      ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl))) le_rfl) |>.trans ?_
    have t : |tPrice k / (period k : ℚ)| ≤ 1 := by
      rw [abs_div]
      apply (div_le_one (abs_pos.mpr (by exact_mod_cast (periodPos k).ne'))).mpr
      exact (t_bound k).trans (by rw [abs_of_nonneg (by positivity)]; exact_mod_cast periodPos k)
    have h₁ := flag_bound (simulator (col i) % 2 ^ 43024 / 4 ≠ marking (col i))
    have h₂ : |if marking (col i) = 0 then (0 : ℚ) else flag (letter (col i) = 1)| ≤ 1 := by
      split_ifs
      · norm_num
      · exact flag_bound _
    have h₃ : |if marking (col i) = 0 then (0 : ℚ) else lineEntry k false row col i| ≤ 2 := by
      split_ifs
      · norm_num
      · exact line_bound _ _ _ _ _
    linarith

private theorem move_bound (row col : Word) (i j : Fin 4) (bit : Fin 2) :
    |moveEntry row col i j bit| ≤ 2 := by
  let a := (1 : ℚ) / 2 ^ bit.val
  have hp : 0 ≤ a := by dsimp [a]; positivity
  have ha : a ≤ 1 := (div_le_one (by positivity)).mpr (one_le_pow₀ (by norm_num))
  have ha' : |a| ≤ 1 := by simpa only [abs_of_nonneg hp] using ha
  have hs : |a ^ 2| ≤ 1 := by
    rw [abs_of_nonneg (sq_nonneg a)]
    exact pow_le_one₀ hp ha
  dsimp only [moveEntry]
  split_ifs
  · exact (abs_add_le _ _).trans ((add_le_add ((abs_delta _ _ _).trans hs)
      ((abs_delta _ _ _).trans (by simpa only [abs_neg] using ha'))).trans (by norm_num))
  · exact (abs_add_le _ _).trans ((add_le_add ((abs_delta _ _ _).trans (show |(1:ℚ)| ≤ 1 by norm_num))
      ((abs_delta _ _ _).trans (by simpa only [abs_neg] using ha'))).trans (by norm_num))
  · norm_num

private theorem mark_le (a : ℕ) (h : a < localDimension) : marking a ≤ 1 := by
  unfold marking
  have hdim : localDimension = 2 + 8 * simulatorDimension := rfl
  have hm : 0 < simulatorDimension := by unfold simulatorDimension; positivity
  have ht : (a - 2) / (4 * simulatorDimension) < 2 := by
    apply (Nat.div_lt_iff_lt_mul (by positivity)).mpr
    rw [hdim] at h
    omega
  omega

private theorem pair_bound (k : ℕ) (row col : Word) (i : Fin 3)
    (valid : ∀ j, col j < localDimension) : |pairEntry k row col i| ≤ (2 : ℚ)^22 := by
  let l : Fin 4 := i.castSucc
  let r : Fin 4 := i.succ
  let a := col l
  let b := col r
  have hstart : |(2 : ℚ)^20 * (1 - (marking b : ℚ))| ≤ (2 : ℚ)^20 := by
    have hm : (marking b : ℚ) ≤ 1 := by exact_mod_cast mark_le b (valid r)
    rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℚ) ≤ 2 ^ 20),
      abs_of_nonneg (sub_nonneg.mpr hm)]
    exact mul_le_of_le_one_right (by positivity) (by linarith)
  unfold pairEntry
  change |(deltaEntry row col
    ((if b < 2 then 0 else flag ((simulator b % 2 = 1) ≠ (a = 0)) +
        if a = 0 then (2 : ℚ)^20 * (1 - (marking b : ℚ)) else 0) +
     (if a < 2 then 0 else
      flag ((simulator a / 2 % 2 = 1) ≠ (b = 1)) + flag (b = 1 ∧ letter a = 0))) + _) / 3| ≤ _
  rw [abs_div, abs_of_nonneg (by norm_num : (0 : ℚ) ≤ 3)]
  apply (div_le_iff₀ (by norm_num)).mpr
  refine (abs_add_le _ _).trans (add_le_add ((abs_delta _ _ _).trans (abs_add_le _ _)) le_rfl) |>.trans ?_
  have h₁ : |if b < 2 then 0 else flag ((simulator b % 2 = 1) ≠ (a = 0)) +
        if a = 0 then (2 : ℚ)^20 * (1 - (marking b : ℚ)) else 0| ≤ 1 + 2 ^ 20 := by
    split_ifs
    · positivity
    · exact (abs_add_le _ _).trans (add_le_add (flag_bound _) hstart)
    · exact (abs_add_le _ _).trans (add_le_add (flag_bound _) (by norm_num))
  have h₂ : |if a < 2 then 0 else
      flag ((simulator a / 2 % 2 = 1) ≠ (b = 1)) + flag (b = 1 ∧ letter a = 0)| ≤ 2 := by
    split_ifs
    · norm_num
    · exact (abs_add_le _ _).trans ((add_le_add (flag_bound _) (flag_bound _)).trans (by norm_num))
  have h₃ : |if a < 2 ∨ b < 2 then 0 else
    if marking b ≠ 0 then
      deltaEntry row col (flag (letter a = 0) - tPrice k) + lineEntry k true row col l
    else deltaEntry row col (flag (¬((letter a = 0 ∧ letter b ≠ 1) ∨ (letter a ≠ 0 ∧ letter b = 1)))) +
      ∑ bit : Fin 2, moveEntry row col l r bit| ≤ 5 := by
    split_ifs
    · norm_num
    · refine (abs_add_le _ _).trans (add_le_add ((abs_delta _ _ _).trans
        ((abs_sub _ _).trans (add_le_add (flag_bound _) (t_bound _))))
        (line_bound _ _ _ _ _)) |>.trans (by norm_num)
    · refine (abs_add_le _ _).trans (add_le_add ((abs_delta _ _ _).trans (flag_bound _))
        (abs_sum_const _ _ (move_bound row col l r))) |>.trans (by norm_num)
  exact (add_le_add (add_le_add h₁ h₂) h₃).trans (by norm_num)

private theorem query_bound (row col : Word) (i u c : ℕ) (hu : u < 5) :
    |queryEntry row col i u c| ≤ 4 := by
  unfold queryEntry
  split
  · norm_num
  · dsimp only
    rw [abs_div, abs_of_nonneg (by positivity : (0 : ℚ) ≤ ↑(5 - u : ℕ))]
    apply (div_le_iff₀ (by exact_mod_cast (show 0 < 5 - u by omega))).mpr
    refine (abs_add_le _ _).trans (add_le_add (abs_delta _ _ _) le_rfl) |>.trans ?_
    have hd : (1 : ℚ) ≤ (↑(5 - u : ℕ) : ℚ) := by exact_mod_cast (show 1 ≤ 5 - u by omega)
    have hdiag (b : Bool) : |if b then (1 : ℚ) else 0| ≤ 1 := by cases b <;> norm_num
    have hoff (b : Bool) (Y : ℕ) : |(if b then
        ∑ x : Fin 2, ∑ y : Fin 2,
          let a := Y / 2 ^ (25 * 43024) % 2
          let b := Y / 2 ^ (25 * 43024 + 3) % 2
          let Z := Y ^^^ ((x.val ^^^ a) <<< (25 * 43024)) ^^^ ((y.val ^^^ b) <<< (25 * 43024 + 3))
          deltaEntry row (install col i u Z) (sign ((x.val * a + y.val * b) % 2 = 0) / 4)
      else deltaEntry row (install col i u Y) (-1 / 2))| ≤ 1 := by
      cases b
      · exact (abs_delta _ _ _).trans (by norm_num)
      · simp only [Bool.true_eq, ite_true]
        refine (abs_sum_const _ (1/2) fun x => ?_).trans (by simp)
        refine (abs_sum_const _ (1/4) fun y => ?_).trans (by norm_num)
        exact (abs_delta _ _ _).trans (by rw [abs_div, sign_bound]; norm_num)
    have hhop (b b' : Bool) (Y : ℕ) :
      |if b then deltaEntry row col (1/2) + (if b' then
        ∑ x : Fin 2, ∑ y : Fin 2,
          let a := Y / 2 ^ (25 * 43024) % 2
          let b := Y / 2 ^ (25 * 43024 + 3) % 2
          let Z := Y ^^^ ((x.val ^^^ a) <<< (25 * 43024)) ^^^ ((y.val ^^^ b) <<< (25 * 43024 + 3))
          deltaEntry row (install col i u Z) (sign ((x.val * a + y.val * b) % 2 = 0) / 4)
        else deltaEntry row (install col i u Y) (-1/2))
        else 0| ≤ 2 := by
      cases b
      · norm_num
      · simp only [Bool.true_eq, ite_true]
        exact (abs_add_le _ _).trans ((add_le_add ((abs_delta _ _ _).trans
          (show |(1:ℚ)/2| ≤ 1 by norm_num)) (hoff _ _)).trans (by norm_num))
    exact (add_le_add (hdiag _) (hhop _ _ _)).trans (by linarith)

theorem rawEntry_bound (k : ℕ) (row col : Word) (valid : ∀ j, col j < localDimension) :
    |rawEntry k row col| ≤ (2 : ℚ)^54 := by
  have hq := abs_sum_const (fun u : Fin 4 => ∑ i : Fin 4, ∑ c : Fin 7,
      queryEntry row col i (u.val + 1) c) 112 (fun u => by
    refine (abs_sum_const _ 28 (fun i => ?_)).trans (by norm_num)
    refine (abs_sum_const (α := Fin 7) _ 4 (fun c => query_bound row col i (u.val+1) c (by omega))).trans (by norm_num))
  have hs := abs_sum_const (α := Fin 4) _ 2 (unit_bound k row col)
  have hp := abs_sum_const (α := Fin 3) _ ((2:ℚ)^22) (fun i => pair_bound k row col i valid)
  unfold rawEntry
  refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
    (add_le_add ((abs_add_le _ _).trans (add_le_add (pad_bound row col) hq)) hs)) hp) |>.trans ?_
  norm_num

theorem scaledSeed_entry_norm (k : ℕ) (i j : BoxCfg localDimension 4 1) :
    ‖scaledSeed k i j‖ ≤ (2 : ℝ)^54 / scaleDen := by
  change ‖((rawEntry k (atSites i) (atSites j) / scaleDen : ℚ) : ℂ)‖ ≤ _
  rw [Complex.norm_ratCast]
  rw [Rat.cast_div, Rat.cast_natCast, abs_div, abs_of_nonneg (show (0:ℝ) ≤ (scaleDen : ℝ) from Nat.cast_nonneg _)]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg scaleDen)
  exact_mod_cast rawEntry_bound k (atSites i) (atSites j) (fun z => (j (fun _ => z)).isLt)

theorem norm_bound_from_entries (A : LocalTable localDimension)
    (entry : ∀ i j, ‖A i j‖ ≤ (2 : ℝ)^54 / scaleDen) : ‖A‖ ≤ 1/2 := by
  have h := norm_le_of_entries A _ entry
  refine h.trans ?_
  have hc : Fintype.card (BoxCfg localDimension 4 1) = localDimension ^ 4 := by
    simp [BoxCfg, Cell, Fintype.card_fun]
  rw [hc, scaleDen]
  push_cast
  have hq : 0 < (localDimension : ℝ) := by exact_mod_cast (show 0 < localDimension by unfold localDimension; positivity)
  apply le_of_eq
  field_simp
  ring

theorem scaledSeed_norm (k : ℕ) : ‖scaledSeed k‖ ≤ 1 / 2 :=
  norm_bound_from_entries (scaledSeed k) (scaledSeed_entry_norm k)

end ChainGap
