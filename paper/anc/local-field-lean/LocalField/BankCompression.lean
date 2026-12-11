import LocalField.BankCounting

namespace LocalField
namespace Banks

private def nextIn (pc width k : ℕ) (finish : Target) : Target :=
  if k = width then finish else .row (pc + k)

private theorem walkChain {program : List MacroRow} {M : ℕ} (states : ℕ → UnitState) (n : ℕ)
    (step : ∀ k < n, Walk program M (states k) (states (k + 1))) :
    Walk program M (states 0) (states n) := by
  induction n with
  | zero => exact .refl
  | succ n ih => exact (ih fun k hk => step k (by omega)).trans (step n (by omega))

private theorem divideChain {program : List MacroRow} {M pc n d base : ℕ} {finish : Target}
    (rows : ∀ k < n, ∃ blocked, program[pc + k]? = some ⟨.div d, nextIn pc n (k + 1) finish, blocked⟩)
    (hn : 0 < n) (hd : 0 < d) (hb : 0 < base) (cap : base * d ^ n ≤ M) :
    Walk program M (entry (.row pc) (base * d ^ n) 0) (entry finish base 0) := by
  let st (k : ℕ) := entry (nextIn pc n k finish) (base * d ^ (n - k)) 0
  have run := walkChain st n (program := program) (M := M) fun k hk => by
    obtain ⟨blocked, row⟩ := rows k hk
    have bound : base * d ^ (n - k) ≤ M :=
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hd (Nat.sub_le _ _))).trans cap
    have step := walk_div row hd (by positivity) bound
    have splitPow : base * d ^ (n - k) = (base * d ^ (n - (k + 1))) * d := by
      rw [show n - k = n - (k + 1) + 1 by omega, pow_succ, Nat.mul_assoc]
    have divides : d ∣ base * d ^ (n - k) := by rw [splitPow]; exact dvd_mul_left _ _
    rw [ite_eq_left divides, splitPow, Nat.mul_div_cancel _ hd] at step
    simpa only [← splitPow, st, nextIn, ite_eq_right (Nat.ne_of_lt hk)] using step
  simpa [st, nextIn, Nat.ne_of_lt hn] using run

private theorem multiplyChain {program : List MacroRow} {M pc n d base : ℕ} {finish : Target}
    (rows : ∀ k < n, program[pc + k]? = some ⟨.mul d, nextIn pc n (k + 1) finish, .fault⟩)
    (hn : 0 < n) (hd : 0 < d) (hb : 0 < base) (cap : base * d ^ n ≤ M) :
    Walk program M (entry (.row pc) base 0) (entry finish (base * d ^ n) 0) := by
  let st (k : ℕ) := entry (nextIn pc n k finish) (base * d ^ k) 0
  have run := walkChain st n (program := program) (M := M) fun k hk => by
    have bound (r : ℕ) (hr : r ≤ n) : base * d ^ r ≤ M :=
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hd hr)).trans cap
    have step := walk_mul (a := base * d ^ k) (rows k hk) hd (by positivity) (bound k (by omega))
    have b' : base * d ^ k * d ≤ M := by rw [Nat.mul_assoc, ← pow_succ]; exact bound (k + 1) (by omega)
    rw [ite_eq_left b', Nat.mul_assoc, ← pow_succ] at step
    simpa only [st, nextIn, ite_eq_right (Nat.ne_of_lt hk)] using step
  simpa [st, nextIn, Nat.ne_of_lt hn] using run

abbrev binRows := emittedRouting .bin

set_option maxRecDepth 4000 in
private theorem binGroupDiv (k : ℕ) (hk : k < 16) :
    ∃ blocked, binRows[33 + k]? = some ⟨.div 11, nextIn 33 16 (k + 1) (.row 49), blocked⟩ := by
  interval_cases k <;> exact ⟨_, rfl⟩

set_option maxRecDepth 4000 in
private theorem binGroupMul (k : ℕ) (hk : k < 15) :
    binRows[51 + k]? = some ⟨.mul 11, nextIn 51 15 (k + 1) (.row 50), .fault⟩ := by
  interval_cases k <;> rfl

private theorem compressGroups (M a done left : ℕ)
    (positive : 0 < a) (primeTo : ¬ 11 ∣ a)
    (cap : a * 2 ^ done * (11 ^ 16) ^ left ≤ M) :
    Walk binRows M (entry (.row 33) (a * 2 ^ done * (11 ^ 16) ^ left) 0)
      (entry (.row 50) (a * 2 ^ (done + left)) 0) := by
  induction left generalizing done with
  | zero =>
    have hpr : (11 : ℕ).Prime := by decide
    have nd : ¬ 11 ∣ a * 2 ^ done := by
      intro h
      rcases hpr.dvd_mul.mp h with h | h
      · exact primeTo h
      · exact (by decide : ¬ 11 ∣ (2 : ℕ)) (hpr.dvd_of_dvd_pow h)
    have path := walk_div (program := binRows) (M := M) (a := a * 2 ^ done)
      (pc := 33) (d := 11) (y := .row 34) (n := .row 50) rfl
      (by decide) (by positivity) (by simpa only [pow_zero, Nat.mul_one] using cap)
    simpa only [pow_zero, Nat.mul_one, Nat.add_zero, ite_eq_right nd] using path
  | succ left ih =>
    let rest := a * 2 ^ done * (11 ^ 16) ^ left
    have splitPow : a * 2 ^ done * (11 ^ 16) ^ (left + 1) = rest * 11 ^ 16 := by
      rw [pow_succ, ← Nat.mul_assoc]
    have fit : rest * 11 ^ 16 ≤ M := splitPow ▸ cap
    have first := divideChain binGroupDiv (by decide) (by decide) (show 0 < rest from by
      unfold rest; positivity) fit
    have restFit : rest * 2 ≤ M :=
      (Nat.mul_le_mul_left _ (by decide : (2 : ℕ) ≤ 11 ^ 16)).trans fit
    have second := walk_mul (program := binRows) (M := M) (a := rest)
      (pc := 49) (d := 2) (y := .row 33) (n := .fault) rfl
      (by decide) (by unfold rest; positivity) (by omega)
    rw [ite_eq_left restFit] at second
    have he : rest * 2 = a * 2 ^ (done + 1) * (11 ^ 16) ^ left := by
      unfold rest
      rw [pow_succ (2 : ℕ) done]
      ac_rfl
    rw [he] at second restFit
    rw [splitPow, show done + (left + 1) = done + 1 + left by omega]
    exact (first.trans second).trans (ih (done + 1) restFit)

private theorem expandGroups (M a done left : ℕ)
    (positive : 0 < a) (notEven : ¬ 2 ∣ a)
    (finalFit : a * (11 ^ 15) ^ (done + left) ≤ M) :
    Walk binRows M (entry (.row 50) (a * (11 ^ 15) ^ done * 2 ^ left) 0)
      (entry (.row 66) (a * (11 ^ 15) ^ (done + left)) 0) := by
  have twoBound (n : ℕ) : (2 : ℕ)^n ≤ (11 ^ 15)^n :=
    Nat.pow_le_pow_left (by decide) _
  have currentFit : a * (11 ^ 15) ^ done * 2 ^ left ≤ M := by
    rw [pow_add, ← Nat.mul_assoc] at finalFit
    exact (Nat.mul_le_mul_left _ (twoBound left)).trans finalFit
  induction left generalizing done with
  | zero =>
    have nd : ¬ 2 ∣ a * (11 ^ 15) ^ done := by
      intro h
      rcases Nat.prime_two.dvd_mul.mp h with h | h
      · exact notEven h
      · exact (by decide : ¬ 2 ∣ (11 : ℕ)) (Nat.prime_two.dvd_of_dvd_pow (Nat.prime_two.dvd_of_dvd_pow h))
    have path := walk_div (program := binRows) (M := M) (a := a * (11 ^ 15) ^ done)
      (pc := 50) (d := 2) (y := .row 51) (n := .row 66) rfl
      (by decide) (by positivity) (by simpa only [Nat.add_zero] using finalFit)
    simpa only [pow_zero, Nat.mul_one, Nat.add_zero, ite_eq_right nd] using path
  | succ left ih =>
    let rest := a * (11 ^ 15) ^ done * 2 ^ left
    have input : a * (11 ^ 15) ^ done * 2 ^ (left + 1) = rest * 2 := by rw [pow_succ (2 : ℕ) left, ← Nat.mul_assoc]
    have first := walk_div (program := binRows) (M := M)
      (pc := 50) (d := 2) (y := .row 51) (n := .row 66) rfl
      (by decide) (show 0 < rest * 2 from by unfold rest; positivity) (input ▸ currentFit)
    rw [ite_eq_left (dvd_mul_left 2 rest), Nat.mul_div_cancel _ (by decide : 0 < 2)] at first
    have he : rest * 11 ^ 15 = a * (11 ^ 15) ^ (done + 1) * 2 ^ left := by
      unfold rest
      rw [pow_succ ((11 : ℕ) ^ 15) done]
      ac_rfl
    have want : a * (11 ^ 15) ^ (done + 1 + left) ≤ M := by
      rwa [show done + 1 + left = done + (left + 1) by omega]
    have fit : rest * 11 ^ 15 ≤ M := by
      rw [he]
      rw [pow_add, ← Nat.mul_assoc] at want
      exact (Nat.mul_le_mul_left _ (twoBound left)).trans want
    have second := multiplyChain binGroupMul (by decide) (by decide)
      (show 0 < rest from by unfold rest; positivity) fit
    rw [he] at second
    rw [input, show done + (left + 1) = done + 1 + left by omega]
    exact (first.trans second).trans (ih (done + 1) want (by rwa [← he]))

def binStart (u i : ℕ) : ℕ := (affine u * 11 ^ (15 * i) - 1) / 22

/-- At a positive input with exactly i groups of sixteen successful
multiplications, the emitted bin prefix computes the compressed scan start. -/
theorem bin_prefix (M u i : ℕ) (hu : 0 < u) (sat : Saturated 11 M (affine u) (16 * i)) :
    Walk binRows M (entry (.row 0) u 0) (entry (.row 68) (binStart u i) 0) := by
  let raw := affine u
  have rawPos : 0 < raw := by unfold raw affine; omega
  have cap : raw ≤ M := by simpa using (Nat.mul_le_mul_left raw
    (Nat.pow_le_pow_right (by decide : 0 < (11 : ℕ)) (Nat.zero_le (16 * i)))).trans sat.1
  have affinePath := walk_affine (program := binRows) (pc := 0) (out := .row 2)
    (M := M) rfl rfl hu cap
  have saturationRows (r : ℕ) (hr : r < 16) : binRows[2 + r]? =
      some ⟨.mul 11, .row (2 + (r + 1) % 16), .row (33 - r)⟩ := by
    interval_cases r <;> rfl
  have sPath := walk_saturate saturationRows (by decide) (by decide) rawPos sat
  have phase : 16 * i % 16 = 0 := Nat.mul_mod_right _ _
  rw [phase] at sPath
  have comp := compressGroups M raw 0 i rawPos (affine_prime_to_11 u) (by
    simpa only [pow_zero, Nat.mul_one, ← pow_mul] using sat.1)
  simp only [pow_zero, Nat.mul_one, Nat.zero_add, ← pow_mul] at comp
  have notEven : ¬ 2 ∣ raw := by unfold raw affine; omega
  have expCap : raw * (11 ^ 15) ^ (0 + i) ≤ M := by
    rw [Nat.zero_add, ← pow_mul]
    exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide : 0 < (11 : ℕ))
      (show 15 * i ≤ 16 * i by omega))).trans sat.1
  have exp := expandGroups M raw 0 i rawPos notEven expCap
  simp only [pow_zero, Nat.mul_one, Nat.zero_add, ← pow_mul] at exp
  let value := raw * 11 ^ (15 * i)
  have pos : 0 < value - 1 := by
    have low : raw ≤ value := by dsimp [value]; exact Nat.le_mul_of_pos_right _ (by positivity)
    unfold raw affine at low
    omega
  have down := walk_down (M := M) (a := value) (b := 0)
    (program := binRows) (pc := 66) (y := .row 67) (n := .fault) rfl
  rw [ite_eq_right (show value ≠ 0 by omega)] at down
  have floor := walk_floor (M := M) (a := value - 1)
    (program := binRows) (pc := 67) (d := 22) (y := .row 68) (n := .fault) rfl
    (by decide) pos (by
      have h : value ≤ M := by simpa only [Nat.zero_add, ← pow_mul] using expCap
      omega)
  exact (((affinePath.trans sPath).trans comp).trans exp).trans (down.trans floor)

def scanParity (M u : ℕ) : ℕ := saturationExponent 11 M (affine u) % 2

theorem scanStep (M u : ℕ) (hu : 0 < u) (fit : affine (u + 1) ≤ M) :
    Walk binRows M (entry (.row 68) u 0)
      (if scanParity M u = scanParity M (u + 1) then entry (.row 68) (u + 1) 0 else entry .yes u 0) := by
  have f0 : affine u ≤ M := by unfold affine at *; omega
  have room : u < M := by unfold affine at fit; omega
  have first := countTest_realizes binFirstCountLayout (M := M) (by decide) hu f0
  simp only [Nat.div_one, ← scanParity.eq_def] at first
  by_cases h0 : scanParity M u = 0
  · rw [ite_eq_left h0] at first
    have up := walk_up (M := M) (a := u) (b := 0)
      (program := binRows) (pc := 78) (y := .row 79) (n := .fault) rfl
    rw [ite_eq_left room] at up
    have next := countTest_realizes binEvenCountLayout (M := M) (by decide) (Nat.succ_pos u) fit
    simp only [Nat.div_one, ← scanParity.eq_def] at next
    by_cases h1 : scanParity M (u + 1) = 0
    · rw [ite_eq_left h1] at next
      rw [ite_eq_left (h0.trans h1.symm)]
      exact (first.trans up).trans next
    · rw [ite_eq_right h1] at next
      rw [ite_eq_right (by rwa [h0, eq_comm])]
      have down := walk_down (M := M) (a := u + 1) (b := 0)
        (program := binRows) (pc := 100) (y := .yes) (n := .fault) rfl
      rw [ite_eq_right (Nat.succ_ne_zero u), Nat.add_sub_cancel] at down
      exact ((first.trans up).trans next).trans down
  · rw [ite_eq_right h0] at first
    have up := walk_up (M := M) (a := u) (b := 0)
      (program := binRows) (pc := 89) (y := .row 90) (n := .fault) rfl
    rw [ite_eq_left room] at up
    have next := countTest_realizes binOddCountLayout (M := M) (by decide) (Nat.succ_pos u) fit
    simp only [Nat.div_one, ← scanParity.eq_def] at next
    by_cases h1 : scanParity M (u + 1) = 0
    · rw [ite_eq_left h1] at next
      rw [ite_eq_right (by rwa [h1])]
      have down := walk_down (M := M) (a := u + 1) (b := 0)
        (program := binRows) (pc := 100) (y := .yes) (n := .fault) rfl
      rw [ite_eq_right (Nat.succ_ne_zero u), Nat.add_sub_cancel] at down
      exact ((first.trans up).trans next).trans down
    · have hEq : scanParity M u = scanParity M (u + 1) := by
        have l : scanParity M u < 2 := Nat.mod_lt _ (by decide)
        have r : scanParity M (u + 1) < 2 := Nat.mod_lt _ (by decide)
        omega
      rw [ite_eq_right h1] at next
      rw [ite_eq_left hEq]
      exact (first.trans up).trans next

/-- The emitted scan returns the first changed parity, provided its last
right-neighbour call fits. Every skipped call restores its scan argument. -/
theorem scan_first_change (M u target : ℕ)
    (hu : 0 < u) (lower : u ≤ target) (fit : affine (target + 1) ≤ M)
    (skip : ∀ j, u ≤ j → j < target → scanParity M j = scanParity M (j + 1))
    (hit : scanParity M target ≠ scanParity M (target + 1)) :
    Walk binRows M (entry (.row 68) u 0) (entry .yes target 0) := by
  have cap : affine (u + 1) ≤ M := by unfold affine at *; omega
  have step := scanStep M u hu cap
  by_cases atHit : u = target
  · subst u
    simpa only [ite_eq_right hit] using step
  · rw [ite_eq_left (skip u le_rfl (by omega))] at step
    exact step.trans (scan_first_change M (u + 1) target (by omega) (by omega) fit
      (fun j hj lt => skip j (by omega) lt) hit)
termination_by target - u
decreasing_by omega

end Banks
end LocalField

