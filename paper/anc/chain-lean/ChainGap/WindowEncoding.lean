import ChainGap.Physical

namespace ChainGap

private def simulatorAt (w : Word) (i : ℕ) : ℕ :=
  if h : i < 4 then simulator (w ⟨i,h⟩) else 0

private theorem sum_forIn (xs : List ℕ) (f : ℕ → ℕ) (acc : ℕ) :
    (forIn xs acc (fun x n => pure (ForInStep.yield (n + f x))) : Id ℕ) =
      acc + (xs.map f).sum := by
  induction xs generalizing acc with
  | nil => rfl
  | cons x xs ih =>
    rw [List.forIn_cons]
    change (forIn xs (acc + f x) (fun x n => pure (ForInStep.yield (n + f x))) : Id ℕ) =
      acc + ((x :: xs).map f).sum
    rw [ih, List.map_cons, List.sum_cons, Nat.add_assoc]

private theorem pack_as_sum (w : Word) (i u : ℕ) :
    pack w i u = ((List.range u).map (fun j => simulatorAt w (i+j) * simulatorDimension ^ j)).sum := by
  let f := fun j => simulatorAt w (i+j) * simulatorDimension ^ j
  unfold pack
  change (forIn (List.range u) 0 (fun j n =>
    if h : i + j < 4 then pure (.yield (n + simulator (w ⟨i+j,h⟩) * 2 ^ (siteWidth * j)))
    else pure (.yield n)) : Id ℕ) = (List.map f (List.range u)).sum
  have he : (fun j n => if h : i + j < 4 then
      (pure (.yield (n + simulator (w ⟨i+j,h⟩) * 2 ^ (siteWidth*j))) : Id (ForInStep ℕ))
      else pure (.yield n)) = fun j n => pure (.yield (n + f j)) := by
    funext j n
    by_cases h : i + j < 4
    · rw [dite_eq_left h, show f j = simulator (w ⟨i+j,h⟩) * (2 ^ siteWidth) ^ j by
        simp only [f, simulatorAt, dite_eq_left h, simulatorDimension], pow_mul]
    · simp [h, f, simulatorAt]
  rw [he, sum_forIn, Nat.zero_add]

private def radix (B : ℕ) (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => f 0 + B * radix B (f ∘ Nat.succ) n

private theorem radix_as_sum (B : ℕ) (f : ℕ → ℕ) (u : ℕ) :
    radix B f u = ((List.range u).map (fun j => f j * B ^ j)).sum := by
  induction u generalizing f with
  | zero => rfl
  | succ u ih =>
    rw [radix, ih, List.range_succ_eq_map, List.map_cons, List.sum_cons, pow_zero, mul_one,
      List.map_map]
    congr 1
    change B * (((List.range u).map fun j => f (j+1) * B^j).sum) =
      ((List.range u).map fun j => f (j+1) * B^(j+1)).sum
    induction List.range u with
    | nil => simp
    | cons j js ih =>
      simp only [List.map_cons, List.sum_cons, Nat.mul_add, ih, pow_succ]
      congr 1
      ac_rfl

private theorem pack_radix (w : Word) (i u : ℕ) :
    pack w i u = radix simulatorDimension (fun j => simulatorAt w (i+j)) u := by
  rw [pack_as_sum, radix_as_sum]

private theorem radix_digit (B : ℕ) (f : ℕ → ℕ) (u j : ℕ)
    (h : j < u) (hp : 0 < B) (bound : ∀ k, f k < B) :
    radix B f u / B^j % B = f j := by
  induction u generalizing f j with
  | zero => omega
  | succ u ih =>
    cases j with
    | zero =>
      rw [radix, pow_zero, Nat.div_one, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (bound 0)]
    | succ j =>
      rw [radix, pow_succ', ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ hp,
        Nat.div_eq_of_lt (bound 0), Nat.zero_add]
      exact ih (f ∘ Nat.succ) j (by omega) (fun k => bound (k+1))

private theorem radix_lt (B : ℕ) (f : ℕ → ℕ) (u : ℕ)
    (bound : ∀ k, f k < B) : radix B f u < B^u := by
  induction u generalizing f with
  | zero => simp [radix]
  | succ u ih =>
    have hh := ih (f ∘ Nat.succ) fun k => bound (k+1)
    have hm : B * (radix B (f ∘ Nat.succ) u + 1) ≤ B * B^u :=
      Nat.mul_le_mul_left _ (by omega)
    rw [Nat.mul_add, Nat.mul_one] at hm
    rw [radix, pow_succ']
    have h := bound 0
    omega

private theorem simulatorDimension_pos : 0 < simulatorDimension := by
  unfold simulatorDimension
  positivity

private theorem simulatorAt_lt (w : Word) (i : ℕ) : simulatorAt w i < simulatorDimension := by
  unfold simulatorAt
  split
  · exact Nat.mod_lt _ simulatorDimension_pos
  · exact simulatorDimension_pos

theorem pack_lt (w : Word) (i u : ℕ) :
    pack w i u < simulatorDimension ^ u := by
  rw [pack_radix]
  exact radix_lt _ _ _ (fun _ => simulatorAt_lt _ _)

theorem pack_digit (w : Word) (i u j : ℕ) (hj : j < u) (hij : i+j < 4) :
    pack w i u / 2 ^ (siteWidth * j) % simulatorDimension = simulator (w ⟨i+j,hij⟩) := by
  rw [pack_radix, pow_mul]
  change radix simulatorDimension (fun j => simulatorAt w (i+j)) u /
      simulatorDimension ^ j % simulatorDimension = _
  rw [radix_digit _ _ _ _ hj simulatorDimension_pos (fun _ => simulatorAt_lt _ _)]
  simp only [simulatorAt, dite_eq_left hij]

private theorem radix_recover (B u Y : ℕ) (hp : 0 < B) (hY : Y < B^u) :
    radix B (fun j => Y / B^j % B) u = Y := by
  induction u generalizing Y with
  | zero =>
    simp only [pow_zero] at hY
    simp [radix, show Y = 0 by omega]
  | succ u ih =>
    have hq : Y / B < B^u := (Nat.div_lt_iff_lt_mul hp).mpr (by simpa only [pow_succ] using hY)
    have e : ((fun j => Y / B^j % B) ∘ Nat.succ) = fun j => (Y / B) / B^j % B := by
      funext j
      simp only [Function.comp_apply, Nat.div_div_eq_div_mul, pow_succ']
    rw [radix, e, ih _ hq, pow_zero, Nat.div_one, Nat.mod_add_div]

theorem pack_install (c : Word) (i u Y : ℕ) (hi : i + u ≤ 4)
    (hY : Y < simulatorDimension ^ u) :
    pack (install c i u Y) i u = Y := by
  refine Eq.trans ?_ (radix_recover _ _ _ simulatorDimension_pos hY)
  rw [pack_as_sum, radix_as_sum]
  apply congrArg List.sum
  apply List.map_congr_left
  intro j hj
  have hju := List.mem_range.mp hj
  have hij : i+j < 4 := by omega
  have hhere : i ≤ i+j ∧ i+j < i+u := by omega
  simp only [simulatorAt, dite_eq_left hij, install, ite_eq_left hhere, Nat.add_sub_cancel_left]
  change simulator (dataLabel (Y / 2 ^ (siteWidth * j) % simulatorDimension) _ _) *
      simulatorDimension ^ j = (Y / simulatorDimension ^ j % simulatorDimension) * simulatorDimension ^ j
  have hx (x m l : ℕ) (h : x < simulatorDimension) : simulator (dataLabel x m l) = x := by
    rw [simulator, dataLabel, Nat.add_assoc, Nat.add_sub_cancel_left,
      Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt h]
  have hbase : 2 ^ (siteWidth * j) = simulatorDimension ^ j := pow_mul _ _ _
  rw [hx _ _ _ (Nat.mod_lt _ simulatorDimension_pos), hbase]

end ChainGap
