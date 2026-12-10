import RobustGap.Membership

/-!
# C3a: the exact strict-membership test and its computability (Section 9.1)

For `r = num/den > 0` and canonical coordinates `(N, rows)`, `N > 0`, put `s = den·N`. The
matrices `s(2rI ± D)` on the enumerated basis have Gaussian-integer entries (`gent`). `memTest`
computes every leading principal minor of both matrices exactly, by the Leibniz formula over the
fixed list of permutations of `Fin k` (`permData k`), in Gaussian integers written as differences
of naturals (`GZ`), and accepts when every minor is a positive real.

* `memTest_primrec`: for fixed `r` and `Dm`, `memTest` is primitive recursive in `(N, rows)`;
* `memTest_iff`: `memTest = true` iff every leading principal minor of `2rI ± D` is positive;
* `strictMembershipDecidable_proof`: with `strictMembershipByMinors_proof`, `memTest` decides
  `‖D‖ < 2r`.
-/

open scoped Matrix.Norms.L2Operator ComplexOrder
open Matrix

namespace RobustGap

/-! ## Gaussian integers as differences of naturals -/

/-- `(a, a', b, b')` stands for the Gaussian integer `(a - a') + i (b - b')`. -/
abbrev GZ := ℕ × ℕ × ℕ × ℕ

/-- The value of a `GZ` in `ℂ`. -/
noncomputable def gval (g : GZ) : ℂ := ⟨(g.1 : ℝ) - g.2.1, (g.2.2.1 : ℝ) - g.2.2.2⟩

/-- `0`. -/
def gzero : GZ := (0, 0, 0, 0)

/-- `1`. -/
def gone : GZ := (1, 0, 0, 0)

/-- Addition. -/
def gadd (g h : GZ) : GZ := (g.1 + h.1, g.2.1 + h.2.1, g.2.2.1 + h.2.2.1, g.2.2.2 + h.2.2.2)

/-- Negation. -/
def gneg (g : GZ) : GZ := (g.2.1, g.1, g.2.2.2, g.2.2.1)

/-- Multiplication by a natural number. -/
def gscale (c : ℕ) (g : GZ) : GZ := (c * g.1, c * g.2.1, c * g.2.2.1, c * g.2.2.2)

/-- Multiplication: `((a - a') + i(b - b'))((c - c') + i(d - d'))`. -/
def gmul (g h : GZ) : GZ :=
  (g.1 * h.1 + g.2.1 * h.2.1 + g.2.2.1 * h.2.2.2 + g.2.2.2 * h.2.2.1,
   g.1 * h.2.1 + g.2.1 * h.1 + g.2.2.1 * h.2.2.1 + g.2.2.2 * h.2.2.2,
   g.1 * h.2.2.1 + g.2.1 * h.2.2.2 + g.2.2.1 * h.1 + g.2.2.2 * h.2.1,
   g.1 * h.2.2.2 + g.2.1 * h.2.2.1 + g.2.2.1 * h.2.1 + g.2.2.2 * h.1)

/-- The exact test "is a positive real number". -/
def gpos (g : GZ) : Bool := decide (g.2.1 < g.1) && decide (g.2.2.1 = g.2.2.2)

@[simp] theorem gval_zero : gval gzero = 0 := by apply Complex.ext <;> simp [gval, gzero]

@[simp] theorem gval_one : gval gone = 1 := by apply Complex.ext <;> simp [gval, gone]

@[simp] theorem gval_add (g h : GZ) : gval (gadd g h) = gval g + gval h := by
  apply Complex.ext <;> simp [gval, gadd] <;> ring

@[simp] theorem gval_neg (g : GZ) : gval (gneg g) = -gval g := by
  apply Complex.ext <;> simp [gval, gneg]

@[simp] theorem gval_scale (c : ℕ) (g : GZ) : gval (gscale c g) = (c : ℂ) * gval g := by
  apply Complex.ext <;> simp [gval, gscale] <;> ring

@[simp] theorem gval_mul (g h : GZ) : gval (gmul g h) = gval g * gval h := by
  apply Complex.ext <;> simp [gval, gmul] <;> ring

theorem gval_nat (n : ℕ) : gval (n, 0, 0, 0) = (n : ℂ) := by
  apply Complex.ext <;> simp [gval]

theorem gpos_iff (g : GZ) : gpos g = true ↔ 0 < gval g := by
  rw [Complex.lt_def]
  simp only [gpos, gval, Bool.and_eq_true, decide_eq_true_eq, Complex.zero_re, Complex.zero_im]
  constructor
  · rintro ⟨h1, h2⟩
    have h1' : (g.2.1 : ℝ) < g.1 := by exact_mod_cast h1
    refine ⟨by linarith, ?_⟩
    rw [h2]; ring
  · rintro ⟨h1, h2⟩
    have h1' : (g.2.1 : ℝ) < g.1 := by linarith
    have h2' : (g.2.2.1 : ℝ) = g.2.2.2 := by linarith
    exact ⟨by exact_mod_cast h1', by exact_mod_cast h2'⟩

/-! ## The integer-scaled entries -/

/-- The canonical coordinate pair at row `i`, column `j` (default `(N, N)`, the value `0`). -/
def coordAt (N : ℕ) (rows : List (List (ℕ × ℕ))) (i j : ℕ) : ℕ × ℕ := (rows.getD i []).getD j (N, N)

/-- `N` times the entry `(i, j)` of `ratMat`, as a Gaussian integer. -/
def xent (N : ℕ) (rows : List (List (ℕ × ℕ))) (i j : ℕ) : GZ :=
  bif decide (i < j) then ((coordAt N rows i j).1, N, (coordAt N rows i j).2, N)
  else bif decide (i = j) then ((coordAt N rows i i).1, N, 0, 0)
  else ((coordAt N rows j i).1, N, N, (coordAt N rows j i).2)

/-- Entry `(i, j)` of `den·N·(2r·1 + D)` (`σ = true`) or of `den·N·(2r·1 - D)` (`σ = false`), for
`r = num/den`, as a Gaussian integer. -/
def gent (num den N : ℕ) (rows : List (List (ℕ × ℕ))) (σ : Bool) (i j : ℕ) : GZ :=
  gadd (bif decide (i = j) then (2 * num * N, 0, 0, 0) else gzero)
    (gscale den (bif σ then xent N rows i j else gneg (xent N rows i j)))

theorem gval_xent {Dm N : ℕ} (hN : 0 < N) (rows : List (List (ℕ × ℕ))) (i j : Fin Dm) :
    gval (xent N rows i j) = (N : ℂ) * ratEntry N rows i j := by
  have hN' : (N : ℝ) ≠ 0 := by positivity
  unfold xent ratEntry
  rcases lt_trichotomy i j with h | h | h
  · have h' : (i : ℕ) < j := h
    rw [ite_eq_left h]
    simp only [h', decide_true, Bool.cond_true]
    apply Complex.ext <;> simp [gval, coordVal, coordAt] <;> field_simp
  · subst h
    rw [ite_eq_right (lt_irrefl _), ite_eq_left rfl]
    simp only [lt_irrefl, decide_false, Bool.cond_false, decide_true, Bool.cond_true]
    apply Complex.ext
    · simp [gval, coordAt]; field_simp
    · simp [gval, coordAt]
  · have h' : ¬ (i : ℕ) < j := not_lt.mpr (le_of_lt h)
    have h'' : (i : ℕ) ≠ j := fun hh => (ne_of_gt h) (Fin.ext hh)
    rw [ite_eq_right (not_lt.mpr h.le), ite_eq_right (ne_of_gt h)]
    simp only [h', h'', decide_false, Bool.cond_false]
    apply Complex.ext
    · simp [gval, coordVal, coordAt]; field_simp
    · simp [gval, coordVal, coordAt]; field_simp; ring

/-- The shift `2r·1 + c·D` on the enumerated basis (`c = ±1`). -/
noncomputable def shiftMat (r : ℚ) (Dm N : ℕ) (rows : List (List (ℕ × ℕ))) (σ : Bool) :
    Matrix (Fin Dm) (Fin Dm) ℂ :=
  (((2 * (r : ℝ) : ℝ) : ℂ)) • (1 : Matrix (Fin Dm) (Fin Dm) ℂ) +
    (((bif σ then 1 else -1 : ℝ)) : ℂ) • ratMat Dm N rows

theorem shiftMat_true (r : ℚ) (Dm N : ℕ) (rows : List (List (ℕ × ℕ))) :
    shiftMat r Dm N rows true =
      (((2 * (r : ℝ) : ℝ) : ℂ)) • (1 : Matrix (Fin Dm) (Fin Dm) ℂ) + ratMat Dm N rows := by
  simp [shiftMat]

theorem shiftMat_false (r : ℚ) (Dm N : ℕ) (rows : List (List (ℕ × ℕ))) :
    shiftMat r Dm N rows false =
      (((2 * (r : ℝ) : ℝ) : ℂ)) • (1 : Matrix (Fin Dm) (Fin Dm) ℂ) - ratMat Dm N rows := by
  simp [shiftMat, sub_eq_add_neg]

theorem num_toNat_cast {r : ℚ} (hr : 0 < r) : ((r.num.toNat : ℕ) : ℂ) = (r.num : ℂ) := by
  have h : (0 : ℤ) ≤ r.num := (Rat.num_pos.mpr hr).le
  have h2 : ((r.num.toNat : ℕ) : ℤ) = r.num := Int.toNat_of_nonneg h
  exact_mod_cast congrArg (fun z : ℤ => (z : ℂ)) h2

theorem gval_gent {r : ℚ} (hr : 0 < r) {Dm N : ℕ} (hN : 0 < N) (rows : List (List (ℕ × ℕ)))
    (σ : Bool) (i j : Fin Dm) :
    gval (gent r.num.toNat r.den N rows σ i j) =
      ((r.den * N : ℕ) : ℂ) * shiftMat r Dm N rows σ i j := by
  have hq : (r : ℂ) * (r.den : ℂ) = (r.num : ℂ) := by exact_mod_cast Rat.mul_den_eq_num r
  have hkey : ((2 * r.num.toNat * N : ℕ) : ℂ) = ((r.den * N : ℕ) : ℂ) * (((2 * (r : ℝ) : ℝ)) : ℂ) := by
    push_cast
    rw [num_toNat_cast hr, ← hq]
    ring
  by_cases hij : i = j
  · subst hij
    have hx := gval_xent hN rows i i
    have hd : decide ((i : ℕ) = (i : ℕ)) = true := decide_eq_true rfl
    unfold gent shiftMat
    rw [hd, Bool.cond_true, gval_add, gval_nat, gval_scale]
    simp only [Matrix.add_apply, Matrix.smul_apply, one_apply_eq, ratMat, of_apply, smul_eq_mul]
    rw [hkey]
    cases σ
    · simp only [Bool.cond_false, gval_neg, hx]; push_cast; ring
    · simp only [Bool.cond_true, hx]; push_cast; ring
  · have hx := gval_xent hN rows i j
    have hd : decide ((i : ℕ) = (j : ℕ)) = false := decide_eq_false fun h => hij (Fin.ext h)
    unfold gent shiftMat
    rw [hd, Bool.cond_false, gval_add, gval_zero, gval_scale]
    simp only [Matrix.add_apply, Matrix.smul_apply, one_apply_ne hij, ratMat, of_apply, smul_eq_mul]
    cases σ
    · simp only [Bool.cond_false, gval_neg, hx]; push_cast; ring
    · simp only [Bool.cond_true, hx]; push_cast; ring

/-! ## Exact determinants by the Leibniz formula -/

/-- The permutations of `Fin k` as data: `(sign σ = 1, [(σ i, i) | i < k])`. -/
noncomputable def permData (k : ℕ) : List (Bool × List (ℕ × ℕ)) :=
  (Finset.univ : Finset (Equiv.Perm (Fin k))).toList.map fun σ : Equiv.Perm (Fin k) =>
    (decide (Equiv.Perm.sign σ = 1), List.ofFn fun i : Fin k => ((σ i : ℕ), (i : ℕ)))

/-- `∏ (a, b) ∈ l, f (a, b)` in `GZ`. -/
def gprod (f : ℕ × ℕ → GZ) (l : List (ℕ × ℕ)) : GZ :=
  l.foldl (fun acc ab => gmul acc (f ab)) gone

/-- `∑ (s, l) ∈ P, ±∏ (a, b) ∈ l, f (a, b)` in `GZ`: the Leibniz sum. -/
def gdet (f : ℕ × ℕ → GZ) (P : List (Bool × List (ℕ × ℕ))) : GZ :=
  P.foldl (fun acc sp => gadd acc (bif sp.1 then gprod f sp.2 else gneg (gprod f sp.2))) gzero

theorem gval_foldl_mul (f : ℕ × ℕ → GZ) : ∀ (l : List (ℕ × ℕ)) (acc : GZ),
    gval (l.foldl (fun acc ab => gmul acc (f ab)) acc) =
      gval acc * (l.map fun ab => gval (f ab)).prod
  | [], acc => by simp
  | ab :: l, acc => by
    rw [List.foldl_cons, gval_foldl_mul f l, gval_mul, List.map_cons, List.prod_cons, mul_assoc]

theorem gval_gprod (f : ℕ × ℕ → GZ) (l : List (ℕ × ℕ)) :
    gval (gprod f l) = (l.map fun ab => gval (f ab)).prod := by
  rw [gprod, gval_foldl_mul, gval_one, one_mul]

theorem gval_foldl_add (f : ℕ × ℕ → GZ) : ∀ (P : List (Bool × List (ℕ × ℕ))) (acc : GZ),
    gval (P.foldl (fun acc sp => gadd acc (bif sp.1 then gprod f sp.2 else gneg (gprod f sp.2)))
      acc) = gval acc + (P.map fun sp => (bif sp.1 then 1 else -1 : ℂ) * gval (gprod f sp.2)).sum
  | [], acc => by simp
  | ⟨s, l⟩ :: P, acc => by
    rw [List.foldl_cons, gval_foldl_add f P, List.map_cons, List.sum_cons, gval_add, add_assoc]
    cases s <;> simp

theorem gval_gdet_permData (k : ℕ) (f : ℕ × ℕ → GZ) :
    gval (gdet f (permData k)) = (Matrix.of fun a b : Fin k => gval (f ((a : ℕ), (b : ℕ)))).det := by
  rw [det_apply', gdet, gval_foldl_add, gval_zero, zero_add, permData, List.map_map,
    Finset.sum_map_toList]
  refine Finset.sum_congr rfl fun σ _ => ?_
  simp only [Function.comp_apply, gval_gprod, List.map_ofFn, List.prod_ofFn, of_apply]
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> rw [h]
  · simp
  · simp [show (-1 : ℤˣ) ≠ 1 by decide]

/-! ## The test -/

/-- The permutation data for the leading minors of size `0, 1, …, Dm`. -/
noncomputable def minorData (Dm : ℕ) : List (List (Bool × List (ℕ × ℕ))) :=
  (List.range (Dm + 1)).map permData

/-- **The exact strict-membership test**: every leading principal minor of
`den·N·(2rI + D)` and of `den·N·(2rI - D)` is a positive real (computed exactly). -/
noncomputable def memTest (r : ℚ) (Dm N : ℕ) (rows : List (List (ℕ × ℕ))) : Bool :=
  (minorData Dm).foldl (fun acc P =>
    acc && (gpos (gdet (fun ab => gent r.num.toNat r.den N rows true ab.1 ab.2) P) &&
      gpos (gdet (fun ab => gent r.num.toNat r.den N rows false ab.1 ab.2) P))) true

theorem foldl_and_true {β : Type} (p : β → Bool) : ∀ (l : List β) (b : Bool),
    l.foldl (fun acc x => acc && p x) b = true ↔ b = true ∧ ∀ x ∈ l, p x = true
  | [], b => by simp
  | x :: l, b => by
    rw [List.foldl_cons, foldl_and_true p l]
    simp only [Bool.and_eq_true, List.mem_cons, forall_eq_or_imp]
    tauto

theorem pos_ofReal_mul_iff {c : ℝ} (hc : 0 < c) (z : ℂ) : 0 < (c : ℂ) * z ↔ 0 < z := by
  rw [Complex.lt_def, Complex.lt_def]
  simp only [Complex.zero_re, Complex.zero_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero, add_zero]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨pos_of_mul_pos_right h1 hc.le, by
      rcases mul_eq_zero.mp h2.symm with h | h
      · exact absurd h hc.ne'
      · exact h.symm⟩
  · rintro ⟨h1, h2⟩
    exact ⟨mul_pos hc h1, by rw [← h2, mul_zero]⟩

theorem minor_gent {r : ℚ} (hr : 0 < r) {Dm N : ℕ} (hN : 0 < N) (rows : List (List (ℕ × ℕ)))
    (σ : Bool) {k : ℕ} (hk : k ≤ Dm) :
    gpos (gdet (fun ab => gent r.num.toNat r.den N rows σ ab.1 ab.2) (permData k)) = true ↔
      0 < ((shiftMat r Dm N rows σ).submatrix (Fin.castLE hk) (Fin.castLE hk)).det := by
  rw [gpos_iff, gval_gdet_permData]
  have hM : (Matrix.of fun a b : Fin k =>
      gval (gent r.num.toNat r.den N rows σ ((a : ℕ), (b : ℕ)).1 ((a : ℕ), (b : ℕ)).2)) =
      ((r.den * N : ℕ) : ℂ) • (shiftMat r Dm N rows σ).submatrix (Fin.castLE hk) (Fin.castLE hk) := by
    ext a b
    have := gval_gent hr hN rows σ (Fin.castLE hk a) (Fin.castLE hk b)
    simp only [Fin.val_castLE] at this
    simp only [of_apply, this, Matrix.smul_apply, submatrix_apply, smul_eq_mul]
  rw [hM, det_smul, Fintype.card_fin]
  have hc : (0 : ℝ) < ((r.den * N : ℕ) : ℝ) ^ k := by
    have : (0 : ℝ) < ((r.den * N : ℕ) : ℝ) := by
      have := Nat.mul_pos r.den_pos hN
      exact_mod_cast this
    positivity
  have hcast : ((r.den * N : ℕ) : ℂ) ^ k = ((((r.den * N : ℕ) : ℝ) ^ k : ℝ) : ℂ) := by push_cast; rfl
  rw [hcast, pos_ofReal_mul_iff hc]

/-- **Correctness of the exact test**: `memTest` accepts exactly when every leading principal minor
of `2rI - D` and of `2rI + D` is positive. -/
theorem memTest_iff {r : ℚ} (hr : 0 < r) {Dm N : ℕ} (hN : 0 < N) (rows : List (List (ℕ × ℕ))) :
    memTest r Dm N rows = true ↔ ∀ (k : ℕ) (hk : k ≤ Dm),
      0 < ((((2 * (r : ℝ) : ℝ) : ℂ) • (1 : Matrix (Fin Dm) (Fin Dm) ℂ) - ratMat Dm N rows).submatrix
          (Fin.castLE hk) (Fin.castLE hk)).det ∧
        0 < ((((2 * (r : ℝ) : ℝ) : ℂ) • (1 : Matrix (Fin Dm) (Fin Dm) ℂ) + ratMat Dm N rows).submatrix
          (Fin.castLE hk) (Fin.castLE hk)).det := by
  rw [memTest, foldl_and_true]
  simp only [true_and, minorData, List.mem_map, List.mem_range, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂, Bool.and_eq_true]
  constructor
  · intro h k hk
    obtain ⟨h1, h2⟩ := h k (Nat.lt_succ_of_le hk)
    rw [minor_gent hr hN rows true hk, shiftMat_true] at h1
    rw [minor_gent hr hN rows false hk, shiftMat_false] at h2
    exact ⟨h2, h1⟩
  · intro h k hk
    have hk' : k ≤ Dm := Nat.le_of_lt_succ hk
    rw [minor_gent hr hN rows true hk', shiftMat_true, minor_gent hr hN rows false hk',
      shiftMat_false]
    exact ⟨(h k hk').2, (h k hk').1⟩

/-! ## Primitive recursiveness of the test -/

section Primrec

theorem primrec_gz0 : Primrec fun g : GZ => g.1 := Primrec.fst
theorem primrec_gz1 : Primrec fun g : GZ => g.2.1 := Primrec.fst.comp Primrec.snd
theorem primrec_gz2 : Primrec fun g : GZ => g.2.2.1 := Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
theorem primrec_gz3 : Primrec fun g : GZ => g.2.2.2 := Primrec.snd.comp (Primrec.snd.comp Primrec.snd)

theorem primrec_nadd {α : Type} [Primcodable α] {f g : α → ℕ} (hf : Primrec f) (hg : Primrec g) :
    Primrec fun a => f a + g a := Primrec.nat_add.comp hf hg

theorem primrec_nmul {α : Type} [Primcodable α] {f g : α → ℕ} (hf : Primrec f) (hg : Primrec g) :
    Primrec fun a => f a * g a := Primrec.nat_mul.comp hf hg

theorem primrec_gadd : Primrec₂ gadd := by
  have a0 := primrec_gz0.comp (Primrec.fst (α := GZ) (β := GZ))
  have a1 := primrec_gz1.comp (Primrec.fst (α := GZ) (β := GZ))
  have a2 := primrec_gz2.comp (Primrec.fst (α := GZ) (β := GZ))
  have a3 := primrec_gz3.comp (Primrec.fst (α := GZ) (β := GZ))
  have b0 := primrec_gz0.comp (Primrec.snd (α := GZ) (β := GZ))
  have b1 := primrec_gz1.comp (Primrec.snd (α := GZ) (β := GZ))
  have b2 := primrec_gz2.comp (Primrec.snd (α := GZ) (β := GZ))
  have b3 := primrec_gz3.comp (Primrec.snd (α := GZ) (β := GZ))
  exact ((primrec_nadd a0 b0).pair ((primrec_nadd a1 b1).pair ((primrec_nadd a2 b2).pair
    (primrec_nadd a3 b3)))).of_eq fun _ => rfl

theorem primrec_gmul : Primrec₂ gmul := by
  have a0 := primrec_gz0.comp (Primrec.fst (α := GZ) (β := GZ))
  have a1 := primrec_gz1.comp (Primrec.fst (α := GZ) (β := GZ))
  have a2 := primrec_gz2.comp (Primrec.fst (α := GZ) (β := GZ))
  have a3 := primrec_gz3.comp (Primrec.fst (α := GZ) (β := GZ))
  have b0 := primrec_gz0.comp (Primrec.snd (α := GZ) (β := GZ))
  have b1 := primrec_gz1.comp (Primrec.snd (α := GZ) (β := GZ))
  have b2 := primrec_gz2.comp (Primrec.snd (α := GZ) (β := GZ))
  have b3 := primrec_gz3.comp (Primrec.snd (α := GZ) (β := GZ))
  have c0 := primrec_nadd (primrec_nadd (primrec_nadd (primrec_nmul a0 b0) (primrec_nmul a1 b1))
    (primrec_nmul a2 b3)) (primrec_nmul a3 b2)
  have c1 := primrec_nadd (primrec_nadd (primrec_nadd (primrec_nmul a0 b1) (primrec_nmul a1 b0))
    (primrec_nmul a2 b2)) (primrec_nmul a3 b3)
  have c2 := primrec_nadd (primrec_nadd (primrec_nadd (primrec_nmul a0 b2) (primrec_nmul a1 b3))
    (primrec_nmul a2 b0)) (primrec_nmul a3 b1)
  have c3 := primrec_nadd (primrec_nadd (primrec_nadd (primrec_nmul a0 b3) (primrec_nmul a1 b2))
    (primrec_nmul a2 b1)) (primrec_nmul a3 b0)
  exact (c0.pair (c1.pair (c2.pair c3))).of_eq fun _ => rfl

theorem primrec_gneg : Primrec gneg :=
  (primrec_gz1.pair (primrec_gz0.pair (primrec_gz3.pair primrec_gz2))).of_eq fun _ => rfl

theorem primrec_gscale : Primrec₂ gscale := by
  have c := Primrec.fst (α := ℕ) (β := GZ)
  exact ((primrec_nmul c (primrec_gz0.comp Primrec.snd)).pair
    ((primrec_nmul c (primrec_gz1.comp Primrec.snd)).pair
    ((primrec_nmul c (primrec_gz2.comp Primrec.snd)).pair
    (primrec_nmul c (primrec_gz3.comp Primrec.snd))))).of_eq fun _ => rfl

theorem primrec_gpos : Primrec gpos := by
  have hlt : Primrec fun q : ℕ × ℕ => decide (q.1 < q.2) :=
    primrecRel_iff_primrec_decide.mp Primrec.nat_lt
  have heq : Primrec fun q : ℕ × ℕ => decide (q.1 = q.2) :=
    primrecRel_iff_primrec_decide.mp Primrec.eq
  exact (Primrec.and.comp (hlt.comp (primrec_gz1.pair primrec_gz0))
    (heq.comp (primrec_gz2.pair primrec_gz3))).of_eq fun _ => rfl

/-- Inputs `((N, rows), (i, j))`. -/
abbrev CIn := (ℕ × List (List (ℕ × ℕ))) × (ℕ × ℕ)

theorem primrec_coordAt : Primrec fun y : CIn => coordAt y.1.1 y.1.2 y.2.1 y.2.2 := by
  have hrow : Primrec fun y : CIn => y.1.2.getD y.2.1 [] :=
    (Primrec.list_getD []).comp (Primrec.snd.comp Primrec.fst) (Primrec.fst.comp Primrec.snd)
  have h := Primrec.option_getD.comp
    (Primrec.list_getElem?.comp hrow (Primrec.snd.comp Primrec.snd))
    ((Primrec.fst.comp Primrec.fst).pair (Primrec.fst.comp Primrec.fst))
  exact h.of_eq fun y => by simp [coordAt, List.getD_eq_getElem?_getD]

theorem primrec_xent : Primrec fun y : CIn => xent y.1.1 y.1.2 y.2.1 y.2.2 := by
  have hlt : Primrec fun q : ℕ × ℕ => decide (q.1 < q.2) :=
    primrecRel_iff_primrec_decide.mp Primrec.nat_lt
  have heq : Primrec fun q : ℕ × ℕ => decide (q.1 = q.2) :=
    primrecRel_iff_primrec_decide.mp Primrec.eq
  have hN : Primrec fun y : CIn => y.1.1 := Primrec.fst.comp Primrec.fst
  have hi : Primrec fun y : CIn => y.2.1 := Primrec.fst.comp Primrec.snd
  have hj : Primrec fun y : CIn => y.2.2 := Primrec.snd.comp Primrec.snd
  have hij := primrec_coordAt
  have hii : Primrec fun y : CIn => coordAt y.1.1 y.1.2 y.2.1 y.2.1 :=
    primrec_coordAt.comp (Primrec.fst.pair (hi.pair hi))
  have hji : Primrec fun y : CIn => coordAt y.1.1 y.1.2 y.2.2 y.2.1 :=
    primrec_coordAt.comp (Primrec.fst.pair (hj.pair hi))
  have b1 : Primrec fun y : CIn =>
      ((coordAt y.1.1 y.1.2 y.2.1 y.2.2).1, y.1.1, (coordAt y.1.1 y.1.2 y.2.1 y.2.2).2, y.1.1) :=
    (Primrec.fst.comp hij).pair (hN.pair ((Primrec.snd.comp hij).pair hN))
  have b2 : Primrec fun y : CIn => ((coordAt y.1.1 y.1.2 y.2.1 y.2.1).1, y.1.1, 0, 0) :=
    (Primrec.fst.comp hii).pair (hN.pair ((Primrec.const 0).pair (Primrec.const 0)))
  have b3 : Primrec fun y : CIn =>
      ((coordAt y.1.1 y.1.2 y.2.2 y.2.1).1, y.1.1, y.1.1, (coordAt y.1.1 y.1.2 y.2.2 y.2.1).2) :=
    (Primrec.fst.comp hji).pair (hN.pair (hN.pair (Primrec.snd.comp hji)))
  exact (Primrec.cond (hlt.comp (hi.pair hj)) b1
    (Primrec.cond (heq.comp (hi.pair hj)) b2 b3)).of_eq fun _ => rfl

/-- Inputs `((N, rows), (σ, (i, j)))`. -/
abbrev GIn := (ℕ × List (List (ℕ × ℕ))) × (Bool × (ℕ × ℕ))

theorem primrec_gent (num den : ℕ) :
    Primrec fun y : GIn => gent num den y.1.1 y.1.2 y.2.1 y.2.2.1 y.2.2.2 := by
  have heq : Primrec fun q : ℕ × ℕ => decide (q.1 = q.2) :=
    primrecRel_iff_primrec_decide.mp Primrec.eq
  have hN : Primrec fun y : GIn => y.1.1 := Primrec.fst.comp Primrec.fst
  have hi : Primrec fun y : GIn => y.2.2.1 := Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have hj : Primrec fun y : GIn => y.2.2.2 := Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
  have hσ : Primrec fun y : GIn => y.2.1 := Primrec.fst.comp Primrec.snd
  have hx : Primrec fun y : GIn => xent y.1.1 y.1.2 y.2.2.1 y.2.2.2 :=
    primrec_xent.comp (Primrec.fst.pair (Primrec.snd.comp Primrec.snd))
  have hd : Primrec fun y : GIn => (2 * num * y.1.1, (0 : ℕ), (0 : ℕ), (0 : ℕ)) :=
    (primrec_nmul (Primrec.const (2 * num)) hN).pair
      ((Primrec.const 0).pair ((Primrec.const 0).pair (Primrec.const 0)))
  have h1 := Primrec.cond (heq.comp (hi.pair hj)) hd (Primrec.const gzero)
  have h2 := primrec_gscale.comp (Primrec.const den) (Primrec.cond hσ hx (primrec_gneg.comp hx))
  exact (primrec_gadd.comp h1 h2).of_eq fun _ => rfl

/-- Context `((N, rows), σ)`. -/
abbrev Ctx := (ℕ × List (List (ℕ × ℕ))) × Bool

theorem primrec_gprod (num den : ℕ) :
    Primrec fun y : Ctx × List (ℕ × ℕ) =>
      gprod (fun ab => gent num den y.1.1.1 y.1.1.2 y.1.2 ab.1 ab.2) y.2 := by
  have hh : Primrec₂ fun (y : Ctx × List (ℕ × ℕ)) (p : GZ × (ℕ × ℕ)) =>
      gmul p.1 (gent num den y.1.1.1 y.1.1.2 y.1.2 p.2.1 p.2.2) := by
    have hg : Primrec fun q : (Ctx × List (ℕ × ℕ)) × (GZ × (ℕ × ℕ)) =>
        gent num den q.1.1.1.1 q.1.1.1.2 q.1.1.2 q.2.2.1 q.2.2.2 :=
      (primrec_gent num den).comp
        ((Primrec.fst.comp (Primrec.fst.comp Primrec.fst)).pair
          ((Primrec.snd.comp (Primrec.fst.comp Primrec.fst)).pair (Primrec.snd.comp Primrec.snd)))
    exact primrec_gmul.comp (Primrec.fst.comp Primrec.snd) hg
  exact (Primrec.list_foldl Primrec.snd (Primrec.const gone) hh).of_eq fun _ => rfl

theorem primrec_gdet (num den : ℕ) :
    Primrec fun y : Ctx × List (Bool × List (ℕ × ℕ)) =>
      gdet (fun ab => gent num den y.1.1.1 y.1.1.2 y.1.2 ab.1 ab.2) y.2 := by
  have hh : Primrec₂ fun (y : Ctx × List (Bool × List (ℕ × ℕ))) (p : GZ × (Bool × List (ℕ × ℕ))) =>
      gadd p.1 (bif p.2.1 then gprod (fun ab => gent num den y.1.1.1 y.1.1.2 y.1.2 ab.1 ab.2) p.2.2
        else gneg (gprod (fun ab => gent num den y.1.1.1 y.1.1.2 y.1.2 ab.1 ab.2) p.2.2)) := by
    have hin : Primrec fun q : (Ctx × List (Bool × List (ℕ × ℕ))) × (GZ × (Bool × List (ℕ × ℕ))) =>
        (q.1.1, q.2.2.2) :=
      (Primrec.fst.comp Primrec.fst).pair (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
    have hp : Primrec fun q : (Ctx × List (Bool × List (ℕ × ℕ))) × (GZ × (Bool × List (ℕ × ℕ))) =>
        gprod (fun ab => gent num den q.1.1.1.1 q.1.1.1.2 q.1.1.2 ab.1 ab.2) q.2.2.2 :=
      ((primrec_gprod num den).comp hin).of_eq fun _ => rfl
    have hs : Primrec fun q : (Ctx × List (Bool × List (ℕ × ℕ))) × (GZ × (Bool × List (ℕ × ℕ))) =>
        q.2.2.1 := Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
    have ha : Primrec fun q : (Ctx × List (Bool × List (ℕ × ℕ))) × (GZ × (Bool × List (ℕ × ℕ))) =>
        q.2.1 := Primrec.fst.comp Primrec.snd
    exact primrec_gadd.comp ha (Primrec.cond hs hp (primrec_gneg.comp hp))
  exact (Primrec.list_foldl Primrec.snd (Primrec.const gzero) hh).of_eq fun _ => rfl

/-- **The test is primitive recursive** in the canonical coordinates `(N, rows)`. -/
theorem memTest_primrec (r : ℚ) (Dm : ℕ) : Primrec₂ (memTest r Dm) := by
  have hh : Primrec₂ fun (x : ℕ × List (List (ℕ × ℕ))) (p : Bool × List (Bool × List (ℕ × ℕ))) =>
      p.1 && (gpos (gdet (fun ab => gent r.num.toNat r.den x.1 x.2 true ab.1 ab.2) p.2) &&
        gpos (gdet (fun ab => gent r.num.toNat r.den x.1 x.2 false ab.1 ab.2) p.2)) := by
    have hint : Primrec fun q : (ℕ × List (List (ℕ × ℕ))) × (Bool × List (Bool × List (ℕ × ℕ))) =>
        ((q.1, true), q.2.2) :=
      (Primrec.fst.pair (Primrec.const true)).pair (Primrec.snd.comp Primrec.snd)
    have hinf : Primrec fun q : (ℕ × List (List (ℕ × ℕ))) × (Bool × List (Bool × List (ℕ × ℕ))) =>
        ((q.1, false), q.2.2) :=
      (Primrec.fst.pair (Primrec.const false)).pair (Primrec.snd.comp Primrec.snd)
    have ht : Primrec fun q : (ℕ × List (List (ℕ × ℕ))) × (Bool × List (Bool × List (ℕ × ℕ))) =>
        gdet (fun ab => gent r.num.toNat r.den q.1.1 q.1.2 true ab.1 ab.2) q.2.2 :=
      ((primrec_gdet r.num.toNat r.den).comp hint).of_eq fun _ => rfl
    have hf : Primrec fun q : (ℕ × List (List (ℕ × ℕ))) × (Bool × List (Bool × List (ℕ × ℕ))) =>
        gdet (fun ab => gent r.num.toNat r.den q.1.1 q.1.2 false ab.1 ab.2) q.2.2 :=
      ((primrec_gdet r.num.toNat r.den).comp hinf).of_eq fun _ => rfl
    have ha : Primrec fun q : (ℕ × List (List (ℕ × ℕ))) × (Bool × List (Bool × List (ℕ × ℕ))) =>
        q.2.1 := Primrec.fst.comp Primrec.snd
    exact Primrec.and.comp ha (Primrec.and.comp (primrec_gpos.comp ht) (primrec_gpos.comp hf))
  exact (Primrec.list_foldl (Primrec.const (minorData Dm)) (Primrec.const true) hh).of_eq
    fun _ => rfl

end Primrec

/-- **Section 9.1, "strict membership is decidable"**, by the exact test `memTest`. -/
theorem strictMembershipDecidable_proof : StrictMembershipDecidable := by
  intro Dm r hr
  refine ⟨memTest r Dm, (memTest_primrec r Dm).to_comp, fun ι _ _ e N rows hN => ?_⟩
  rw [memTest_iff hr hN, strictMembershipByMinors_proof ι Dm e r N rows hr]

end RobustGap
