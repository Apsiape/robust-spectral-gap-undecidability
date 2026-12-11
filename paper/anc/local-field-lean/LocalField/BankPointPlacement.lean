import LocalField.BankLocalData
import LocalField.BankParity

namespace LocalField
namespace Banks

open StationSelection

abbrev FacePoint (M : ℕ) := Fin (M + 1) × Fin (M + 1)

def plusProjection (M : ℕ) (j : Fin 3) (p : FacePoint M) : Option ℕ :=
  let c := p.1.val + j.val * p.2.val
  if c ≤ M then some c else none

def minusProjection (M : ℕ) (j : Fin 3) (p : FacePoint M) : Option ℕ :=
  let d := j.val * p.2.val
  if d ≤ p.1.val then some (p.1.val - d) else none

noncomputable def rearPoints (M : ℕ) : Finset (FacePoint M) := by
  classical exact Finset.univ.filter fun p => RearAt M p.1.val p.2.val

noncomputable def frontPoints (M : ℕ) : Finset (FacePoint M) := by
  classical exact Finset.univ.filter fun p => routedFront M p.1.val p.2.val

private theorem entry_has_point {M : ℕ} {project : Fin 3 → FacePoint M → Option ℕ}
    {points : Finset (FacePoint M)} {j : Fin 3} {p : FacePoint M}
    (h : (j, project j p) ∈ projectionEntries project points) :
    ∃ q ∈ points, project j p = project j q := by
  obtain ⟨⟨k, q⟩, hq, eq⟩ := Finset.mem_image.mp h
  have hk := (Prod.mk.inj eq).1
  change k = j at hk
  subst k
  exact ⟨q, (Finset.mem_product.mp hq).2, (Prod.mk.inj eq).2.symm⟩

private theorem facePoint_ext {M : ℕ} {a b : FacePoint M}
    (x : a.1.val = b.1.val) (y : a.2.val = b.2.val) : a = b :=
  Prod.ext (Fin.ext x) (Fin.ext y)

private theorem rear_point_member {M : ℕ} {p : FacePoint M} (hp : p ∈ rearPoints M) :
    ∃ i, Eligible M i ∧ p.1.val = rearColumn M 0 i ∧ p.2.val = seedPower i ∧
      ∀ j, plusProjection M j p = some (rearColumn M j i) := by
  classical
  have rear : RearAt M p.1.val p.2.val := (Finset.mem_filter.mp hp).2
  obtain ⟨i, hi, x, y⟩ := (rear_points_exact M _ _).mp rear
  refine ⟨i, hi, x, y, fun j => ?_⟩
  have j2 : j.val ≤ 2 := by have := j.isLt; omega
  have cap := (Nat.add_le_add_left (Nat.mul_le_mul_right p.2.val j2) p.1.val).trans rear.1
  have col : p.1.val + j.val * p.2.val = rearColumn M j i := by
    rw [x, y]
    simp [rearColumn, Nat.add_mul]
  rw [plusProjection, ite_eq_left cap, col]

private theorem rear_point_injective (M : ℕ) (j : Fin 3) :
    Set.InjOn (plusProjection M j) (↑(rearPoints M) : Set (FacePoint M)) := by
  intro p hp q hq eq
  obtain ⟨i, hi, px, py, pEq⟩ := rear_point_member hp
  obtain ⟨k, hk, qx, qy, qEq⟩ := rear_point_member hq
  rw [pEq j, qEq j] at eq
  have ik := rear_column_injective M j hi hk (Option.some.inj eq)
  subst k
  exact facePoint_ext (px.trans qx.symm) (py.trans qy.symm)

private theorem rear_point_unique (M : ℕ) (p : FacePoint M)
    (hit : ∀ j, (j, plusProjection M j p) ∈ projectionEntries (plusProjection M) (rearPoints M)) :
    p ∈ rearPoints M := by
  classical
  have demands (j : Fin 3) :
      p.1.val + j.val * p.2.val ≤ M ∧ RearList M j (p.1.val + j.val * p.2.val) := by
    obtain ⟨q, hq, he⟩ := entry_has_point (hit j)
    obtain ⟨i, hi, _, _, actual⟩ := rear_point_member hq
    rw [actual j] at he
    by_cases cap : p.1.val + j.val * p.2.val ≤ M
    · simp only [plusProjection, ite_eq_left cap, Option.some.injEq] at he
      exact ⟨cap, (rear_list_exact _ _ _).mpr ⟨i, hi, he.symm⟩⟩
    · simp [plusProjection, cap] at he
  have exactRear : RearAt M p.1.val p.2.val := by
    have j0 := demands 0
    have j1 := demands 1
    have j2 := demands 2
    exact ⟨j2.1, by simpa using j0.2, by simpa using j1.2, j2.2⟩
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, exactRear⟩

/-- With the emitted rear lists, the clean rear comparison banks and the
paper's prices select precisely the routed rear points. -/
theorem rear_point_placement (M : ℕ) (observed : Finset (FacePoint M))
    (failed : Finset (Fin 3 × Option ℕ))
    (charge : ∀ j c, columnParity (plusProjection M) observed j c ≠
      columnParity (plusProjection M) (rearPoints M) j c → (j, c) ∈ failed)
    (price : observed.card + 16 * failed.card ≤ (rearPoints M).card) :
    observed = rearPoints M :=
  comparison_minimum _ _ _ _ (rear_point_injective M) (rear_point_unique M) charge price

def StationAtCapacity (M i : ℕ) : Prop :=
  RoutedSeed M (seedPower (i + 1)) ∧ (stationSeed (seedExponent (i + 1))).counter ≤ M ∧
    romAccepts printerROM (some M) (stationSeed (seedExponent (i + 1)))

theorem finite_front_list_exact (M : ℕ) (j : Fin 3) (x : ℕ) :
    PrintedAt (fun N i => RoutedSeed N (seedPower (i + 1))) M j x ↔
      ∃ i, StationAtCapacity M i ∧ column j i = x := by
  constructor
  · rintro ⟨i, seed, cap, run⟩
    exact ⟨i, ⟨seed, cap, stationJob_sound M _ x j cap run⟩,
      (stationJob_selected_sound i M x j cap run).2.symm⟩
  · rintro ⟨i, ⟨seed, cap, halt⟩, rfl⟩
    exact ⟨i, seed, cap, (station_selected_at_capacity i M cap halt).2.2 j⟩

theorem finite_front_points_exact (M x y : ℕ) :
    routedFront M x y ↔ ∃ i, StationAtCapacity M i ∧ x = stationX i ∧ y = stationK i := by
  constructor
  · rintro ⟨fit, c0, c1, c2⟩
    obtain ⟨i, hi, xi⟩ := (finite_front_list_exact M 0 _).mp c0
    obtain ⟨j, _, xj⟩ := (finite_front_list_exact M 1 _).mp c1
    obtain ⟨k, _, xk⟩ := (finite_front_list_exact M 2 _).mp c2
    have eq : column 0 i + column 2 k = 2 * column 1 j := by omega
    obtain ⟨rfl, rfl⟩ := no_mixed_front_progression i j k eq
    have margin := stationX_margin i
    rw [column_eq] at xi xj
    change stationX i - 0 * stationK i = x at xi
    change stationX i - 1 * stationK i = x - y at xj
    exact ⟨i, hi, by omega, by omega⟩
  · rintro ⟨i, hi, rfl, rfl⟩
    have margin := stationX_margin i
    exact ⟨by omega, (finite_front_list_exact M 0 _).mpr ⟨i, hi, by simp [column_eq]⟩,
      (finite_front_list_exact M 1 _).mpr ⟨i, hi, by simp [column_eq]⟩,
      (finite_front_list_exact M 2 _).mpr ⟨i, hi, by simp [column_eq]⟩⟩

private theorem front_point_member {M : ℕ} {p : FacePoint M} (hp : p ∈ frontPoints M) :
    ∃ i, StationAtCapacity M i ∧ p.1.val = stationX i ∧ p.2.val = stationK i ∧
      ∀ j, minusProjection M j p = some (column j i) := by
  classical
  have front : routedFront M p.1.val p.2.val := (Finset.mem_filter.mp hp).2
  obtain ⟨i, hi, x, y⟩ := (finite_front_points_exact M _ _).mp front
  refine ⟨i, hi, x, y, fun j => ?_⟩
  have j2 : j.val ≤ 2 := by have := j.isLt; omega
  have fit := (Nat.mul_le_mul_right p.2.val j2).trans front.1
  rw [minusProjection, ite_eq_left fit, x, y, column_eq]

private theorem front_point_injective (M : ℕ) (j : Fin 3) :
    Set.InjOn (minusProjection M j) (↑(frontPoints M) : Set (FacePoint M)) := by
  intro p hp q hq eq
  obtain ⟨i, _, px, py, pEq⟩ := front_point_member hp
  obtain ⟨k, _, qx, qy, qEq⟩ := front_point_member hq
  rw [pEq j, qEq j] at eq
  have ik := (column_strictMono j).injective (Option.some.inj eq)
  subst k
  exact facePoint_ext (px.trans qx.symm) (py.trans qy.symm)

private theorem front_point_unique (M : ℕ) (p : FacePoint M)
    (hit : ∀ j, (j, minusProjection M j p) ∈ projectionEntries (minusProjection M) (frontPoints M)) :
    p ∈ frontPoints M := by
  classical
  have demands (j : Fin 3) : j.val * p.2.val ≤ p.1.val ∧
      PrintedAt (fun N i => RoutedSeed N (seedPower (i + 1))) M j (p.1.val - j.val * p.2.val) := by
    obtain ⟨q, hq, he⟩ := entry_has_point (hit j)
    obtain ⟨i, hi, _, _, actual⟩ := front_point_member hq
    rw [actual j] at he
    by_cases cap : j.val * p.2.val ≤ p.1.val
    · simp only [minusProjection, ite_eq_left cap, Option.some.injEq] at he
      exact ⟨cap, (finite_front_list_exact _ _ _).mpr ⟨i, hi, he.symm⟩⟩
    · simp [minusProjection, cap] at he
  have exactFront : routedFront M p.1.val p.2.val := by
    have j0 := demands 0
    have j1 := demands 1
    have j2 := demands 2
    exact ⟨j2.1, by simpa using j0.2, by simpa using j1.2, j2.2⟩
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, exactFront⟩

/-- The front comparison banks select the prescribed finite-capacity stations,
using the synchronized outputs of the common preflight. -/
theorem front_point_placement (M : ℕ) (observed : Finset (FacePoint M))
    (failed : Finset (Fin 3 × Option ℕ))
    (charge : ∀ j c, columnParity (minusProjection M) observed j c ≠
      columnParity (minusProjection M) (frontPoints M) j c → (j, c) ∈ failed)
    (price : observed.card + 16 * failed.card ≤ (frontPoints M).card) :
    observed = frontPoints M :=
  comparison_minimum _ _ _ _ (front_point_injective M) (front_point_unique M) charge price

end Banks
end LocalField

