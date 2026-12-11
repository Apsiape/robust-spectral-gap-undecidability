import LocalField.BankCompression
import LocalField.StationSelection

namespace LocalField
namespace Banks

def floorColumn (x : ℕ) : ℕ := (x - 1) / 22

theorem affine_floor (x : ℕ) (hx : 0 < x) :
    affine (floorColumn x) ≤ x ∧ x < affine (floorColumn x + 1) := by
  have eq := Nat.mod_add_div (x - 1) 22
  have rem := Nat.mod_lt (x - 1) (by decide : 0 < 22)
  unfold affine floorColumn
  omega

theorem affine_increases (u v : ℕ) : affine u ≤ affine v ↔ u ≤ v := by unfold affine; omega

private theorem floor_of_between {x u : ℕ} (lo : affine u ≤ x) (hi : x < affine (u + 1)) :
    floorColumn x = u := by
  have hx : 0 < x := by unfold affine at lo; omega
  have bounds := affine_floor x hx
  unfold affine at bounds lo hi
  omega

private theorem floor_mono {x y : ℕ} (h : x ≤ y) : floorColumn x ≤ floorColumn y :=
  Nat.div_le_div_right (Nat.sub_le_sub_right h 1)

theorem affine_succ (u : ℕ) : affine (u + 1) = affine u + 22 := by unfold affine; omega

def Eligible (M i : ℕ) : Prop := 0 < i ∧ affine 1 * 11 ^ (16 * i) ≤ M
def inputBin (M i : ℕ) : ℕ := floorColumn (M / 11 ^ (16 * i))
def outputBin (M i : ℕ) : ℕ := floorColumn (M / 11 ^ i)

def groupCount (M u : ℕ) : ℕ := saturationExponent 11 M (affine u) / 16

theorem groupCount_threshold (M u i : ℕ) (hi : 0 < i) :
    i ≤ groupCount M u ↔ affine u * 11 ^ (16 * i) ≤ M := by
  have pos : 0 < affine u := by unfold affine; omega
  let q := M / affine u
  by_cases empty : q = 0
  · have outside : M < affine u := (Nat.div_eq_zero_iff).mp empty |>.resolve_left pos.ne'
    have noFit : M < affine u * 11 ^ (16 * i) :=
      outside.trans_le (Nat.le_mul_of_pos_right _ (by positivity))
    simp only [groupCount, saturationExponent, show M / affine u = 0 from empty, Nat.log_zero_right,
      Nat.zero_div]
    exact ⟨fun h => False.elim (by omega), fun h => False.elim (not_le_of_gt noFit h)⟩
  · unfold groupCount saturationExponent
    rw [Nat.le_div_iff_mul_le (by decide : 0 < 16), Nat.le_log_iff_pow_le (by decide : 1 < 11) empty,
      Nat.le_div_iff_mul_le pos, Nat.mul_comm i 16]
    exact ⟨fun h => by rwa [Nat.mul_comm] at h, fun h => by rwa [Nat.mul_comm] at h⟩

private theorem groupCount_decreases (M u : ℕ) : groupCount M (u + 1) ≤ groupCount M u := by
  let i := groupCount M (u + 1)
  by_cases z : i = 0
  · change i ≤ groupCount M u
    rw [z]
    exact Nat.zero_le _
  · have hit := (groupCount_threshold M (u + 1) i (Nat.pos_of_ne_zero z)).mp le_rfl
    exact (groupCount_threshold M u i (Nat.pos_of_ne_zero z)).mpr
      ((Nat.mul_le_mul_right _ ((affine_increases _ _).2 (Nat.le_succ _))).trans hit)

private theorem groupCount_drop (M u : ℕ) (hu : 0 < u) :
    groupCount M u ≤ groupCount M (u + 1) + 1 := by
  by_contra! tooMany
  let j := groupCount M (u + 1) + 1
  have fit := (groupCount_threshold M u (j + 1) (Nat.succ_pos _)).mp (by
    dsimp [j]
    omega)
  have missed : ¬ affine (u + 1) * 11 ^ (16 * j) ≤ M := fun h =>
    (not_le_of_gt (Nat.lt_succ_self (groupCount M (u + 1))))
      ((groupCount_threshold M (u + 1) j (Nat.succ_pos _)).mpr h)
  have ratio : affine (u + 1) ≤ affine u * 11 ^ 16 := by
    calc
      affine (u + 1) ≤ affine u * 2 := by unfold affine; omega
      _ ≤ affine u * 11 ^ 16 := Nat.mul_le_mul_left _ (by decide)
  apply missed
  calc
    affine (u + 1) * 11 ^ (16 * j) ≤ affine u * 11 ^ 16 * 11 ^ (16 * j) :=
      Nat.mul_le_mul_right _ ratio
    _ = affine u * 11 ^ (16 * (j + 1)) := by
      rw [Nat.mul_assoc, ← pow_add, show 16 + 16 * j = 16 * (j + 1) by omega]
    _ ≤ M := fit

/-- XOR of adjacent count outputs selects exactly the positive bins in §2.3. -/
theorem bin_mark_exact (M u : ℕ) (hu : 0 < u) :
    groupCount M u % 2 ≠ groupCount M (u + 1) % 2 ↔
      ∃ i, Eligible M i ∧ inputBin M i = u := by
  have decrease := groupCount_decreases M u
  have drop := groupCount_drop M u hu
  constructor
  · intro different
    let i := groupCount M u
    have hi : 0 < i := by dsimp [i]; omega
    have fits := (groupCount_threshold M u i hi).mp le_rfl
    have noFit : M < affine (u + 1) * 11 ^ (16 * i) := by
      apply Nat.lt_of_not_ge
      intro h
      have compare := (groupCount_threshold M (u + 1) i hi).mpr h
      dsimp [i] at compare
      omega
    have qpos : 0 < (11 : ℕ) ^ (16 * i) := by positivity
    have atU := (Nat.le_div_iff_mul_le qpos).mpr fits
    have beforeNext := (Nat.div_lt_iff_lt_mul qpos).mpr noFit
    exact ⟨i, ⟨hi, (Nat.mul_le_mul_right _ ((affine_increases _ _).2 hu)).trans fits⟩,
      floor_of_between atU beforeNext⟩
  · rintro ⟨i, hi, rfl⟩
    have qp : 0 < (11 : ℕ) ^ (16 * i) := by positivity
    have pos : 0 < M / 11 ^ (16 * i) :=
      Nat.div_pos ((Nat.le_mul_of_pos_left _ (by decide : 0 < affine 1)).trans hi.2) qp
    have bounds := affine_floor (M / 11 ^ (16 * i)) pos
    have fits := (Nat.le_div_iff_mul_le qp).mp bounds.1
    have noFit := (Nat.div_lt_iff_lt_mul qp).mp bounds.2
    have countI := (groupCount_threshold M (inputBin M i) i hi.1).mpr fits
    have countJ : groupCount M (inputBin M i + 1) < i :=
      Nat.lt_of_not_ge fun h => (not_le_of_gt noFit)
        ((groupCount_threshold M (inputBin M i + 1) i hi.1).mp h)
    omega

theorem inputBin_pos {M i : ℕ} (h : Eligible M i) : 0 < inputBin M i := by
  have dpos : 0 < (11 : ℕ) ^ (16 * i) := by positivity
  have low := (Nat.le_div_iff_mul_le dpos).mpr h.2
  have edge := affine_floor (M / 11 ^ (16 * i)) (by unfold affine at low; omega)
  unfold inputBin affine at *
  omega

private theorem inputBin_radix {M i : ℕ} (h : Eligible M i) :
    affine (inputBin M i) * 11 ^ (16 * i) ≤ M ∧
      M < 2 * affine (inputBin M i) * 11 ^ (16 * i) := by
  have dpos : 0 < (11 : ℕ) ^ (16 * i) := by positivity
  have low := (Nat.le_div_iff_mul_le dpos).mpr h.2
  have edge := affine_floor (M / 11 ^ (16 * i)) (by unfold affine at low; omega)
  have high := (Nat.div_lt_iff_lt_mul dpos).mp edge.2
  have larger : affine (inputBin M i + 1) ≤ 2 * affine (inputBin M i) := by
    have hu := inputBin_pos h
    unfold affine
    omega
  exact ⟨(Nat.le_div_iff_mul_le dpos).mp edge.1,
    high.trans_le (Nat.mul_le_mul_right _ larger)⟩

/-- The bin job maps an eligible group-of-sixteen bin to the stride-one bin
of that same index. Both the compression and the scan are actual unit walks. -/
theorem bin_report (M i : ℕ) (eligible : Eligible M i) :
    Walk (emittedRouting .bin) M (entry (.row 0) (inputBin M i) 0)
      (entry .yes (outputBin M i) 0) := by
  let u := inputBin M i
  let v := outputBin M i
  let r := affine u
  let compressed := r * 11 ^ (15 * i)
  let start := binStart u i
  let q := (11 : ℕ) ^ i
  have qp : 0 < q := by unfold q; positivity
  have hu : 0 < u := inputBin_pos eligible
  have raw := inputBin_radix eligible
  change r * 11 ^ (16 * i) ≤ M ∧ M < 2 * r * 11 ^ (16 * i) at raw
  have sat : Saturated 11 M r (16 * i) := by
    refine ⟨raw.1, raw.2.trans_le ?_⟩
    rw [pow_succ, ← Nat.mul_assoc]
    calc
      2 * r * 11 ^ (16 * i) = (r * 11 ^ (16 * i)) * 2 := by ac_rfl
      _ ≤ (r * 11 ^ (16 * i)) * 11 := Nat.mul_le_mul_left _ (by decide)
  have initial := bin_prefix M u i hu sat
  have compEq : compressed * q = r * 11 ^ (16 * i) := by
    simp only [compressed, q, Nat.mul_assoc, ← pow_add]
    rw [show 15 * i + i = 16 * i by omega]
  have cFit : compressed ≤ M / q := (Nat.le_div_iff_mul_le qp).mpr (compEq ▸ raw.1)
  have cBig : affine 1 ≤ compressed := by
    exact ((affine_increases 1 u).2 hu).trans
      (Nat.le_mul_of_pos_right _ (by positivity))
  have compPos : 0 < compressed := by unfold affine at cBig; omega
  have shortPos : 0 < M / q := compPos.trans_le cFit
  have base_bounds := affine_floor compressed compPos
  have short_bounds := affine_floor (M / q) shortPos
  change affine start ≤ compressed ∧ compressed < affine (start + 1) at base_bounds
  change affine v ≤ M / q ∧ M / q < affine (v + 1) at short_bounds
  have lower : start ≤ v := floor_mono cFit
  have sPos : 0 < start := by
    unfold affine at base_bounds cBig
    omega
  have cSpan : 2 * compressed < affine start * 11 := by
    unfold affine at base_bounds ⊢
    omega
  have startsAfter : M < affine start * 11 ^ (i + 1) := by
    calc
      M < 2 * r * 11 ^ (16 * i) := raw.2
      _ = 2 * compressed * q := by rw [Nat.mul_assoc, Nat.mul_assoc, compEq]
      _ < (affine start * 11) * q := Nat.mul_lt_mul_of_pos_right cSpan qp
      _ = affine start * 11 ^ (i + 1) := by
        rw [Nat.mul_assoc, pow_succ, Nat.mul_comm 11 q]
  have satMid (j : ℕ) (lo : start ≤ j) (hi : j ≤ v) :
      saturationExponent 11 M (affine j) = i := by
    have cap := (Nat.le_div_iff_mul_le qp).mp (((affine_increases _ _).2 hi).trans short_bounds.1)
    have high := startsAfter.trans_le (Nat.mul_le_mul_right _ ((affine_increases _ _).2 lo))
    have cap' : affine j ≤ M := (Nat.le_mul_of_pos_right _ qp).trans cap
    exact saturation_unique (by decide)
      (saturationExponent_spec 11 M (affine j) (by decide) (by unfold affine; omega) cap') ⟨cap, high⟩
  have mulQ : 11 * 11 ^ (i - 1) = q := by
    dsimp [q]
    conv_rhs => rw [← Nat.sub_add_cancel (show 1 ≤ i from eligible.1), pow_succ]
    rw [Nat.mul_comm]
  have pairFit : affine (v + 1) * 11 ^ (i - 1) ≤ M := by
    have qBig : affine 1 ≤ M / q := cBig.trans cFit
    have first : affine (v + 1) ≤ 2 * (M / q) := by
      rw [affine_succ]
      unfold affine at qBig
      omega
    calc
      _ ≤ 2 * (M / q) * 11 ^ (i - 1) := Nat.mul_le_mul_right _ first
      _ = (M / q) * (2 * 11 ^ (i - 1)) := by ac_rfl
      _ ≤ (M / q) * (11 * 11 ^ (i - 1)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by decide))
      _ ≤ M := by rw [mulQ]; exact Nat.div_mul_le_self _ _
  have lastCap : affine (v + 1) ≤ M := (Nat.le_mul_of_pos_right _ (by positivity)).trans pairFit
  have satNext : saturationExponent 11 M (affine (v + 1)) = i - 1 := by
    have overflow : M < affine (v + 1) * 11 ^ (i - 1 + 1) := by
      rw [Nat.sub_add_cancel eligible.1]
      exact (Nat.div_lt_iff_lt_mul qp).mp short_bounds.2
    exact saturation_unique (by decide)
      (saturationExponent_spec 11 M _ (by decide) (by unfold affine; omega) lastCap)
      ⟨pairFit, overflow⟩
  have skip (j : ℕ) (lo : start ≤ j) (hi : j < v) : scanParity M j = scanParity M (j + 1) := by
    simp only [scanParity, satMid j lo (Nat.le_of_lt hi), satMid (j + 1) (by omega) (by omega)]
  have hit : scanParity M v ≠ scanParity M (v + 1) := by
    rw [scanParity, scanParity, satMid v lower le_rfl, satNext]
    have := eligible.1
    omega
  exact initial.trans (scan_first_change M start v sPos lower lastCap skip hit)

/-- Physical output of the three move banks at the compressed bin. The strict
comparison with the next power is uniform across all eligible indices. -/
private theorem move_report_correct (M i : ℕ) (j : Fin 3) (eligible : Eligible M i) :
    Walk (emittedRouting (.move j)) M (entry (.row 0) (outputBin M i) 0)
      (entry .yes ((affine (outputBin M i) + j.val) * 7 ^ StationSelection.seedExponent i) 0) ∧
      (affine (outputBin M i) + j.val) * 7 ^ StationSelection.seedExponent i ≤ M := by
  let q := (11 : ℕ)^i
  let D := M / q
  let B := affine (outputBin M i)
  let d := (7 : ℕ)^StationSelection.seedExponent i
  have qp : 0 < q := by unfold q; positivity
  have q11 : 11 ≤ q := by
    exact Nat.pow_le_pow_right (by decide : 0 < (11 : ℕ)) eligible.1
  have input := eligible.2
  have expEq : (11 : ℕ) ^ (16 * i) = q ^ 16 := by unfold q; rw [Nat.mul_comm 16 i, pow_mul]
  rw [expEq, show q ^ 16 = q ^ 15 * q from pow_succ _ _,
    ← Nat.mul_assoc] at input
  have capD : affine 1 * q ^ 15 ≤ D := (Nat.le_div_iff_mul_le qp).mpr input
  have qsq : q ^ 2 ≤ q ^ 15 := Nat.pow_le_pow_right qp (by decide)
  have qmul : q * 11 ≤ q ^ 2 := by
    rw [pow_two]
    exact Nat.mul_le_mul_left _ q11
  have bound := (Nat.mul_le_mul_left (affine 1) (qmul.trans qsq)).trans capD
  change 23 * (q * 11) ≤ D at bound
  have Dlarge : 22 * q + 21 ≤ D := by omega
  have Dpos : 0 < D := by omega
  have interval := affine_floor D Dpos
  change B ≤ D ∧ D < affine (outputBin M i + 1) at interval
  rw [affine_succ] at interval
  have binPos : 0 < outputBin M i := by unfold B affine at interval; omega
  have dp : 0 < d := by unfold d; positivity
  have dle : d ≤ q := (StationSelection.seedExponent_brackets i eligible.1).2
  have logPos : 1 ≤ StationSelection.seedExponent i := by
    apply (Nat.le_log_iff_pow_le (by decide : 1 < (7 : ℕ)) (by positivity : q ≠ 0)).mpr
    exact (by decide : (7 : ℕ)^1 ≤ 11).trans q11
  have dDiff : d ≠ q := by
    intro e
    have dvdD : 7 ∣ d := by
      unfold d
      exact dvd_pow_self _ (by omega)
    have dvdQ : 7 ∣ q := e ▸ dvdD
    exact (by decide : ¬ 7 ∣ (11 : ℕ)) ((by decide : (7 : ℕ).Prime).dvd_of_dvd_pow dvdQ)
  have bigNext : q + 1 ≤ (7 : ℕ) ^ (StationSelection.seedExponent i + 1) :=
    Nat.lt_pow_succ_log_self (by decide : 1 < (7 : ℕ)) q
  have fits : (B + j.val) * d ≤ M := by
    have jle : j.val ≤ 2 := by have := j.isLt; omega
    calc
      _ ≤ (D + 2) * (q - 1) := Nat.mul_le_mul (by omega) (by omega)
      _ ≤ D * q := by
        have e : (D + 2) * (q - 1) + (D + 2) = (D + 2) * q := by
          rw [← Nat.mul_succ, show (q - 1).succ = q by omega]
        nlinarith only [e, Dlarge]
      _ ≤ M := Nat.div_mul_le_self _ _
  have fail : M < (B + j.val) * 7 ^ (StationSelection.seedExponent i + 1) := by
    have upper : M < (D + 1) * q := (Nat.div_lt_iff_lt_mul qp).mp (Nat.lt_succ_self D)
    calc
      M < (D + 1) * q := upper
      _ ≤ (D - 21) * (q + 1) := by
        have e : (D - 21) * (q + 1) + 21 * (q + 1) = D * (q + 1) := by
          rw [← Nat.add_mul, Nat.sub_add_cancel (by omega : 21 ≤ D)]
        nlinarith only [e, Dlarge]
      _ ≤ (B + j.val) * 7 ^ (StationSelection.seedExponent i + 1) :=
        Nat.mul_le_mul (by omega) bigNext
  have hbase : B + j.val ≤ M := (Nat.le_mul_of_pos_right _ dp).trans fits
  have n := saturation_unique (by decide)
    (saturationExponent_spec 7 M (B + j.val) (by decide) (by unfold B affine; omega) hbase)
    (show Saturated 7 M (B + j.val) (StationSelection.seedExponent i) from ⟨fits, fail⟩)
  have path := move_report M (outputBin M i) j binPos hbase
  rw [show saturationExponent 7 M (affine (outputBin M i) + j.val) =
    StationSelection.seedExponent i from n] at path
  exact ⟨path, fits⟩

theorem move_report_exact (M i : ℕ) (j : Fin 3) (eligible : Eligible M i) :
    Walk (emittedRouting (.move j)) M (entry (.row 0) (outputBin M i) 0)
      (entry .yes ((affine (outputBin M i) + j.val) * 7 ^ StationSelection.seedExponent i) 0) :=
  (move_report_correct M i j eligible).1

theorem move_value_fits (M i : ℕ) (j : Fin 3) (eligible : Eligible M i) :
    (affine (outputBin M i) + j.val) * 7 ^ StationSelection.seedExponent i ≤ M :=
  (move_report_correct M i j eligible).2

theorem outputBin_saturation (M i : ℕ) (h : Eligible M i) :
    saturationExponent 11 M (affine (outputBin M i)) = i := by
  let q := (11 : ℕ)^i
  let b := outputBin M i
  have qp : 0 < q := by unfold q; positivity
  have qle : q ≤ 11 ^ (16 * i) := Nat.pow_le_pow_right (by decide) (by omega)
  have enough : affine 1 * q ≤ M := (Nat.mul_le_mul_left _ qle).trans h.2
  have low : affine 1 ≤ M / q := (Nat.le_div_iff_mul_le qp).mpr enough
  have edges := affine_floor (M / q) (by unfold affine at low; omega)
  change affine b ≤ M / q ∧ M / q < affine (b + 1) at edges
  have hb : 0 < b := by unfold affine at edges low; omega
  have lo := (Nat.le_div_iff_mul_le qp).mp edges.1
  have hi := (Nat.div_lt_iff_lt_mul qp).mp edges.2
  have cap : affine b ≤ M := (Nat.le_mul_of_pos_right _ qp).trans lo
  refine saturation_unique (by decide)
    (saturationExponent_spec 11 M (affine b) (by decide) (by unfold affine; omega) cap) ⟨lo, ?_⟩
  refine hi.trans_le ?_
  rw [pow_succ, ← Nat.mul_assoc, Nat.mul_right_comm (affine b) q 11]
  exact Nat.mul_le_mul_right _ (by unfold affine; omega)

end Banks
end LocalField

