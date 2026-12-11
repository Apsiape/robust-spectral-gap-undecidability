import LocalField.Fields
import LocalField.Queries

open scoped BigOperators Matrix.Norms.L2Operator

namespace LocalField

open RobustGap

noncomputable section

/-- The dimension and the constants in FINAL.md, §§2.5 and 6.3. Powers are kept factored. -/
def paperSiteDim : ℕ := 2 ^ 34926830
def paperSide : ℕ := 65
def gradingRange : ℕ := 2 ^ 20
/-- Keeping the outer power behind a function application lets proofs use the
tower symbolically without asking the kernel to materialize its value. -/
def sourcePower (b n : ℕ) : ℕ := b ^ n
def largeExponent : ℕ := sourcePower 2 (sourcePower 2 64)
def normalization : ℝ := 1 / 2 ^ (8192 : ℕ)
def coupling : ℝ := 1 / 2 ^ largeExponent
def paperRadius : ℝ := normalization * coupling ^ (8 * gradingRange)
def paperCap : RatCode := RatCode.frac 1 (2 ^ (largeExponent * (2 * gradingRange) + 1) - 1)

theorem paperCap_eq : paperCap.val = coupling ^ (2 * gradingRange) / 2 := by
  have factored (a b : ℕ) : (RatCode.frac 1 (2^(a*b+1)-1)).val =
      (1 / (2 : ℝ)^a)^b / 2 := by
    have hn : 1 ≤ (2 : ℕ)^(a*b+1) :=
      Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ (by decide))
    have hc : (((2^(a*b+1)-1 : ℕ) : ℝ) + 1) = (2 : ℝ)^(a*b+1) := by
      exact_mod_cast Nat.sub_add_cancel hn
    rw [RatCode.val_frac, Nat.cast_one, hc, pow_add, pow_one, pow_mul, div_pow, one_pow]
    ring
  exact factored largeExponent (2 * gradingRange)

theorem paperRadius_positive : 0 < paperRadius := by
  unfold paperRadius normalization coupling
  positivity

theorem paperRadius_dyadic :
    paperRadius = 1 / (2 : ℝ) ^ (8192 + largeExponent * (8 * gradingRange)) := by
  have factored (a b c : ℕ) :
      (1 / (2 : ℝ)^a) * (1 / (2 : ℝ)^b)^c = 1 / (2 : ℝ)^(a+b*c) := by
    rw [pow_add, pow_mul, div_pow, one_pow]
    ring
  exact factored 8192 largeExponent (8*gradingRange)

/-- The factorized seed at the level of three box terms before normalization. The scalar
reference-energy subtraction belongs to the finite-volume analysis. -/
structure Material (d R : ℕ) where
  reference : Table d R 3
  transmission : Table d R 3
  framePrice : Table d R 3
  lambda : ℝ
  priceCap : RatCode
  radius : ℝ

def Material.table {d R : ℕ} (M : Material d R) (u q : ℝ) : Table d R 3 :=
  (M.lambda / u : ℝ) • (M.reference + M.transmission + q • M.framePrice)

def Material.family {d R : ℕ} (M : Material d R) (n : ℕ) : Table d R 3 :=
  M.table (scaleAt n.unpair.1) (priceAt M.priceCap.val n.unpair.2)

@[simp] theorem Material.family_query {d R : ℕ} (M : Material d R) (u q : ℕ) :
    M.family (queryIndex u q) = M.table (scaleAt u) (priceAt M.priceCap.val q) := by
  simp [Material.family]

/-- Apply the final paper constants to the raw local terms. -/
def paperMaterial (A T F : Table paperSiteDim paperSide 3) :
    Material paperSiteDim paperSide where
  reference := A
  transmission := T
  framePrice := F
  lambda := normalization
  priceCap := paperCap
  radius := paperRadius

def Material.EffectiveFamily {d R : ℕ} (M : Material d R) : Prop :=
  ∃ (D : ℕ) (e : BoxCfg d R 3 ≃ Fin D), ComputableFamily e M.family

def Material.BoundedHermitian {d R : ℕ} (M : Material d R) : Prop :=
  ∀ n, (M.family n).IsHermitian ∧ ‖M.family n‖ ≤ 1

theorem constant_add {d R : ℕ} (A B : Table d R 3) :
    constant (A+B) = constant A + constant B := rfl

theorem constant_smul {d R : ℕ} (a : ℝ) (A : Table d R 3) :
    constant (a • A) = a • constant A := rfl

theorem anchored_add {d R : ℕ} (L : ℕ) (A B : Field d R) :
    anchoredVolume d R L (A+B) = anchoredVolume d R L A + anchoredVolume d R L B := by
  unfold anchoredVolume
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro v _
  ext i j
  simp only [placed, Matrix.add_apply, Pi.add_apply, Matrix.of_apply]
  split <;> simp

theorem anchored_smul {d R : ℕ} (L : ℕ) (a : ℝ) (A : Field d R) :
    anchoredVolume d R L (a • A) = a • anchoredVolume d R L A := by
  unfold anchoredVolume
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro v _
  ext i j
  simp only [placed, Matrix.smul_apply, Pi.smul_apply, Matrix.of_apply]
  split <;> simp

/-- After multiplying the physical sum by u/λ the same assignment V/λ occurs at every query. -/
theorem physicalRescale {d R : ℕ} (M : Material d R) (L : ℕ) (u q : ℝ) (V : Field d R)
    (hu : u ≠ 0) (hl : M.lambda ≠ 0) :
    (u / M.lambda : ℝ) • anchoredVolume d R L (constant (M.table u q) + V) =
      anchoredVolume d R L (constant (M.reference + M.transmission + q • M.framePrice) +
        u • ((M.lambda⁻¹ : ℝ) • V)) := by
  rw [← anchored_smul, smul_add]
  simp only [Material.table, constant_smul, smul_smul, div_eq_mul_inv]
  have h : u * M.lambda⁻¹ * (M.lambda * u⁻¹) = 1 := by field_simp
  rw [h, one_smul]

end

end LocalField

