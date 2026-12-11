import LocalField.Spectral
import LocalField.Calibration
import LocalField.Interpolation
import RobustGap.Witness

open scoped Matrix.Norms.L2Operator

namespace LocalField

open RobustGap

noncomputable section

namespace Model

abbrev B := BoxCfg 2 1 3

def left : B := fun _ => 0
def right : B := fun _ => 1

theorem left_ne_right : left ≠ right := by
  intro h
  have he := congrFun h (fun _ => 0)
  exact (by decide : (0 : Fin 2) ≠ 1) he

def mark (i : B) : Table 2 1 3 := Matrix.diagonal fun j => if j = i then 1 else 0

def material : Material 2 1 where
  reference := mark left
  transmission := 0
  framePrice := mark right
  lambda := 1/4
  priceCap := RatCode.frac 1 1
  radius := 1/128

def first (V : Field 2 1) : ℝ := (V (fun _ => 0) left left).re
def second (V : Field 2 1) : ℝ := (V (fun _ => 0) right right).re

def clean : ℝ := witnessValue blankCodeHalts

def shift (V : Field 2 1) : ℝ := 4 * (second V - clean * first V)

def branch (V : Field 2 1) (u q : ℂ) : ℂ := q - (clean : ℂ) + u * (shift V : ℂ)

def root (V : Field 2 1) (u : ℂ) : ℂ := (clean : ℂ) - u * (shift V : ℂ)

def volume (L : ℕ) (V : Field 2 1) : Matrix (Fin (L+2)) (Fin (L+2)) ℂ :=
  if 0 < second V - clean * first V then RobustGap.Witness.gapM L
  else RobustGap.Witness.glessM L

@[simp] theorem materialCap : material.priceCap.val = 1/2 := by norm_num [material]

theorem shift_bound (V : Field 2 1) (h : InBall V material.radius) :
    |shift V| ≤ 1/16 := by
  obtain ⟨a, ha, hV⟩ := h
  have h₁ := (Complex.abs_re_le_norm (V (fun _ => 0) left left)).trans
    ((entry_norm_le _ _ _).trans (hV (fun _ => 0)))
  have h₂ := (Complex.abs_re_le_norm (V (fun _ => 0) right right)).trans
    ((entry_norm_le _ _ _).trans (hV (fun _ => 0)))
  have ha₀ : 0 ≤ a := (norm_nonneg _).trans (hV (fun _ => 0))
  change |first V| ≤ a at h₁
  change |second V| ≤ a at h₂
  change a < 1/128 at ha
  obtain ⟨hx₀, hx₁⟩ := witnessValue_bounds blankCodeHalts
  change 0 ≤ clean at hx₀
  change clean ≤ 1/240 at hx₁
  rw [shift, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4)]
  refine (mul_le_mul_of_nonneg_left (abs_sub _ _) (by norm_num)).trans ?_
  rw [abs_mul, abs_of_nonneg hx₀]
  nlinarith [mul_le_mul_of_nonneg_left h₁ hx₀, mul_le_mul_of_nonneg_right hx₁ ha₀]

theorem expansion : PerturbationExpansion material branch := by
  intro V _ hball
  have hshift := shift_bound V hball
  obtain ⟨hx₀, hx₁⟩ := witnessValue_bounds blankCodeHalts
  change 0 ≤ clean at hx₀
  change clean ≤ 1/240 at hx₁
  refine ⟨root V, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold root
    fun_prop
  · intro z hz
    rw [materialCap]
    refine (norm_sub_le _ _).trans ?_

    rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg hx₀]
    nlinarith [mul_le_mul_of_nonneg_left hshift (norm_nonneg z)]
  · intro z _
    simp [branch, root]
  · intro u _
    simp [root, Complex.sub_im, Complex.mul_im]
  · intro u _ q _ _
    simp [branch, Complex.add_im, Complex.sub_im, Complex.mul_im]
  · intro u _ p _ q _ hpq
    simpa [branch, Complex.add_re, Complex.sub_re, Complex.mul_re] using hpq


theorem first_table (u q : ℝ) (V : Field 2 1) :
    first (constant (material.table u q) + V) = (1/4) / u + first V := by
  simp [first, Material.table, constant, material, mark, left_ne_right,
    Complex.real_smul]

theorem second_table (u q : ℝ) (V : Field 2 1) :
    second (constant (material.table u q) + V) = ((1/4) / u) * q + second V := by
  simp [second, Material.table, constant, material, mark, left_ne_right.symm,
    Complex.real_smul]

theorem contrast (u q : ℝ) (hu : 0 < u) (V : Field 2 1) :
    (4*u) * (second (constant (material.table u q) + V) -
      clean * first (constant (material.table u q) + V)) = (branch V u q).re := by
  rw [first_table, second_table]
  simp only [branch, Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, mul_zero, sub_zero, shift]
  field_simp
  <;> ring

theorem exchange : LongDistanceExchange volume material branch blankCodeHalts := by
  refine ⟨clean, ⟨witnessCuts _⟩, fun V _ _ => ⟨?_, ?_, ?_⟩⟩
  · simp [branch]
  · intro u q hsign
    have hu : 0 < scaleAt u := zero_lt_one.trans_le (scaleAt_bounds u).1
    have hcon := contrast (scaleAt u) (priceAt material.priceCap.val q) hu V
    let U := constant (material.table (scaleAt u) (priceAt material.priceCap.val q)) + V
    have hpos : 0 < second U - clean * first U := by
      apply pos_of_mul_pos_right (a := 4*scaleAt u) _ (by positivity)
      exact hcon.symm ▸ hsign
    change Gapped (fun L => volume L (constant (material.family (queryIndex u q)) + V))
    rw [Material.family_query]
    change Gapped (fun L => volume L U)
    simpa only [volume, hpos, ↓reduceIte] using RobustGap.Witness.gapM_gapped
  · intro u q hsign
    have hu : 0 < scaleAt u := zero_lt_one.trans_le (scaleAt_bounds u).1
    have hcon := contrast (scaleAt u) (priceAt material.priceCap.val q) hu V
    let U := constant (material.table (scaleAt u) (priceAt material.priceCap.val q)) + V
    have hneg : second U - clean * first U < 0 := by
      apply neg_of_mul_neg_right (a := 4*scaleAt u) _ (by positivity)
      exact hcon.symm ▸ hsign
    change Gapless (fun L => volume L (constant (material.family (queryIndex u q)) + V))
    rw [Material.family_query]
    change Gapless (fun L => volume L U)
    simpa only [volume, not_lt.mpr hneg.le, ↓reduceIte] using RobustGap.Witness.glessM_gapless

end Model

/-- Both named spectral interfaces hold jointly with one shared field in an explicit
finite-matrix volume procedure. The dimension and volume procedure here serve only this model. -/
def InterfacesSatisfiable : Prop :=
  ∃ (M : Material 2 1) (Vol : Volume 2 1 (fun L => Fin (L+2))) (f : Branch 2 1),
    0 < M.radius ∧ 0 < M.priceCap.val ∧ M.priceCap.val ≤ 1 ∧
      PerturbationExpansion M f ∧ LongDistanceExchange Vol M f blankCodeHalts

theorem interfacesSatisfiable : InterfacesSatisfiable := by
  refine ⟨Model.material, Model.volume, Model.branch, ?_, ?_, ?_, Model.expansion, Model.exchange⟩
  · norm_num [Model.material]
  · norm_num
  · norm_num

end

end LocalField

