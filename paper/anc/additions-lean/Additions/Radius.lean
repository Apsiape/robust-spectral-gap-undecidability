import Additions.Clean
import LocalField.Contour
import LocalField.EffectiveTable

open LocalField RobustGap
open scoped Matrix.Norms.L2Operator
namespace Additions

noncomputable section

def cap : RatCode := RatCode.frac 1 8191
def radius : ℝ := 452000/2^64
def epsilon : ℝ := 5/10^11

theorem cap_exact : cap.val = 1/2^13 := by norm_num [cap]

theorem fraction_onto (r : ℚ) (h0 : 0 ≤ r) (h1 : r ≤ 1) :
    ∃ c : ℕ, unitFrac c = (r : ℝ) := by
  have hden := r.den_pos
  have he : (r.num : ℚ) / (r.den : ℚ) = r := Rat.num_div_den r
  have hn : 0 ≤ r.num := Rat.num_nonneg.mpr h0
  have hl : (r.num : ℚ) ≤ r.den := by
    have hh : (r.num : ℚ) / r.den ≤ 1 := he.trans_le h1
    exact (div_le_one (by positivity)).mp hh
  have hl' : r.num.toNat ≤ r.den := by
    have : r.num ≤ (r.den : ℤ) := by exact_mod_cast hl
    omega
  refine ⟨Nat.pair r.num.toNat (r.den-1), ?_⟩
  rw [unitFrac_pair _ _ (by omega), show ((r.den-1 : ℕ) : ℝ)+1 = r.den by
    exact_mod_cast (show r.den-1+1 = r.den by omega), Rat.cast_def]
  congr 1
  exact_mod_cast Int.toNat_of_nonneg hn

theorem query_onto (u θ : ℚ) (hu : 1 ≤ u ∧ u ≤ 101/100) (ht : |θ| ≤ 1/2^13) :
    ∃ n : ℕ, scaleAt n.unpair.1 = (u : ℝ) ∧ priceAt cap.val n.unpair.2 = (θ : ℝ) := by
  rw [abs_le] at ht
  obtain ⟨i, hi⟩ := fraction_onto (100*(u-1)) (by linarith) (by linarith)
  obtain ⟨j, hj⟩ := fraction_onto ((2^13*θ+1)/2) (by linarith) (by linarith)
  refine ⟨queryIndex i j, ?_⟩
  rw [unpair_queryIndex, scaleAt, priceAt, hi, hj, cap_exact]
  push_cast
  constructor <;> ring

def cube {d : ℕ} (A F : Table d 3 3) : Material d 3 :=
  ⟨A, 0, F, 1, cap, radius⟩

theorem cube_rescale {d : ℕ} (A F : Table d 3 3) (V : Field d 3) (L i j : ℕ) :
    scaleAt i • anchoredVolume d 3 L (constant ((cube A F).family (queryIndex i j)) + V) =
    anchoredVolume d 3 L (constant (A + priceAt cap.val j • F) + scaleAt i • V) := by
  have hi : scaleAt i ≠ 0 := by linarith [(scaleAt_bounds i).1]
  rw [Material.family_query]
  simpa only [cube, div_one, add_zero, inv_one, one_smul] using
    physicalRescale (cube A F) L (scaleAt i) (priceAt cap.val j) V hi (by simp [cube])

theorem field_comparisons {d : ℕ} (V : Field d 3) (hb : InBall V radius) (v : LatticeSite)
    (u : ℕ) (z : ℂ) (hz : ‖z‖ ≤ 4) :
    ‖scaleAt u • V v‖ < 2475/10^17 ∧ ‖scaleAt u • V v‖ < epsilon / 2000 ∧
    ‖z • V v‖ < 9802/10^17 ∧ ‖z • V v‖ < epsilon / 4 := by
  obtain ⟨b, hb, hv⟩ := hb
  have h := (hv v).trans_lt hb
  obtain ⟨h1,h2⟩ := scaleAt_bounds u
  have hp : ‖scaleAt u • V v‖ < 2475/10^17 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith : 0 ≤ scaleAt u)]
    exact (mul_le_mul h2 h.le (norm_nonneg _) (by norm_num)).trans_lt physicalBudget.1
  have hd : ‖z • V v‖ < 9802/10^17 := by
    rw [norm_smul]
    exact (mul_le_mul hz h.le (norm_nonneg _) (by norm_num)).trans_lt diskBudget.1
  exact ⟨hp, hp.trans physicalBudget.2, hd, hd.trans diskBudget.2⟩

/-- Input from the finite physical construction, in raw units.
The scalar shift is included in A. -/
structure Stencil {d : ℕ} (A F : Table d 3 3) where
  dim : ℕ
  basis : BoxCfg d 3 3 ≃ Fin dim
  baseCode : Fin dim → Fin dim → RatCode × RatCode
  priceCode : Fin dim → Fin dim → RatCode × RatCode
  base : ∀ i j, A (basis.symm i) (basis.symm j) =
    ⟨(baseCode i j).1.val, (baseCode i j).2.val⟩
  price : ∀ i j, F (basis.symm i) (basis.symm j) =
    ⟨(priceCode i j).1.val, (priceCode i j).2.val⟩
  hermitian : ∀ t : ℝ, |t| ≤ cap.val → (A + t • F).IsHermitian
  energy : ∀ (t : ℝ) (ht : |t| ≤ cap.val) i, ∃ s p b : ℝ,
    -15*25100 ≤ s ∧ s ≤ 20*25100 ∧ 0 ≤ p ∧
    p ≤ 8 + 25000 + 75 + 6 + 4 + 1 + 3 + 3 + 5 + 3 + 1 ∧ |b| ≤ 1 ∧
    (hermitian t ht).eigenvalues i = s - 3*25100 + p + b

theorem cube_computable {d : ℕ} (A F : Table d 3 3) (P : Stencil A F) :
    ComputableFamily P.basis (cube A F).family := by
  exact computable_material _ P.basis (RatCode.nat 1) (by simp [cube]) P.baseCode P.priceCode
    (fun i j => by simpa [cube] using P.base i j) P.price

theorem cube_bound {d : ℕ} (A F : Table d 3 3) (P : Stencil A F) (n : ℕ) :
    ((cube A F).family n).IsHermitian ∧ ‖(cube A F).family n‖ ≤ 452000 := by
  let t := priceAt cap.val n.unpair.2
  have ht : |t| ≤ cap.val := abs_le.mpr (priceAt_bounds _ (by rw [cap_exact]; positivity) _)
  have hh := P.hermitian t ht
  have hraw : ‖A + t • F‖ < 452000 := by
    apply (norm_lt_iff_abs_eigenvalues hh (by norm_num : (0 : ℝ) < 452000)).mpr
    intro i
    obtain ⟨s,p,b,hs,hs',hp,hp',hb,he⟩ := P.energy t ht i
    rw [he, abs_lt]
    have hr := hp'.trans_lt rowBudget
    rw [abs_le] at hb
    constructor <;> linarith
  have h1 := (scaleAt_bounds n.unpair.1).1
  have h0 : 0 < scaleAt n.unpair.1 := by linarith
  change ((1/scaleAt n.unpair.1 : ℝ) • (A + 0 + t • F)).IsHermitian ∧
    ‖(1/scaleAt n.unpair.1 : ℝ) • (A + 0 + t • F)‖ ≤ 452000
  rw [add_zero]
  refine ⟨?_, ?_⟩
  · unfold Matrix.IsHermitian
    rw [Matrix.conjTranspose_smul, star_trivial, hh.eq]
  · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < 1/scaleAt n.unpair.1)]
    exact (mul_le_of_le_one_left (norm_nonneg _) ((div_le_one h0).mpr h1)).trans hraw.le

theorem normalized_radius (J : ℝ) (hJ : 0 < J) (hb : J ≤ 452000) :
    1/2^64 ≤ radius/J := by
  rw [le_div_iff₀ hJ, radius]
  linarith

/-- This interface includes the anchored limit, the cut rule and the transfer
from the scaled energies to the actual volume promises. No statement at a tie. -/
structure PriceRoot {d : ℕ} (A F : Table d 3 3) (V : Field d 3) (Q : ℂ → ℂ) : Prop where
  holo : DifferentiableOn ℂ Q (Metric.ball 0 4)
  bounded : ∀ z, ‖z‖ < 4 → ‖Q z‖ ≤ cap.val
  high : ∀ i j, (Q (scaleAt i : ℝ)).re < priceAt cap.val j →
    queryIndex i j ∈ GappedSet (cube A F).family V
  low : ∀ i j, priceAt cap.val j < (Q (scaleAt i : ℝ)).re →
    queryIndex i j ∈ GaplessSet (cube A F).family V

theorem radius_readout {d : ℕ} (A F : Table d 3 3) (V : Field d 3) (Q : ℂ → ℂ)
    (h : PriceRoot A F V Q) (S : ℕ → Bool)
    (hs : IsSeparator S (GappedSet (cube A F).family V) (GaplessSet (cube A F).family V)) :
    ComputableReal (Q 0).re := by
  refine computable_of_separator cap (by rw [cap_exact]; norm_num) Q
    (lagrangeRemainder_of_holomorphic Q _ h.holo h.bounded) S hs.1 ?_
    (fun i j hq => hs.2.1 _ (h.high i j hq)) (fun i j hq => hs.2.2 _ (h.low i j hq))
  intro i
  refine abs_le.mp ((Complex.abs_re_le_norm _).trans (h.bounded _ ?_))
  obtain ⟨hl,hu⟩ := scaleAt_bounds i
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith : 0 ≤ scaleAt i)]
  linarith

theorem every_field {d : ℕ} (A F : Table d 3 3) (P : Stencil A F) (x : ℝ) (C : CleanSeries x)
    (root : ∀ V : Field d 3, HermitianField V → InBall V radius →
      ∃ Q, PriceRoot A F V Q ∧ (Q 0).re = x) :
    ComputableFamily P.basis (cube A F).family ∧
    (∀ n, ((cube A F).family n).IsHermitian) ∧
    (⨆ n, ‖(cube A F).family n‖) ≤ 452000 ∧
    ∀ V : Field d 3, HermitianField V → InBall V (452000/2^64) →
      ¬ HasDecidableSeparator (GappedSet (cube A F).family V) (GaplessSet (cube A F).family V) := by
  refine ⟨cube_computable A F P, fun n => (cube_bound A F P n).1,
    ciSup_le (fun n => (cube_bound A F P n).2), ?_⟩
  rintro V hv hr ⟨S, hs⟩
  obtain ⟨Q, hQ, hx⟩ := root V hv hr
  apply clean_zero_noncomputable C
  rw [← hx]
  exact radius_readout A F V Q hQ S hs

end
end Additions
