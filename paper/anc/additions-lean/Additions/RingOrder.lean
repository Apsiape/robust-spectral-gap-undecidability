import Additions.Height
import Additions.Rings

open LocalField RobustGap
open scoped Matrix.Norms.L2Operator
namespace Additions
noncomputable section

theorem unitList_infinite {q R D : ℕ} (e : BoxCfg q R 1 ≃ Fin D) (hq : 0 < q) :
    (Set.range (unitList e)).Infinite := by
  let z : BoxCfg q R 1 := fun _ => ⟨0,hq⟩
  let : Nonempty (BoxCfg q R 1) := ⟨z⟩
  let f (i : ℕ) := (1 / ((i:ℝ)+2)) • (1 : Table q R 1)
  have hi : Function.Injective f := by
    intro i j h
    have hs := congrArg (fun X : Table q R 1 => (X z z).re) h
    simp only [f, Matrix.smul_apply, Matrix.one_apply_eq, Complex.smul_re, Complex.one_re, smul_eq_mul] at hs
    simp at hs
    exact hs
  apply (Set.infinite_range_of_injective hi).mono
  rintro _ ⟨i,rfl⟩
  apply (unitList_spec e _).mpr
  refine ⟨Matrix.isHermitian_one.smul (by simp [IsSelfAdjoint]), ?_, ?_⟩
  · intro x y
    by_cases h : x = y
    · subst y
      refine ⟨1 / ((i:ℚ)+2),0,?_⟩
      simp [f, Complex.real_smul]
    · exact ⟨0,0, by simp [f, Matrix.one_apply_ne h]⟩
  · unfold f
    rw [norm_smul, norm_one, mul_one, Real.norm_eq_abs, abs_of_pos (by positivity)]
    exact (div_lt_one (by positivity)).mpr (by linarith [(Nat.cast_nonneg (α := ℝ) i)])

theorem unitList_cover {q R D : ℕ} (e : BoxCfg q R 1 ≃ Fin D) (i : ℕ) :
    ∃ h, unitList e i ∈ (heightStage D h).map (unitList e) := by
  obtain ⟨hh,hr,hn⟩ := (unitList_spec e _).mp ⟨i,rfl⟩
  obtain ⟨N,hN,hi⟩ := exists_common_den _ hr
  refine ⟨N,(heightStage_exact e _ N).mpr ⟨hh,hr,hn,fun x y => ?_⟩⟩
  exact ⟨⟨N,hN,le_rfl,(hi x y).1⟩,⟨N,hN,le_rfl,(hi x y).2⟩⟩

def tableOrder {q R D : ℕ} (e : BoxCfg q R 1 ≃ Fin D) (hq : 0 < q) : Listing (unitList e) :=
  ⟨heightStage D, primrec_heightStage D, unitList_eq e, unitList_cover e, unitList_infinite e hq⟩

def orderedTable {q R D : ℕ} (e : BoxCfg q R 1 ≃ Fin D) (hq : 0 < q) (n : ℕ) :=
  unitList e ((tableOrder e hq).code n)

theorem ordered_membership {q R D : ℕ} (e : BoxCfg q R 1 ≃ Fin D) (hq : 0 < q)
    (X : Table q R 1) :
    (∃! n, orderedTable e hq n = X) ↔ X.IsHermitian ∧ IsRationalTable X ∧ ‖X‖ < 1 := by
  rw [← unitList_spec e X]
  constructor
  · rintro ⟨n,h,_⟩
    exact ⟨_,h⟩
  · rintro ⟨n,rfl⟩
    obtain ⟨f,_,hf⟩ := (tableOrder e hq).translation
    exact ⟨f n,hf n,fun i hi => (tableOrder e hq).injective (hi.trans (hf n).symm)⟩

theorem ordered_rings {q R D : ℕ} (e : BoxCfg q R 1 ≃ Fin D) (hq : 0 < q) (P : Powers)
    (I : Delayed) (lam : ℚ) (A : ℕ → Table q R 1) (T : ToleranceBalls e P I lam A) :
    ComputableFamily e (orderedTable e hq) ∧
    (∀ n, (orderedTable e hq n).IsHermitian ∧ IsRationalTable (orderedTable e hq n) ∧
      ‖orderedTable e hq n‖ < 1) ∧
    ∀ V : Table q R 1, V.IsHermitian → ‖V‖ < 1/8 →
      ¬ HasDecidableSeparator (gappedSetVia (ringVolume q R) (orderedTable e hq) V)
        (gaplessSetVia (ringVolume q R) (orderedTable e hq) V) := by
  obtain ⟨hc,hh,hn⟩ := periodic_family e P I lam A T
  refine ⟨family_reindex _ _ hc _ (tableOrder e hq).computable_code, fun n => hh _, ?_⟩
  rintro V hv hr ⟨S,hs,hg,hl⟩
  obtain ⟨f,hf,he⟩ := (tableOrder e hq).translation
  have heq (n : ℕ) : orderedTable e hq (f n) = unitList e n := he n
  apply hn V hv hr
  refine ⟨S ∘ f, hs.comp hf, fun i hi => hg (f i) ?_, fun i hi => hl (f i) ?_⟩
  · change Gapped (fun L => ringVolume q R L (orderedTable e hq (f i) + V))
    rw [heq]
    exact hi
  · change Gapless (fun L => ringVolume q R L (orderedTable e hq (f i) + V))
    rw [heq]
    exact hi

end
end Additions
