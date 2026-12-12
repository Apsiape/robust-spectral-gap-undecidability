import Additions.Counts

open LocalField RobustGap Classical
open scoped Matrix.Norms.L2Operator
namespace Additions
noncomputable section

def walk (j : ℕ) : ℕ → Option (ℕ × ℕ × ℕ)
  | 0 => some (0,0,0)
  | t+1 => (walk j t).bind (cmStep (twoCounterInstruction j))

theorem walk_reaches (j : ℕ) (x : ℕ × ℕ × ℕ) :
    StateTransition.Reaches (cmStep (twoCounterInstruction j)) (0,0,0) x ↔
      ∃ t, walk j t = some x := by
  constructor
  · intro h
    induction h with
    | refl => exact ⟨0,rfl⟩
    | tail _ step ih =>
      obtain ⟨t,ht⟩ := ih
      refine ⟨t+1, ?_⟩
      rw [walk,ht]
      exact step
  · rintro ⟨t,ht⟩
    induction t generalizing x with
    | zero =>
      rw [walk, Option.some.injEq] at ht
      subst x
      exact Relation.ReflTransGen.refl
    | succ t ih =>
      rw [walk] at ht
      cases hs : walk j t with
      | none => simp [hs] at ht
      | some y =>
        rw [hs] at ht
        exact (ih y hs).tail ht

def stops (j t : ℕ) : Prop :=
  ∃ q a b, walk j t = some (q,a,b) ∧ twoCounterInstruction j q = CMInstr.accept

theorem stops_iff (j : ℕ) : (∃ t, stops j t) ↔ physicalBlankHalts j := by
  constructor
  · rintro ⟨t,q,a,b,h,ha⟩
    exact ⟨q,a,b,(walk_reaches _ _).mpr ⟨t,h⟩,ha⟩
  · rintro ⟨q,a,b,h,ha⟩
    obtain ⟨t,ht⟩ := (walk_reaches _ _).mp h
    exact ⟨t,q,a,b,ht,ha⟩

def optionalN (B c j t : ℕ) : ℕ := B^(2*(2^j*(2*t+1))+1+c)

def optionalCount (B c j : ℕ) : ℕ :=
  if h : ∃ t, stops j t then replicas (optionalN B c j (Nat.find h)) else 0

theorem optional_spec (B c j : ℕ) :
    optionalCount B c j ≤ 2 ∧ (0 < optionalCount B c j ↔ physicalBlankHalts j) := by
  rw [← stops_iff, optionalCount]
  split
  · rename_i h
    exact ⟨(replicas_range _).2, fun _ => h, fun _ => (replicas_range _).1⟩
  · rename_i h
    simp [h]

/-- Clean equation with the actual two-counter tape, octave, replication and first stop.
The decomposition of the limiting spectral difference is the analytic premise. -/
structure Equation (B c : ℕ) (x : ℝ) where
  base : 1 < B
  δ : ℕ → ℝ
  ordinary : ℝ
  bounds : Splitting δ
  fixedSum : HasSum (fun K => (countAt B c K : ℝ) * δ K) ordinary
  sparseSum : HasSum (fun j => (optionalCount B c j : ℝ) * δ (lengthAt j)) (x-ordinary)

def toSeries {B c : ℕ} {x : ℝ} (E : Equation B c x) : CleanSeries x :=
  ⟨E.δ, countAt B c, optionalCount B c, E.ordinary, E.bounds, computable_countAt B c,
    fun K => (count_range B c K).1, fun j => (optional_spec B c j).1,
    fun j => (optional_spec B c j).2, E.fixedSum, E.sparseSum⟩

theorem equation_noncomputable (B c : ℕ) (x : ℝ) (E : Equation B c x) : ¬ ComputableReal x :=
  clean_zero_noncomputable (toSeries E)

theorem radius_three_dimensional {d : ℕ} (A F : Table d 3 3) (P : Stencil A F)
    (B c : ℕ) (x : ℝ) (E : Equation B c x)
    (root : ∀ V : Field d 3, HermitianField V → InBall V radius →
      ∃ Q, PriceRoot A F V Q ∧ (Q 0).re = x) :
    ComputableFamily P.basis (orderedCube A F) ∧
    (∀ n, (orderedCube A F n).IsHermitian) ∧
    (⨆ n, ‖orderedCube A F n‖) ≤ 452000 ∧
    ∀ V : Field d 3, HermitianField V → InBall V (452000/2^64) →
      ¬ HasDecidableSeparator (GappedSet (orderedCube A F) V) (GaplessSet (orderedCube A F) V) :=
  ordered_field A F P x (toSeries E) root

end
end Additions
