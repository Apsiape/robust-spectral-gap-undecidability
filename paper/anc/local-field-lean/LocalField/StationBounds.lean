import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open scoped BigOperators

namespace LocalField

section Projections

variable {Point Column : Type} [DecidableEq Column]

def projectionEntries (project : Fin 3 → Point → Column) (points : Finset Point) :
    Finset (Fin 3 × Column) :=
  (Finset.univ ×ˢ points).image (fun p : Fin 3 × Point => (p.1, project p.1 p.2))

def pointHits (project : Fin 3 → Point → Column) (intended : Finset Point)
    (p : Point) : Finset (Fin 3 × Column) :=
  (Finset.univ.filter fun j => (j, project j p) ∈ projectionEntries project intended).image
    (fun j => (j, project j p))

private theorem projectionEntries_card (project : Fin 3 → Point → Column) (missing : Finset Point)
    (injective : ∀ j, Set.InjOn (project j) (↑missing : Set Point)) :
    (projectionEntries project missing).card = 3 * missing.card := by
  unfold projectionEntries
  rw [Finset.card_image_of_injOn]
  · simp [Finset.card_product]
  · intro p hp q hq he
    obtain ⟨j, p⟩ := p
    obtain ⟨i, q⟩ := q
    have hj : j = i := congrArg Prod.fst he
    subst i
    have hp' : p ∈ missing := (Finset.mem_product.mp hp).2
    have hq' : q ∈ missing := (Finset.mem_product.mp hq).2
    exact congrArg (fun r => (j, r)) (injective j hp' hq' (congrArg Prod.snd he))

private theorem pointHits_card (project : Fin 3 → Point → Column) (intended : Finset Point)
    (unique : ∀ p, (∀ j, (j, project j p) ∈ projectionEntries project intended) → p ∈ intended)
    {p : Point} (wrong : p ∉ intended) : (pointHits project intended p).card ≤ 2 := by
  have hsub : (Finset.univ.filter fun j => (j, project j p) ∈ projectionEntries project intended) ⊂
      (Finset.univ : Finset (Fin 3)) := by
    refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _, ?_⟩
    intro eq
    apply wrong (unique p fun j => ?_)
    have hj : j ∈ (Finset.univ.filter fun j => (j, project j p) ∈ projectionEntries project intended) :=
      eq.symm ▸ Finset.mem_univ j
    exact (Finset.mem_filter.mp hj).2
  have hs := Finset.card_lt_card hsub
  have hi := Finset.card_image_le (s := Finset.univ.filter
    fun j => (j, project j p) ∈ projectionEntries project intended)
    (f := fun j => (j, project j p))
  simp at hs
  unfold pointHits
  omega

end Projections

/-- The incidence count behind the three-projection Hamming bound. The cover hypothesis
records the failed demands or parity errors supplied by the comparison banks. -/
theorem threeProjection_hamming {Point Column : Type} [DecidableEq Column]
    (project : Fin 3 → Point → Column)
    (intended missing extra : Finset Point) (failures errors : Finset (Fin 3 × Column))
    (injective : ∀ j, Set.InjOn (project j) (↑missing : Set Point))
    (wrong : ∀ p ∈ extra, p ∉ intended)
    (unique : ∀ p, (∀ j, (j, project j p) ∈ projectionEntries project intended) → p ∈ intended)
    (cover : projectionEntries project missing ⊆
      (extra.biUnion (pointHits project intended) ∪ failures) ∪ errors) :
    3 * missing.card ≤ 2 * extra.card + failures.card + errors.card := by
  have hc := Finset.card_le_card cover
  rw [projectionEntries_card project missing injective] at hc
  have h1 := Finset.card_union_le (extra.biUnion (pointHits project intended) ∪ failures) errors
  have h2 := Finset.card_union_le (extra.biUnion (pointHits project intended)) failures
  have h3 := Finset.card_biUnion_le (s := extra) (t := pointHits project intended)
  have h4 : (∑ p ∈ extra, (pointHits project intended p).card) ≤ ∑ _p ∈ extra, 2 :=
    Finset.sum_le_sum (fun p hp => pointHits_card project intended unique (wrong p hp))
  simp at h4
  omega

theorem ordinaryTier_bound (D E U : ℚ) (hD : 0 ≤ D) (hU : 0 ≤ U)
    (errors : E ≤ D + 6 * U) : (D + E) / 8 - 8 * U ≤ D := by linarith

theorem comparisonTier_bound (D E U missing extra : ℚ)
    (hD : 0 ≤ D) (hU : 0 ≤ U) (hw : 0 ≤ extra)
    (cover : 3 * missing ≤ 2 * extra + D + 6 * U)
    (errors : E ≤ missing + extra + D) :
    (D + E) / 8 - 8 * U ≤ extra - missing + 16 * D := by linarith

def priorErrors (E : ℕ → ℚ) (r : ℕ) : ℚ := ∑ s ∈ Finset.range r, E s

private theorem tierWeight_succ (B : ℚ) (n : ℕ) (f : ℕ → ℚ) :
    (∑ r ∈ Finset.range (n + 2), B ^ (n + 1 - r) * f r) =
      B * (∑ r ∈ Finset.range (n + 1), B ^ (n - r) * f r) + f (n + 1) := by
  rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, one_mul, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro r hr
  have hr' := Finset.mem_range.mp hr
  rw [show n + 1 - r = (n - r) + 1 by omega, pow_succ]
  ring

/-- Exact weighted summation of earlier-tier debits. The unused final debit is the
unweighted sum of all errors through the last tier. -/
theorem cascade_debits (B : ℚ) (n : ℕ) (E : ℕ → ℚ) :
    (∑ r ∈ Finset.range (n + 1), B ^ (n - r) * E r) =
      (B - 1) * (∑ r ∈ Finset.range (n + 1), B ^ (n - r) * priorErrors E r) +
        priorErrors E (n + 1) := by
  induction n with
  | zero => simp [priorErrors]
  | succ n ih =>
    rw [tierWeight_succ B n E, tierWeight_succ B n (priorErrors E), ih]
    rw [show priorErrors E (n + 2) = priorErrors E (n + 1) + E (n + 1) by
      exact Finset.sum_range_succ E (n + 1)]
    ring

/-- The paper's base 65,536 leaves at least one sixteenth of the weighted violations
after the upstream debits, uniformly for a finite number of tiers. -/
theorem cascade_tier_bound (n : ℕ) (D E cost : ℕ → ℚ)
    (hD : ∀ r, 0 ≤ D r) (hE : ∀ r, 0 ≤ E r)
    (h : ∀ r, (D r + E r) / 8 - 8 * priorErrors E r ≤ cost r) :
    (∑ r ∈ Finset.range (n + 1), (65536 : ℚ) ^ (n - r) * (D r + E r)) / 16 ≤
      ∑ r ∈ Finset.range (n + 1), (65536 : ℚ) ^ (n - r) * cost r := by
  let W (r : ℕ) : ℚ := (65536 : ℚ) ^ (n - r)
  let N : Finset ℕ := Finset.range (n + 1)
  have charge := cascade_debits (65536 : ℚ) n E
  rw [show (65536 : ℚ) - 1 = 65535 by norm_num] at charge
  change (∑ r ∈ N, W r * E r) = 65535 * (∑ r ∈ N, W r * priorErrors E r) +
    priorErrors E (n + 1) at charge
  have upstream : 0 ≤ priorErrors E (n + 1) := Finset.sum_nonneg fun r _ => hE r
  have wd : 0 ≤ ∑ r ∈ N, W r * D r :=
    Finset.sum_nonneg fun r _ => mul_nonneg (by positivity) (hD r)
  have we : 0 ≤ ∑ r ∈ N, W r * E r :=
    Finset.sum_nonneg fun r _ => mul_nonneg (by positivity) (hE r)
  have hu : 0 ≤ ∑ r ∈ N, W r * priorErrors E r :=
    Finset.sum_nonneg fun r _ => mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => hE i)
  have hcharge : 8 * (∑ r ∈ N, W r * priorErrors E r) ≤ (∑ r ∈ N, W r * E r) / 16 :=
    by linarith
  change (∑ r ∈ N, W r * (D r + E r)) / 16 ≤ ∑ r ∈ N, W r * cost r
  have heq :
      (∑ r ∈ N, W r * ((D r + E r) / 8 - 8 * priorErrors E r)) =
        ((∑ r ∈ N, W r * D r) + ∑ r ∈ N, W r * E r) / 8 -
          8 * ∑ r ∈ N, W r * priorErrors E r := by
    calc
      _ = ∑ r ∈ N, ((1/8 : ℚ) * (W r * D r + W r * E r) -
          8 * (W r * priorErrors E r)) := by
        apply Finset.sum_congr rfl
        intro r hr
        ring
      _ = _ := by
        simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_add_distrib]
        ring
  have hn : (∑ r ∈ N, W r * (D r + E r)) =
      (∑ r ∈ N, W r * D r) + ∑ r ∈ N, W r * E r := by
    simp only [mul_add, Finset.sum_add_distrib]
  rw [hn]
  have hc : ((∑ r ∈ N, W r * D r) + ∑ r ∈ N, W r * E r) / 8 -
        8 * ∑ r ∈ N, W r * priorErrors E r ≤ ∑ r ∈ N, W r * cost r := by
    rw [← heq]
    exact Finset.sum_le_sum fun r _ => mul_le_mul_of_nonneg_left (h r) (by positivity)
  linarith

end LocalField
