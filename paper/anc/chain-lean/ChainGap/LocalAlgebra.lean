import ChainGap.Finite
import Mathlib.LinearAlgebra.Matrix.Kronecker

/-! Local identities used in moving a disabled-wire factor to a covering
endpoint, and in collecting the six pad contributions. -/
namespace ChainGap
open scoped Kronecker

/-- A rank-one factor, or any other map on the disabled register, commutes
past a retained operation on its complementary registers. -/
theorem factorCommutes {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (A : Matrix α α ℂ) (B : Matrix β β ℂ) :
    (A ⊗ₖ (1 : Matrix β β ℂ)) * ((1 : Matrix α α ℂ) ⊗ₖ B) =
      ((1 : Matrix α α ℂ) ⊗ₖ B) * (A ⊗ₖ (1 : Matrix β β ℂ)) := by
  rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
  simp

/-- The same exchange across each member of a word on the complementary
registers. Its length need not be bounded by the fault count. -/
theorem factorCommutesWord {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (A : Matrix α α ℂ) (word : List (Matrix β β ℂ)) :
    (A ⊗ₖ (1 : Matrix β β ℂ)) * (word.map (fun B => (1 : Matrix α α ℂ) ⊗ₖ B)).prod =
      (word.map (fun B => (1 : Matrix α α ℂ) ⊗ₖ B)).prod * (A ⊗ₖ (1 : Matrix β β ℂ)) := by
  induction word with
  | nil => simp
  | cons B word ih =>
    simp only [List.map_cons, List.prod_cons]
    rw [← mul_assoc, factorCommutes A B, mul_assoc, ih, ← mul_assoc]

def wrongSites (L : ℕ) (site : ℕ → SiteKind) : Finset ℕ :=
  (Finset.range L).filter fun i => site i ≠ prescribedKind L i

theorem padWrongSites (L : ℕ) (site : ℕ → SiteKind) (hL : 7 ≤ L) :
    ((wrongSites L site).card : ℤ) ≤ ∑ i ∈ Finset.range L, padCost L i (site i) := by
  classical
  unfold wrongSites
  simp only [Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  apply Finset.sum_le_sum
  intro i hi
  obtain ⟨good,bad⟩ := padField L i hL (Finset.mem_range.mp hi) (site i)
  split_ifs with h
  · exact bad h
  · rw [good (not_not.mp h)]

/-- The shift distributed across the first and last three positions has
total exactly six. -/
theorem padShift (L : ℕ) (hL : 7 ≤ L) :
    (∑ i ∈ Finset.range L, (if i < 3 then 1 else if L ≤ i + 3 then 1 else 0) : ℤ) = 6 := by
  have hf : (Finset.range L).filter (fun i => i < 3) = Finset.range 3 := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  have ht : (Finset.range L).filter (fun i => L ≤ i + 3) = Finset.Ico (L - 3) L := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
    omega
  have hsum : (∑ i ∈ Finset.range L, (if i < 3 then 1 else if L ≤ i + 3 then 1 else 0) : ℤ) =
      (∑ i ∈ Finset.range L, (if i < 3 then 1 else 0) : ℤ) +
        (∑ i ∈ Finset.range L, (if L ≤ i + 3 then 1 else 0) : ℤ) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    have disjoint : i < 3 → ¬ L ≤ i + 3 := by omega
    by_cases h : i < 3
    · simp [h, disjoint h]
    · simp [h]
  rw [hsum, ← Finset.sum_filter, ← Finset.sum_filter, hf, ht]
  simp [Nat.card_Ico, show L - (L - 3) = 3 by omega]

end ChainGap
