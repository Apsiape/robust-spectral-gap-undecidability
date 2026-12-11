import LocalField.StationBounds

namespace LocalField
namespace Banks

open scoped BigOperators

/-- With an injective routing list, the XOR at a destination equals presence
of a contributing source. -/
theorem parity_single_source {α : Type} (sources : Finset α)
    (unique : ∀ x ∈ sources, ∀ y ∈ sources, x = y) :
    sources.card % 2 = 1 ↔ sources.Nonempty := by
  have bound := Finset.card_le_one.mpr unique
  rw [← Finset.card_pos]
  omega

def columnParity {Point Column : Type} [DecidableEq Column]
    (project : Fin 3 → Point → Column) (points : Finset Point) (j : Fin 3) (c : Column) : Prop :=
  (points.filter fun p => project j p = c).card % 2 = 1

/-- The intended point set is the unique minimum-price clean comparison
configuration at the paper's prices. Overflow may be charged separately;
only the demanded columns enter the inequality. -/
theorem comparison_minimum {Point Column : Type} [DecidableEq Point] [DecidableEq Column]
    (project : Fin 3 → Point → Column)
    (intended observed : Finset Point) (failed : Finset (Fin 3 × Column))
    (injective : ∀ j, Set.InjOn (project j) (↑intended : Set Point))
    (unique : ∀ p, (∀ j, (j, project j p) ∈ projectionEntries project intended) → p ∈ intended)
    (charge : ∀ j c, columnParity project observed j c ≠ columnParity project intended j c →
      (j, c) ∈ failed)
    (price : observed.card + 16 * failed.card ≤ intended.card) :
    observed = intended := by
  classical
  let missing := intended \ observed
  let extra := observed \ intended
  have cover : projectionEntries project missing ⊆
      (extra.biUnion (pointHits project intended) ∪ failed) ∪ ∅ := by
    rintro ⟨j, col⟩ h
    obtain ⟨⟨k, p⟩, hp, same⟩ := Finset.mem_image.mp h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj same
    obtain ⟨want, absent⟩ := Finset.mem_sdiff.mp (Finset.mem_product.mp hp).2
    have entry_mem : (k, project k p) ∈ projectionEntries project intended :=
      Finset.mem_image.mpr ⟨(k, p), Finset.mem_product.mpr ⟨Finset.mem_univ _, want⟩, rfl⟩
    by_cases witness : ∃ q ∈ extra, project k q = project k p
    · obtain ⟨q, hq, eq⟩ := witness
      have qHit : (k, project k p) ∈ pointHits project intended q := by
        apply Finset.mem_image.mpr
        exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, eq.symm ▸ entry_mem⟩,
          congrArg (fun a => (k, a)) eq⟩
      exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨q, hq, qHit⟩))
    · have even : ¬ columnParity project observed k (project k p) := by
        have empty : observed.filter (fun q => project k q = project k p) = ∅ := by
          apply Finset.eq_empty_iff_forall_notMem.mpr
          intro q hq
          obtain ⟨seen, eq⟩ := Finset.mem_filter.mp hq
          by_cases qWant : q ∈ intended
          · have e := injective k qWant want eq
            exact absent (e ▸ seen)
          · exact witness ⟨q, Finset.mem_sdiff.mpr ⟨seen, qWant⟩, eq⟩
        simp [columnParity, empty]
      have odd : columnParity project intended k (project k p) := by
        have exactly : intended.filter (fun q => project k q = project k p) = {p} := by
          ext q
          simp only [Finset.mem_filter, Finset.mem_singleton]
          exact ⟨fun ⟨seen, eq⟩ => injective k seen want eq,
            by rintro rfl; exact ⟨want, rfl⟩⟩
        simp [columnParity, exactly]
      have defect : columnParity project observed k (project k p) ≠
          columnParity project intended k (project k p) := fun h => even (h.symm ▸ odd)
      exact Finset.mem_union_left _ (Finset.mem_union_right _ (charge _ _ defect))
  have hamming := threeProjection_hamming project intended missing extra failed ∅
    (fun j p hp q hq eq => injective j (Finset.mem_sdiff.mp hp).1 (Finset.mem_sdiff.mp hq).1 eq)
    (fun _ hp => (Finset.mem_sdiff.mp hp).2) unique cover
  have iCard := Finset.card_sdiff_add_card_inter intended observed
  have oCard := Finset.card_sdiff_add_card_inter observed intended
  change missing.card + (intended ∩ observed).card = intended.card at iCard
  change extra.card + (observed ∩ intended).card = observed.card at oCard
  rw [Finset.inter_comm observed intended] at oCard
  have extraEmpty : extra.card = 0 := by simp only [Finset.card_empty, Nat.add_zero] at hamming; omega
  have missingEmpty : missing.card = 0 := by simp only [Finset.card_empty, Nat.add_zero] at hamming; omega
  apply Finset.Subset.antisymm
  · exact Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp extraEmpty)
  · exact Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp missingEmpty)

end Banks
end LocalField

