import RobustGap.DefsC3b

/-!
# C3b: the compiled two-counter machine has finite control (`TwoCounterFiniteControl`)

The roles of `godelProg P ℓ c` carry natural-number parameters (the label `pc`, the batch counter
`j`, the remainder `ρ`), but only finitely many of them are ever used: `roleSet P ℓ c` collects the
roles of each macro, with `pc < P.length`, `ρ ≤ ℓ_r`, and `j ≤ c·ℓ_r` (`j ≤ c` in the batches of
`c`), together with the two stops. It is finite, contains the start role, and is closed under the
transitions of the compiled program.
-/

namespace RobustGap

/-- The roles of the macro of the register instruction at label `pc`. -/
def rolesAt (P : RegProg) (ℓ : ℕ → ℕ) (c pc : ℕ) : Set GRole :=
  match P[pc]? with
  | some (.inc r _) =>
    {GRole.entry pc, GRole.restore pc, GRole.chkB pc, GRole.mulDec pc, GRole.backDec pc,
      GRole.backInc pc} ∪ GRole.mulInc pc '' Set.Iic (c * ℓ r)
  | some (.decjz r _ _) =>
    {GRole.entry pc, GRole.restore pc, GRole.chkB pc, GRole.divInc pc, GRole.okDec pc} ∪
      GRole.divDec pc '' Set.Iic (ℓ r) ∪ GRole.zDec pc '' Set.Iic (ℓ r) ∪
      GRole.okInc pc '' Set.Iic c ∪
      (fun x : ℕ × ℕ => GRole.zInc pc x.1 x.2) '' (Set.Iic (ℓ r) ×ˢ Set.Iic (c * ℓ r)) ∪
      (fun x : ℕ × ℕ => GRole.zApp pc x.1 x.2) '' (Set.Iic (ℓ r) ×ˢ Set.Iic (c * ℓ r))
  | none => ∅

/-- All roles of the compiled machine. -/
def roleSet (P : RegProg) (ℓ : ℕ → ℕ) (c : ℕ) : Set GRole :=
  {GRole.accept, GRole.reject} ∪ ⋃ pc ∈ Set.Iio P.length, rolesAt P ℓ c pc

theorem rolesAt_finite (P : RegProg) (ℓ : ℕ → ℕ) (c pc : ℕ) : (rolesAt P ℓ c pc).Finite := by
  unfold rolesAt
  split
  · exact (Set.toFinite _).union ((Set.finite_Iic _).image _)
  · exact (((((Set.toFinite _).union ((Set.finite_Iic _).image _)).union
      ((Set.finite_Iic _).image _)).union ((Set.finite_Iic _).image _)).union
      (((Set.finite_Iic _).prod (Set.finite_Iic _)).image _)).union
      (((Set.finite_Iic _).prod (Set.finite_Iic _)).image _)
  · exact Set.finite_empty

theorem roleSet_finite (P : RegProg) (ℓ : ℕ → ℕ) (c : ℕ) : (roleSet P ℓ c).Finite :=
  (Set.toFinite _).union ((Set.finite_Iio _).biUnion fun pc _ => rolesAt_finite P ℓ c pc)

theorem mem_roleSet {P : RegProg} {ℓ : ℕ → ℕ} {c pc : ℕ} {q : GRole} (hpc : pc < P.length)
    (h : q ∈ rolesAt P ℓ c pc) : q ∈ roleSet P ℓ c :=
  Or.inr (Set.mem_biUnion hpc h)

theorem gotoRole_mem_roleSet (P : RegProg) (ℓ : ℕ → ℕ) (c l : ℕ) :
    gotoRole P l ∈ roleSet P ℓ c := by
  unfold gotoRole
  split_ifs with hl
  · apply mem_roleSet hl
    obtain ⟨ins, hins⟩ : ∃ ins, P[l]? = some ins := ⟨_, List.getElem?_eq_getElem hl⟩
    unfold rolesAt
    rw [hins]
    cases ins <;> simp
  · exact Or.inl (by simp)

/-- Every successor remains in the explicitly enumerated finite set. -/
theorem roleSet_closed (P : RegProg) (ℓ : ℕ → ℕ) (c : ℕ) :
    ∀ q ∈ roleSet P ℓ c, ∀ q' ∈ (godelProg P ℓ c q).targets, q' ∈ roleSet P ℓ c := by
  intro q hq q' hq'
  have hstop : ∀ x, x = GRole.accept ∨ x = GRole.reject → x ∈ roleSet P ℓ c := by
    rintro x (rfl | rfl) <;> exact Or.inl (by simp)
  rcases hq with hq | hq
  · rcases hq with rfl | rfl <;> simp [godelProg, CMInstr.targets] at hq'
  · obtain ⟨pc, hpc, hq⟩ := Set.mem_iUnion₂.1 hq
    have hpc' : pc < P.length := hpc
    obtain ⟨ins, hins⟩ : ∃ ins, P[pc]? = some ins := ⟨_, List.getElem?_eq_getElem hpc'⟩
    have hgo : ∀ l, gotoRole P l ∈ roleSet P ℓ c := gotoRole_mem_roleSet P ℓ c
    unfold rolesAt at hq
    rw [hins] at hq
    cases ins with
    | inc r l =>
      have hin : ∀ x, x ∈ rolesAt P ℓ c pc ↔ x ∈ ({GRole.entry pc, GRole.restore pc,
          GRole.chkB pc, GRole.mulDec pc, GRole.backDec pc, GRole.backInc pc} : Set GRole) ∪
          GRole.mulInc pc '' Set.Iic (c * ℓ r) := fun x => by unfold rolesAt; rw [hins]
      simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_image,
        Set.mem_Iic] at hq
      rcases hq with (rfl | rfl | rfl | rfl | rfl | rfl) | ⟨j, hj, rfl⟩
      · -- entry
        simp only [godelProg, CMInstr.targets, List.mem_cons, List.not_mem_nil, or_false] at hq'
        rcases hq' with rfl | rfl
        · exact mem_roleSet hpc' ((hin _).2 (by simp))
        · exact hstop _ (by simp)
      · -- restore
        simp only [godelProg, CMInstr.targets, List.mem_cons, List.not_mem_nil, or_false] at hq'
        subst hq'
        exact mem_roleSet hpc' ((hin _).2 (by simp))
      · -- chkB
        simp only [godelProg, hins, CMInstr.targets, List.mem_cons, List.not_mem_nil,
          or_false] at hq'
        rcases hq' with rfl | rfl
        · exact hstop _ (by simp)
        · exact mem_roleSet hpc' ((hin _).2 (by simp))
      · -- mulDec
        simp only [godelProg, CMInstr.targets, List.mem_cons, List.not_mem_nil, or_false] at hq'
        rcases hq' with rfl | rfl
        · exact mem_roleSet hpc' ((hin _).2 (by simp))
        · exact mem_roleSet hpc' ((hin _).2 (by simp))
      · -- backDec
        simp only [godelProg, hins, CMInstr.targets, List.mem_cons, List.not_mem_nil,
          or_false] at hq'
        rcases hq' with rfl | rfl
        · exact mem_roleSet hpc' ((hin _).2 (by simp))
        · exact hgo _
      · -- backInc
        simp only [godelProg, CMInstr.targets, List.mem_cons, List.not_mem_nil, or_false] at hq'
        subst hq'
        exact mem_roleSet hpc' ((hin _).2 (by simp))
      · -- mulInc
        simp only [godelProg, hins, CMInstr.targets, List.mem_cons, List.not_mem_nil,
          or_false] at hq'
        subst hq'
        split_ifs with h
        · exact mem_roleSet hpc' ((hin _).2 (by simp; omega))
        · exact mem_roleSet hpc' ((hin _).2 (by simp))
    | decjz r l lz =>
      have hin : ∀ x, x ∈ rolesAt P ℓ c pc ↔ x ∈
          ({GRole.entry pc, GRole.restore pc, GRole.chkB pc, GRole.divInc pc, GRole.okDec pc} :
            Set GRole) ∪
          GRole.divDec pc '' Set.Iic (ℓ r) ∪ GRole.zDec pc '' Set.Iic (ℓ r) ∪
          GRole.okInc pc '' Set.Iic c ∪
          (fun x : ℕ × ℕ => GRole.zInc pc x.1 x.2) '' (Set.Iic (ℓ r) ×ˢ Set.Iic (c * ℓ r)) ∪
          (fun x : ℕ × ℕ => GRole.zApp pc x.1 x.2) '' (Set.Iic (ℓ r) ×ˢ Set.Iic (c * ℓ r)) :=
        fun x => by unfold rolesAt; rw [hins]
      simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_image,
        Set.mem_Iic, Set.mem_prod, Prod.exists] at hq
      rcases hq with (((((rfl | rfl | rfl | rfl | rfl) | ⟨ρ, hρ, rfl⟩) | ⟨ρ, hρ, rfl⟩) |
        ⟨j, hj, rfl⟩) | ⟨ρ, j, ⟨hρ, hj⟩, rfl⟩) | ⟨ρ, j, ⟨hρ, hj⟩, rfl⟩
      · -- entry
        simp only [godelProg, CMInstr.targets, List.mem_cons, List.not_mem_nil, or_false] at hq'
        rcases hq' with rfl | rfl
        · exact mem_roleSet hpc' ((hin _).2 (by simp))
        · exact hstop _ (by simp)
      · -- restore
        simp only [godelProg, CMInstr.targets, List.mem_cons, List.not_mem_nil, or_false] at hq'
        subst hq'
        exact mem_roleSet hpc' ((hin _).2 (by simp))
      · -- chkB
        simp only [godelProg, hins, CMInstr.targets, List.mem_cons, List.not_mem_nil,
          or_false] at hq'
        rcases hq' with rfl | rfl
        · exact hstop _ (by simp)
        · exact mem_roleSet hpc' ((hin _).2 (by simp))
      · -- divInc
        simp only [godelProg, CMInstr.targets, List.mem_cons, List.not_mem_nil, or_false] at hq'
        subst hq'
        exact mem_roleSet hpc' ((hin _).2 (by simp))
      · -- okDec
        simp only [godelProg, hins, CMInstr.targets, List.mem_cons, List.not_mem_nil,
          or_false] at hq'
        rcases hq' with rfl | rfl
        · exact mem_roleSet hpc' ((hin _).2 (by simp))
        · exact hgo _
      · -- divDec
        simp only [godelProg, hins, CMInstr.targets, List.mem_cons, List.not_mem_nil,
          or_false] at hq'
        rcases hq' with rfl | rfl
        · split_ifs with h
          · exact mem_roleSet hpc' ((hin _).2 (by simp; omega))
          · exact mem_roleSet hpc' ((hin _).2 (by simp))
        · split_ifs with h
          · exact mem_roleSet hpc' ((hin _).2 (by simp))
          · exact mem_roleSet hpc' ((hin _).2 (by simp; omega))
      · -- zDec
        simp only [godelProg, CMInstr.targets, List.mem_cons, List.not_mem_nil, or_false] at hq'
        rcases hq' with rfl | rfl
        · exact mem_roleSet hpc' ((hin _).2 (by simp; omega))
        · exact mem_roleSet hpc' ((hin _).2 (by simp; omega))
      · -- okInc
        simp only [godelProg, CMInstr.targets, List.mem_cons, List.not_mem_nil, or_false] at hq'
        subst hq'
        split_ifs with h
        · exact mem_roleSet hpc' ((hin _).2 (by simp; omega))
        · exact mem_roleSet hpc' ((hin _).2 (by simp))
      · -- zInc
        simp only [godelProg, hins, CMInstr.targets, List.mem_cons, List.not_mem_nil,
          or_false] at hq'
        subst hq'
        split_ifs with h
        · exact mem_roleSet hpc' ((hin _).2 (by simp; omega))
        · exact mem_roleSet hpc' ((hin _).2 (by simp; omega))
      · -- zApp
        simp only [godelProg, hins, CMInstr.targets, List.mem_cons, List.not_mem_nil,
          or_false] at hq'
        subst hq'
        split_ifs with h
        · have hle : c * ρ ≤ c * ℓ r := Nat.mul_le_mul_left c hρ
          exact mem_roleSet hpc' ((hin _).2 (by simp; omega))
        · exact hgo _

theorem twoCounterFiniteControl_proof : TwoCounterFiniteControl := by
  intro P ℓ c
  exact ⟨roleSet P ℓ c, roleSet_finite P ℓ c, gotoRole_mem_roleSet P ℓ c 0, roleSet_closed P ℓ c⟩

end RobustGap
