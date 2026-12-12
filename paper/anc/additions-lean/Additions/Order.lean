import LocalField.Rational

namespace Additions
open Classical
noncomputable section

/-- A terminating inverse search on a computable presentation. -/
theorem computable_search (p : ℕ → ℕ → Prop) (hp : ComputablePred (Function.uncurry p))
    (hex : ∀ n, ∃ i, p n i) : ∃ f, Computable f ∧ ∀ n, p n (f n) := by
  rw [ComputablePred.computable_iff] at hp
  obtain ⟨b,hb,he⟩ := hp
  let test (n i : ℕ) := Part.some (b (n,i))
  have hd (n : ℕ) : (Nat.rfind (test n)).Dom := by
    obtain ⟨i,hi⟩ := hex n
    have h : p n i = (b (n,i) = true) := congrFun he (n,i)
    refine Nat.rfind_dom'.mpr ⟨i, ?_, fun _ => trivial⟩
    exact Part.mem_some_iff.mpr (h.mp hi).symm
  have htest : Partrec₂ test := (show Computable₂ (fun n i : ℕ => b (n,i)) from hb).partrec₂
  refine ⟨fun n => (Nat.rfind (test n)).get (hd n),
    (Partrec.rfind htest).of_eq_tot (fun n => Part.get_mem (hd n)), fun n => ?_⟩
  let i := (Nat.rfind (test n)).get (hd n)
  have h : p n i = (b (n,i) = true) := congrFun he (n,i)
  exact h.mpr (Part.mem_some_iff.mp (Nat.rfind_spec (Part.get_mem (hd n)))).symm

/-- The order inside each finite list is preserved. Repetitions are dropped at first sight. -/
structure Listing {α : Type} (value : ℕ → α) where
  stage : ℕ → List ℕ
  generate : Primrec stage
  same : PrimrecRel fun i j => value i = value j
  cover : ∀ i, ∃ h, value i ∈ (stage h).map value
  infinite : (Set.range value).Infinite

namespace Listing
variable {α : Type} {v : ℕ → α}

def record (v : ℕ → α) (xs : List ℕ) (i : ℕ) :=
  if ∃ j ∈ xs, v j = v i then xs else xs ++ [i]

theorem record_ok (v : ℕ → α) (xs : List ℕ) (i : ℕ) :
    xs <+: record v xs i ∧ v i ∈ (record v xs i).map v ∧
    ((xs.map v).Nodup → ((record v xs i).map v).Nodup) := by
  unfold record
  split
  · rename_i h
    exact ⟨List.prefix_rfl, List.mem_map.mpr h, id⟩
  · rename_i h
    have hn : v i ∉ xs.map v := fun he => h (List.mem_map.mp he)
    refine ⟨List.prefix_append _ _, by simp, fun hd => ?_⟩
    rw [List.map_append, List.nodup_append]
    refine ⟨hd, by simp, ?_⟩
    intro a ha b hb
    simp at hb
    subst b
    exact fun h => hn (h ▸ ha)

theorem fold_ok (v : ℕ → α) (xs ys : List ℕ) :
    xs <+: ys.foldl (record v) xs ∧
    ys.map v ⊆ (ys.foldl (record v) xs).map v ∧
    ((xs.map v).Nodup → ((ys.foldl (record v) xs).map v).Nodup) := by
  induction ys generalizing xs with
  | nil => simp
  | cons i ys ih =>
    obtain ⟨hp,hm,hd⟩ := record_ok v xs i
    obtain ⟨hp',hm',hd'⟩ := ih (record v xs i)
    refine ⟨hp.trans hp', ?_, hd' ∘ hd⟩
    intro a ha
    rcases List.mem_cons.mp (List.map_cons.symm ▸ ha : a ∈ v i :: ys.map v) with h | h
    · subst a
      exact (hp'.map v).subset hm
    · exact hm' h

def through (L : Listing v) (n : ℕ) :=
  ((List.range n).flatMap L.stage).foldl (record v) []

theorem through_primrec (L : Listing v) : Primrec L.through := by
  have hr : Primrec₂ (record v) :=
    Primrec.ite L.same.exists_mem_list Primrec.fst
      (Primrec.list_append.comp Primrec.fst
        (Primrec.list_cons.comp Primrec.snd (Primrec.const [])))
  exact Primrec.list_foldl (h := fun _ x => record v x.1 x.2) (Primrec.list_flatMap Primrec.list_range (g := fun _ i => L.stage i) (L.generate.comp Primrec.snd))
    (Primrec.const []) (hr.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd))

theorem through_prefix (L : Listing v) {n m : ℕ} (h : n ≤ m) :
    L.through n <+: L.through m := by
  induction h with
  | refl => exact List.prefix_rfl
  | step h ih =>
    apply ih.trans
    unfold through
    rw [List.range_succ, List.flatMap_append, List.foldl_append]
    exact (fold_ok _ _ _).1

theorem through_nodup (L : Listing v) (n : ℕ) : ((L.through n).map v).Nodup :=
  (fold_ok v [] ((List.range n).flatMap L.stage)).2.2 (by simp)

theorem located (L : Listing v) (i : ℕ) : ∃ n, v i ∈ (L.through n).map v := by
  obtain ⟨h,hh⟩ := L.cover i
  obtain ⟨j,hj,he⟩ := List.mem_map.mp hh
  refine ⟨h+1, (fold_ok v [] ((List.range (h+1)).flatMap L.stage)).2.1 ?_⟩
  exact List.mem_map.mpr ⟨j, List.mem_flatMap.mpr ⟨h, by simp, hj⟩, he⟩

theorem long (L : Listing v) (i : ℕ) : ∃ n, i ≤ (L.through n).length := by
  induction i with
  | zero => exact ⟨0, Nat.zero_le _⟩
  | succ i ih =>
    obtain ⟨n,hn⟩ := ih
    obtain ⟨j,hj⟩ : ∃ j, v j ∉ (L.through n).map v := by
      by_contra! h
      exact L.infinite ((List.finite_toSet _).subset (by rintro _ ⟨j,rfl⟩; exact h j))
    obtain ⟨m,hm⟩ := L.located j
    have hp := L.through_prefix (le_max_left n m)
    refine ⟨max n m, hn.trans_lt (lt_of_le_of_ne hp.length_le ?_)⟩
    intro he
    apply hj
    rw [hp.eq_of_length he]
    exact ((L.through_prefix (le_max_right n m)).map v).subset hm

def limit (L : Listing v) : ℕ → ℕ := fun i => Nat.find (L.long (i+1))
def code (L : Listing v) (i : ℕ) := (L.through (L.limit i)).getD i 0

theorem code_at (L : Listing v) (i n : ℕ) (hi : i < (L.through n).length) :
    L.code i = (L.through n)[i] := by
  have h : i < (L.through (L.limit i)).length := Nat.find_spec (L.long (i+1))
  have hp := L.through_prefix (show L.limit i ≤ n from Nat.find_min' (L.long (i+1)) hi)
  rw [code, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, Option.getD_some]
  exact hp.getElem h

theorem computable_code (L : Listing v) : Computable L.code := by
  have hp : PrimrecRel fun i n => i < (L.through n).length :=
    Primrec.nat_lt.comp Primrec.fst (Primrec.list_length.comp (L.through_primrec.comp Primrec.snd))
  obtain ⟨f,hf,he⟩ := computable_search (fun i n => i < (L.through n).length) (PrimrecPred.computablePred hp) (fun i => L.long (i+1))
  refine ((Primrec.list_getD 0).to_comp.comp (L.through_primrec.to_comp.comp hf)
    Computable.id).of_eq fun i => ?_
  rw [id_eq, L.code_at i (f i) (he i), List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (he i)]
  rfl

theorem injective (L : Listing v) : Function.Injective (fun i => v (L.code i)) := by
  intro i j h
  obtain ⟨n,hn⟩ := L.long (max i j + 1)
  have hi : i < (L.through n).length := by omega
  have hj : j < (L.through n).length := by omega
  dsimp only at h
  rw [L.code_at i n hi, L.code_at j n hj] at h
  exact ((L.through_nodup n).getElem_inj_iff (i := i) (j := j)
    (hi := by simpa using hi) (hj := by simpa using hj)).mp (by simpa using h)

theorem translation (L : Listing v) : ∃ f, Computable f ∧ ∀ i, v (L.code (f i)) = v i := by
  have hp : ComputablePred (Function.uncurry fun i j => v (L.code j) = v i) := by
    obtain ⟨dec,hc⟩ := PrimrecPred.computablePred L.same
    exact ⟨fun p => dec (L.code p.2,p.1), hc.comp ((L.computable_code.comp Computable.snd).pair Computable.fst)⟩
  apply computable_search _ hp
  intro i
  obtain ⟨n,hn⟩ := L.located i
  obtain ⟨j,hj,he⟩ := List.mem_iff_getElem.mp hn
  refine ⟨j, ?_⟩
  have h : j < (L.through n).length := by simpa using hj
  rw [L.code_at j n h]
  simpa using he

end Listing
end
end Additions
