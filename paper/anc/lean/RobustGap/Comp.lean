import RobustGap.Defs

/-!
# Computability helpers for the diagonal algorithm of Section 9.2

* `computable_list_map`: mapping a computable function over a computable list is computable;
* `allLists xs m`: all lists of length `m` with entries from `xs` (a finite grid), primitive
  recursive in `(xs, m)`, with membership, length and `Nodup` lemmas;
* `pairsUpTo n`: all pairs `(a, b)` with `a, b ≤ n`;
* `listMax`: the maximum of a list of naturals (`0` for the empty list).
-/

namespace RobustGap

section ListMap

variable {α β σ : Type} [Primcodable α] [Primcodable β] [Primcodable σ]

omit [Primcodable β] [Primcodable σ] in
theorem rec_eq_map_take (l : List β) (g : β → σ) (n : ℕ) :
    Nat.rec (motive := fun _ => List σ) [] (fun y IH => IH ++ (l[y]?.map g).toList) n =
      (l.take n).map g := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.take_add_one, List.map_append, ← ih]
    change (Nat.rec (motive := fun _ => List σ) [] (fun y IH => IH ++ (l[y]?.map g).toList) n) ++
      (l[n]?.map g).toList = _
    congr 1
    cases l[n]? <;> rfl

/-- Mapping a computable function over a computable list is computable. -/
theorem computable_list_map {f : α → List β} {g : α → β → σ} (hf : Computable f)
    (hg : Computable₂ g) : Computable fun a => (f a).map (g a) := by
  have hh : Computable₂ fun (a : α) (p : ℕ × List σ) => p.2 ++ ((f a)[p.1]?.map (g a)).toList := by
    refine Computable.list_append.comp (Computable.snd.comp Computable.snd) ?_
    refine Primrec.optionToList.to_comp.comp ?_
    exact Computable.option_map
      (Computable.list_getElem?.comp (hf.comp Computable.fst) (Computable.fst.comp Computable.snd))
      (hg.comp (Computable.fst.comp Computable.fst) Computable.snd)
  have hrec := Computable.nat_rec (Computable.list_length.comp hf) (Computable.const ([] : List σ)) hh
  refine hrec.of_eq fun a => ?_
  simp only
  rw [rec_eq_map_take (f a) (g a) (f a).length, List.take_length]

end ListMap

section Grids

variable {α : Type}

/-- All lists of length `m` with entries from `xs`. -/
def allLists (xs : List α) : ℕ → List (List α)
  | 0 => [[]]
  | m + 1 => xs.flatMap (fun a => (allLists xs m).map (fun l => a :: l))

theorem mem_allLists {xs : List α} : ∀ {m : ℕ} {l : List α},
    l ∈ allLists xs m ↔ l.length = m ∧ ∀ a ∈ l, a ∈ xs
  | 0, l => by cases l <;> simp [allLists]
  | m + 1, [] => by simp [allLists]
  | m + 1, a :: l => by
    simp only [allLists, List.mem_flatMap, List.mem_map, List.cons.injEq, List.length_cons,
      Nat.add_right_cancel_iff, List.mem_cons, forall_eq_or_imp]
    constructor
    · rintro ⟨b, hb, l', hl', rfl, rfl⟩
      exact ⟨(mem_allLists.mp hl').1, hb, (mem_allLists.mp hl').2⟩
    · rintro ⟨hlen, ha, hl⟩
      exact ⟨a, ha, l, mem_allLists.mpr ⟨hlen, hl⟩, rfl, rfl⟩

theorem length_allLists (xs : List α) : ∀ m, (allLists xs m).length = xs.length ^ m
  | 0 => by simp [allLists]
  | m + 1 => by
    simp only [allLists, List.length_flatMap, List.length_map, length_allLists xs m]
    rw [List.map_const', List.sum_replicate, smul_eq_mul, pow_succ, mul_comm]

theorem nodup_allLists {xs : List α} (hxs : xs.Nodup) : ∀ m, (allLists xs m).Nodup
  | 0 => by simp [allLists]
  | m + 1 => by
    simp only [allLists]
    rw [List.nodup_flatMap]
    refine ⟨fun a _ => (nodup_allLists hxs m).map (fun l l' h => (List.cons.inj h).2), ?_⟩
    refine hxs.imp ?_
    intro a b hab
    show List.Disjoint _ _
    rw [List.disjoint_left]
    intro l hla hlb
    simp only [List.mem_map] at hla hlb
    obtain ⟨l1, _, rfl⟩ := hla
    obtain ⟨l2, _, h2⟩ := hlb
    exact hab (List.cons.inj h2).1.symm

theorem allLists_eq_rec (xs : List α) (m : ℕ) :
    allLists xs m = Nat.rec (motive := fun _ => List (List α)) [[]]
      (fun _ L => xs.flatMap (fun a => L.map (fun l => a :: l))) m := by
  induction m with
  | zero => rfl
  | succ m ih => simp only [allLists, ih]

theorem primrec_allLists [Primcodable α] : Primrec₂ (allLists (α := α)) := by
  have h : Primrec₂ fun (xs : List α) (m : ℕ) => Nat.rec (motive := fun _ => List (List α)) [[]]
      (fun _ L => xs.flatMap (fun a => L.map (fun l => a :: l))) m := by
    refine Primrec.nat_rec (Primrec.const ([[]] : List (List α)))
      (g := fun (xs : List α) (p : ℕ × List (List α)) => xs.flatMap (fun a => p.2.map (fun l => a :: l))) ?_
    exact Primrec.list_flatMap (f := fun q : List α × (ℕ × List (List α)) => q.1)
      (g := fun q a => q.2.2.map (fun l => a :: l)) Primrec.fst
      (Primrec.list_map (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
        (Primrec.list_cons.comp (Primrec.snd.comp Primrec.fst) Primrec.snd))
  exact h.of_eq fun xs m => (allLists_eq_rec xs m).symm

/-- All pairs `(a, b)` with `a, b ≤ n`. -/
def pairsUpTo (n : ℕ) : List (ℕ × ℕ) :=
  (List.range (n + 1)).flatMap (fun a => (List.range (n + 1)).map (fun b => (a, b)))

theorem mem_pairsUpTo {n : ℕ} {p : ℕ × ℕ} : p ∈ pairsUpTo n ↔ p.1 ≤ n ∧ p.2 ≤ n := by
  obtain ⟨a, b⟩ := p
  simp [pairsUpTo]

theorem length_pairsUpTo (n : ℕ) : (pairsUpTo n).length = (n + 1) ^ 2 := by
  simp [pairsUpTo, List.length_flatMap, List.map_const', List.sum_replicate, pow_two]

theorem primrec_pairsUpTo : Primrec pairsUpTo := by
  refine Primrec.list_flatMap (Primrec.list_range.comp Primrec.succ) ?_
  exact Primrec.list_map (Primrec.list_range.comp (Primrec.succ.comp Primrec.fst))
    (Primrec.pair (Primrec.snd.comp Primrec.fst) Primrec.snd)

/-- The maximum of a list of naturals (`0` for the empty list). -/
def listMax (l : List ℕ) : ℕ := l.foldl max 0

theorem le_foldl_max : ∀ (l : List ℕ) (init x : ℕ), (x ∈ l ∨ x ≤ init) → x ≤ l.foldl max init
  | [], _, _, h => by simpa using h
  | a :: l, init, x, h => by
    simp only [List.foldl_cons]
    apply le_foldl_max l
    rcases h with h | h
    · rcases List.mem_cons.mp h with rfl | h
      · right; exact le_max_right _ _
      · left; exact h
    · right; exact h.trans (le_max_left _ _)

theorem le_listMax {l : List ℕ} {x : ℕ} (hx : x ∈ l) : x ≤ listMax l :=
  le_foldl_max l 0 x (Or.inl hx)

theorem foldl_max_le : ∀ (l : List ℕ) (init B : ℕ), init ≤ B → (∀ x ∈ l, x ≤ B) →
    l.foldl max init ≤ B
  | [], _, _, h, _ => by simpa using h
  | a :: l, init, B, h, hl => by
    simp only [List.foldl_cons]
    exact foldl_max_le l _ B (max_le h (hl a (by simp))) (fun x hx => hl x (by simp [hx]))

theorem listMax_le {l : List ℕ} {B : ℕ} (hl : ∀ x ∈ l, x ≤ B) : listMax l ≤ B :=
  foldl_max_le l 0 B (Nat.zero_le _) hl

theorem primrec_listMax : Primrec listMax :=
  Primrec.list_foldl (h := fun (_ : List ℕ) (p : ℕ × ℕ) => max p.1 p.2) Primrec.id (Primrec.const 0)
    (by exact Primrec.nat_max.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd))

end Grids

end RobustGap
