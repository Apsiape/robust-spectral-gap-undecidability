import RobustGap.DefsC3b

/-!
# C3b: semantics of register programs and of their building blocks

* `sem P s`: the registers at which `P`, started at label `0` from `s`, halts (a partial value);
  `RegHalts P s ↔ (sem P s).Dom`.
* Embedding: a program placed inside a bigger one (`Embeds`) runs there step for step; a run that
  diverges in the block diverges in the big program (`embeds_diverge`).
* `sem_seqP`: `sem (seqP P Q) s = (sem P s).bind (sem Q)`.
* `sem_loopP`: one unfolding of a loop; `loopP_induction`: induction along a halting loop run.
* The building blocks `incP`, `clearP`, `moveP`, `copyP`, and the prelude: `preludeComputesKI_proof`.
-/

open StateTransition

namespace RobustGap

/-! ## One step -/

/-- The effect of one instruction on the registers, with the next label. -/
def instrStep : RegInstr → (ℕ → ℕ) → ℕ × (ℕ → ℕ)
  | .inc r l, s => (l, Function.update s r (s r + 1))
  | .decjz r l lz, s => if s r = 0 then (lz, s) else (l, Function.update s r (s r - 1))

theorem regStep_eq (P : RegProg) (pc : ℕ) (s : ℕ → ℕ) :
    regStep P (pc, s) = (P[pc]?).map fun ins => instrStep ins s := by
  cases h : P[pc]? with
  | none => simp [regStep, h]
  | some ins =>
    cases ins with
    | inc r l => simp [regStep, h, instrStep]
    | decjz r l lz => by_cases hr : s r = 0 <;> simp [regStep, h, instrStep, hr]

theorem regStep_none_iff {P : RegProg} {pc : ℕ} {s : ℕ → ℕ} :
    regStep P (pc, s) = none ↔ P.length ≤ pc := by
  rw [regStep_eq, Option.map_eq_none_iff, List.getElem?_eq_none_iff]

theorem eval_terminal {P : RegProg} {c : ℕ × (ℕ → ℕ)} (h : regStep P c = none) :
    eval (regStep P) c = Part.some c :=
  Part.eq_some_iff.2 (mem_eval.2 ⟨Relation.ReflTransGen.refl, h⟩)

theorem eval_step {P : RegProg} {c c' : ℕ × (ℕ → ℕ)} (h : regStep P c = some c') :
    eval (regStep P) c = eval (regStep P) c' :=
  reaches_eval (Relation.ReflTransGen.single h)

/-! ## Semantics -/

/-- The registers at which `P`, started at label `0` with registers `s`, halts. -/
def sem (P : RegProg) (s : ℕ → ℕ) : Part (ℕ → ℕ) := (eval (regStep P) (0, s)).map Prod.snd

theorem regHalts_iff_sem (P : RegProg) (s : ℕ → ℕ) : RegHalts P s ↔ (sem P s).Dom := by
  show RegHalts P s ↔ (eval (regStep P) (0, s)).Dom
  unfold RegHalts
  rw [Part.dom_iff_mem]
  constructor
  · rintro ⟨c, hr, hc⟩
    exact ⟨c, mem_eval.2 ⟨hr, hc⟩⟩
  · rintro ⟨c, hc⟩
    exact ⟨c, (mem_eval.1 hc).1, (mem_eval.1 hc).2⟩

/-! ## Embedding a program in a bigger one -/

/-- `Big` contains `P` placed at offset `o`, with every exit of `P` sent to label `x`. -/
def Embeds (Big P : RegProg) (o x : ℕ) : Prop :=
  ∀ i (h : i < P.length), Big[o + i]? = some ((P[i]).mapLabel (relab o x P.length))

/-- Configurations of `P` seen in `Big`. -/
def embC (o x n : ℕ) (c : ℕ × (ℕ → ℕ)) : ℕ × (ℕ → ℕ) := (relab o x n c.1, c.2)

theorem instrStep_mapLabel (f : ℕ → ℕ) (ins : RegInstr) (s : ℕ → ℕ) :
    instrStep (ins.mapLabel f) s = (f (instrStep ins s).1, (instrStep ins s).2) := by
  cases ins with
  | inc r l => rfl
  | decjz r l lz =>
    simp only [RegInstr.mapLabel, instrStep]
    split_ifs <;> rfl

theorem embeds_step {Big P : RegProg} {o x : ℕ} (H : Embeds Big P o x) {c c' : ℕ × (ℕ → ℕ)}
    (h : regStep P c = some c') :
    regStep Big (embC o x P.length c) = some (embC o x P.length c') := by
  obtain ⟨pc, s⟩ := c
  have hpc : pc < P.length := by
    by_contra hge
    rw [regStep_none_iff.2 (not_lt.1 hge)] at h
    simp at h
  rw [regStep_eq, List.getElem?_eq_getElem hpc, Option.map_some, Option.some.injEq] at h
  subst h
  simp only [embC, relab, ite_eq_left hpc, regStep_eq, H pc hpc, Option.map_some, instrStep_mapLabel]

theorem embeds_reaches {Big P : RegProg} {o x : ℕ} (H : Embeds Big P o x)
    {c c' : ℕ × (ℕ → ℕ)} (h : Reaches (regStep P) c c') :
    Reaches (regStep Big) (embC o x P.length c) (embC o x P.length c') := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hbc ih => exact ih.tail (embeds_step H hbc)

theorem embeds_diverge {Big P : RegProg} {o x : ℕ} (H : Embeds Big P o x) {c : ℕ × (ℕ → ℕ)}
    (h : ¬ (eval (regStep P) c).Dom) : ¬ (eval (regStep Big) (embC o x P.length c)).Dom := by
  intro hd
  obtain ⟨b, hb⟩ : ∃ b, b ∈ eval (regStep Big) (embC o x P.length c) := ⟨_, Part.get_mem hd⟩
  refine @evalInduction _ (regStep Big) b
    (fun a => ∀ c, a = embC o x P.length c → ¬ (eval (regStep P) c).Dom → False)
    (embC o x P.length c) hb (fun a _ IH => ?_) c rfl h
  intro c hac hc
  rcases hs : regStep P c with _ | c'
  · exact hc (Part.dom_iff_mem.2 ⟨c, mem_eval.2 ⟨Relation.ReflTransGen.refl, hs⟩⟩)
  · have hb' := embeds_step H hs
    rw [← hac] at hb'
    exact IH _ hb' c' rfl (by rwa [← eval_step hs])

theorem embC_exit' {o x n pc : ℕ} (s : ℕ → ℕ) (h : n ≤ pc) : embC o x n (pc, s) = (x, s) := by
  simp only [embC, relab, ite_eq_right (not_lt.2 h)]

/-- The last block of a program: its exit is the halting label of the big program. -/
theorem embeds_eval_final {Big P : RegProg} {o : ℕ} (H : Embeds Big P o Big.length)
    (c : ℕ × (ℕ → ℕ)) :
    eval (regStep Big) (embC o Big.length P.length c) =
      embC o Big.length P.length <$> eval (regStep P) c := by
  refine tr_eval' (regStep P) (regStep Big) (embC o Big.length P.length) ?_ c
  intro a₁ a₂ (h : embC o Big.length P.length a₁ = a₂)
  subst h
  obtain ⟨pc, s⟩ := a₁
  rcases hs : regStep P (pc, s) with _ | b₁
  · show regStep Big (embC o Big.length P.length (pc, s)) = none
    have hge : P.length ≤ pc := regStep_none_iff.1 hs
    rw [embC_exit' s hge]
    exact regStep_none_iff.2 le_rfl
  · exact ⟨_, rfl, Relation.TransGen.single (embeds_step H hs)⟩

/-! ## Closed programs halt exactly at their length -/

/-- The labels an instruction can jump to. -/
def RegInstr.targets : RegInstr → List ℕ
  | .inc _ l => [l]
  | .decjz _ l lz => [l, lz]

/-- Every jump target is at most the length: halting happens exactly at the label `P.length`. -/
def Closed (P : RegProg) : Prop := ∀ ins ∈ P, ∀ l ∈ ins.targets, l ≤ P.length

theorem instrStep_fst_mem (ins : RegInstr) (s : ℕ → ℕ) : (instrStep ins s).1 ∈ ins.targets := by
  cases ins with
  | inc r l => simp [instrStep, RegInstr.targets]
  | decjz r l lz =>
    simp only [instrStep, RegInstr.targets]
    split_ifs <;> simp

theorem closed_reaches_le {P : RegProg} (hP : Closed P) {s : ℕ → ℕ} {c : ℕ × (ℕ → ℕ)}
    (h : Reaches (regStep P) (0, s) c) : c.1 ≤ P.length := by
  induction h with
  | refl => exact Nat.zero_le _
  | @tail b c' _ hbc _ =>
    obtain ⟨pc, t⟩ := b
    have hbc' : regStep P (pc, t) = some c' := hbc
    have hpc : pc < P.length := by
      by_contra hge
      rw [(regStep_none_iff (s := t)).2 (not_lt.1 hge)] at hbc'
      simp at hbc'
    rw [regStep_eq, List.getElem?_eq_getElem hpc, Option.map_some, Option.some.injEq] at hbc'
    subst hbc'
    exact hP _ (List.getElem_mem hpc) _ (instrStep_fst_mem _ _)

theorem closed_eval {P : RegProg} (hP : Closed P) (s : ℕ → ℕ) :
    eval (regStep P) (0, s) = (fun t => (P.length, t)) <$> sem P s := by
  have key : ∀ c ∈ eval (regStep P) (0, s), c = (P.length, c.2) := by
    intro c hc
    obtain ⟨hr, hn⟩ := mem_eval.1 hc
    obtain ⟨pc, t⟩ := c
    have h1 := closed_reaches_le hP hr
    have h2 : P.length ≤ pc := regStep_none_iff.1 hn
    simp only at h1 ⊢
    rw [le_antisymm h1 h2]
  ext c
  rw [Part.map_eq_map, sem, Part.mem_map_iff]
  constructor
  · intro hc
    exact ⟨c.2, (Part.mem_map_iff _).2 ⟨c, hc, rfl⟩, (key c hc).symm⟩
  · rintro ⟨t, ht, rfl⟩
    obtain ⟨c', hc', rfl⟩ := (Part.mem_map_iff _).1 ht
    rw [← key c' hc']
    exact hc'

theorem targets_mapLabel (f : ℕ → ℕ) (ins : RegInstr) :
    (ins.mapLabel f).targets = ins.targets.map f := by
  cases ins <;> rfl

theorem place_targets_le {o x B : ℕ} {P : RegProg} (h1 : o + P.length ≤ B) (h2 : x ≤ B) :
    ∀ ins ∈ place o x P, ∀ l ∈ ins.targets, l ≤ B := by
  intro ins hins l hl
  obtain ⟨ins', _, rfl⟩ := List.mem_map.1 hins
  rw [targets_mapLabel] at hl
  obtain ⟨l', _, rfl⟩ := List.mem_map.1 hl
  unfold relab
  split_ifs <;> omega


/-! ## Sequential composition -/

theorem length_place (o x : ℕ) (P : RegProg) : (place o x P).length = P.length := by
  simp [place]

theorem length_seqP (P Q : RegProg) : (seqP P Q).length = P.length + Q.length := by
  simp [seqP, length_place]

theorem closed_seqP (P Q : RegProg) : Closed (seqP P Q) := by
  intro ins hins l hl
  rw [length_seqP]
  rcases List.mem_append.1 hins with h | h
  · exact place_targets_le (by omega) (by omega) ins h l hl
  · exact place_targets_le le_rfl le_rfl ins h l hl

theorem embeds_seqP_left (P Q : RegProg) : Embeds (seqP P Q) P 0 P.length := by
  intro i hi
  rw [seqP, zero_add, List.getElem?_append_left (by rwa [length_place]), place,
    List.getElem?_map, List.getElem?_eq_getElem hi, Option.map_some]

theorem embeds_seqP_right (P Q : RegProg) : Embeds (seqP P Q) Q P.length (seqP P Q).length := by
  intro i hi
  rw [length_seqP, seqP, List.getElem?_append_right (by rw [length_place]; omega), length_place,
    Nat.add_sub_cancel_left, place, List.getElem?_map, List.getElem?_eq_getElem hi,
    Option.map_some]

theorem embC_start (o x n : ℕ) (s : ℕ → ℕ) (h : n = 0 → x = o) : embC o x n (0, s) = (o, s) := by
  simp only [embC, relab]
  split_ifs with h0
  · simp
  · rw [h (by omega)]

theorem embC_exit {o x n pc : ℕ} (s : ℕ → ℕ) (h : n ≤ pc) : embC o x n (pc, s) = (x, s) :=
  embC_exit' s h

theorem sem_seqP (P Q : RegProg) (s : ℕ → ℕ) : sem (seqP P Q) s = (sem P s).bind (sem Q) := by
  have HP := embeds_seqP_left P Q
  have HQ := embeds_seqP_right P Q
  have e0 : embC 0 P.length P.length (0, s) = (0, s) := embC_start _ _ _ _ (fun h => h)
  by_cases hd : (eval (regStep P) (0, s)).Dom
  · obtain ⟨⟨pc, s₁⟩, hm⟩ : ∃ c, c ∈ eval (regStep P) (0, s) := ⟨_, Part.get_mem hd⟩
    have hge : P.length ≤ pc := regStep_none_iff.1 (mem_eval.1 hm).2
    have hr := embeds_reaches HP (mem_eval.1 hm).1
    rw [e0, embC_exit _ hge] at hr
    have hstart : embC P.length (seqP P Q).length Q.length (0, s₁) = (P.length, s₁) :=
      embC_start _ _ _ _ (fun h => by rw [length_seqP, h, add_zero])
    have hP1 : eval (regStep P) (0, s) = Part.some (pc, s₁) := Part.eq_some_iff.2 hm
    unfold sem
    rw [reaches_eval hr, ← hstart, embeds_eval_final HQ, hP1, Part.map_some, Part.bind_some,
      Part.map_eq_map, Part.map_map]
    rfl
  · have hdiv := embeds_diverge HP hd
    rw [e0] at hdiv
    unfold sem
    rw [Part.eq_none_iff'.2 hdiv, Part.eq_none_iff'.2 hd]
    simp

/-! ## Loops -/

theorem length_loopP (r : ℕ) (B : RegProg) : (loopP r B).length = B.length + 1 := by
  simp [loopP, length_place]

theorem embeds_loopP (r : ℕ) (B : RegProg) : Embeds (loopP r B) B 1 0 := by
  intro i hi
  rw [show 1 + i = i + 1 by omega, loopP, List.getElem?_cons_succ, place, List.getElem?_map,
    List.getElem?_eq_getElem hi, Option.map_some]

theorem regStep_loopP_zero (r : ℕ) (B : RegProg) (s : ℕ → ℕ) :
    regStep (loopP r B) (0, s) =
      some (if s r = 0 then (B.length + 1, s) else (1, Function.update s r (s r - 1))) := by
  rw [regStep_eq]
  rfl

theorem sem_loopP (r : ℕ) (B : RegProg) (hB : 0 < B.length) (s : ℕ → ℕ) :
    sem (loopP r B) s = if s r = 0 then Part.some s
      else (sem B (Function.update s r (s r - 1))).bind (sem (loopP r B)) := by
  have HB := embeds_loopP r B
  have h0 := regStep_loopP_zero r B s
  split_ifs with hs
  · rw [ite_eq_left hs] at h0
    unfold sem
    rw [eval_step h0, eval_terminal (regStep_none_iff.2 (le_of_eq (length_loopP r B))),
      Part.map_some]
  · rw [ite_eq_right hs] at h0
    set s' := Function.update s r (s r - 1)
    have e1 : embC 1 0 B.length (0, s') = (1, s') := by
      simp only [embC, relab, ite_eq_left hB, add_zero]
    by_cases hd : (eval (regStep B) (0, s')).Dom
    · obtain ⟨⟨pc, s₁⟩, hm⟩ : ∃ c, c ∈ eval (regStep B) (0, s') := ⟨_, Part.get_mem hd⟩
      have hge : B.length ≤ pc := regStep_none_iff.1 (mem_eval.1 hm).2
      have hr := embeds_reaches HB (mem_eval.1 hm).1
      rw [e1, embC_exit _ hge] at hr
      have hB1 : eval (regStep B) (0, s') = Part.some (pc, s₁) := Part.eq_some_iff.2 hm
      unfold sem
      rw [eval_step h0, reaches_eval hr, hB1, Part.map_some, Part.bind_some]
    · have hdiv := embeds_diverge HB hd
      rw [e1] at hdiv
      unfold sem
      rw [eval_step h0, Part.eq_none_iff'.2 hdiv, Part.eq_none_iff'.2 hd]
      simp

/-- Induction along a halting run of a loop. -/
theorem loopP_induction (r : ℕ) (B : RegProg) (hB : 0 < B.length) (C : (ℕ → ℕ) → Prop)
    (h0 : ∀ s, s r = 0 → C s)
    (h1 : ∀ s, s r ≠ 0 → (∀ s', s' ∈ sem B (Function.update s r (s r - 1)) → C s') → C s)
    (s : ℕ → ℕ) (hd : (sem (loopP r B) s).Dom) : C s := by
  have HB := embeds_loopP r B
  obtain ⟨b, hb⟩ : ∃ b, b ∈ eval (regStep (loopP r B)) (0, s) :=
    ⟨_, Part.get_mem (show (eval (regStep (loopP r B)) (0, s)).Dom from hd)⟩
  refine @evalInduction _ (regStep (loopP r B)) b
    (fun a => ∀ s', Reaches (regStep (loopP r B)) a (0, s') → C s') (0, s) hb
    (fun a _ IH => ?_) s Relation.ReflTransGen.refl
  intro s' has'
  rcases Relation.ReflTransGen.cases_head has' with heq | ⟨a', ha', hrest⟩
  · subst heq
    by_cases hz : s' r = 0
    · exact h0 s' hz
    · refine h1 s' hz fun s'' hs'' => ?_
      have hstep := regStep_loopP_zero r B s'
      rw [ite_eq_right hz] at hstep
      refine IH _ hstep s'' ?_
      obtain ⟨⟨pc, t⟩, hm, ht⟩ := (Part.mem_map_iff _).1 hs''
      simp only at ht
      subst ht
      have hge : B.length ≤ pc := regStep_none_iff.1 (mem_eval.1 hm).2
      have hr := embeds_reaches HB (mem_eval.1 hm).1
      rwa [embC_exit _ hge, show embC 1 0 B.length (0, Function.update s' r (s' r - 1)) =
        (1, Function.update s' r (s' r - 1)) by simp only [embC, relab, ite_eq_left hB, add_zero]] at hr
  · exact IH a' ha' s' hrest

/-! ## Small programs -/

theorem sem_incP (r : ℕ) (s : ℕ → ℕ) :
    sem (incP r) s = Part.some (Function.update s r (s r + 1)) := by
  have h : regStep (incP r) (0, s) = some (1, Function.update s r (s r + 1)) := rfl
  unfold sem
  rw [eval_step h, eval_terminal (P := incP r) (c := (1, Function.update s r (s r + 1))) rfl,
    Part.map_some]

theorem sem_clearP (r : ℕ) (s : ℕ → ℕ) :
    sem (clearP r) s = Part.some (Function.update s r 0) := by
  suffices h : ∀ n (s : ℕ → ℕ), s r = n →
      eval (regStep (clearP r)) (0, s) = Part.some (1, Function.update s r 0) by
    unfold sem; rw [h _ s rfl, Part.map_some]
  intro n
  induction n with
  | zero =>
    intro s hs
    have h1 : regStep (clearP r) (0, s) = some (1, s) := by
      rw [regStep_eq]; simp [clearP, instrStep, hs]
    rw [eval_step h1, eval_terminal (P := clearP r) (c := (1, s)) rfl,
      Function.update_eq_self_iff.2 hs.symm]
  | succ n ih =>
    intro s hs
    have h1 : regStep (clearP r) (0, s) = some (0, Function.update s r n) := by
      rw [regStep_eq]; simp [clearP, instrStep, hs]
    rw [eval_step h1, ih _ (Function.update_self _ _ _), Function.update_idem]

/-- A loop whose body adds a fixed vector `d` (with `d r = 0`) to the registers, as long as an
invariant `I` holds: the loop adds `s r · d` and empties the counter `r`. -/
theorem sem_loopP_add (r : ℕ) (B : RegProg) (hB : 0 < B.length) (d : ℕ → ℕ) (hdr : d r = 0)
    (I : (ℕ → ℕ) → Prop) (hIr : ∀ s v, I s → I (Function.update s r v))
    (hBsem : ∀ s, I s → sem B s = Part.some (fun j => s j + d j) ∧ I (fun j => s j + d j)) :
    ∀ s, I s → sem (loopP r B) s = Part.some (Function.update (fun j => s j + s r * d j) r 0) := by
  suffices h : ∀ n (s : ℕ → ℕ), s r = n → I s →
      sem (loopP r B) s = Part.some (Function.update (fun j => s j + s r * d j) r 0) from
    fun s hs => h _ s rfl hs
  intro n
  induction n with
  | zero =>
    intro s hs _
    rw [sem_loopP r B hB, ite_eq_left hs]
    congr 1
    funext j
    by_cases hj : j = r
    · subst hj; simp [hs]
    · simp [Function.update_of_ne hj, hs]
  | succ n ih =>
    intro s hs hI
    have hI' := hIr s (s r - 1) hI
    obtain ⟨hsem, hI''⟩ := hBsem _ hI'
    rw [sem_loopP r B hB, ite_eq_right (by omega), hsem, Part.bind_some,
      ih _ (by simp [hdr, hs]) hI'']
    congr 1
    funext j
    by_cases hj : j = r
    · subst hj; simp
    · simp [Function.update_of_ne hj, hs, hdr]
      ring

theorem sem_moveP {r t : ℕ} (hrt : r ≠ t) (s : ℕ → ℕ) :
    sem (moveP r t) s =
      Part.some (fun j => if j = r then 0 else if j = t then s t + s r else s j) := by
  have h := sem_loopP_add r (incP t) (by simp [incP]) (fun j => if j = t then 1 else 0)
    (by simp [hrt]) (fun _ => True) (fun _ _ _ => trivial)
    (fun s _ => ⟨by
      rw [sem_incP]; congr 1; funext j
      by_cases hj : j = t
      · subst hj; simp
      · simp [hj], trivial⟩) s trivial
  rw [moveP, h]
  congr 1
  funext j
  by_cases hj : j = r
  · subst hj; simp
  · rw [Function.update_of_ne hj]
    by_cases hjt : j = t
    · subst hjt; simp [hj]
    · simp [hj, hjt]

theorem sem_copyP {r t u : ℕ} (hrt : r ≠ t) (hru : r ≠ u) (htu : t ≠ u) (s : ℕ → ℕ)
    (hu : s u = 0) :
    sem (copyP r t u) s = Part.some (fun j => if j = t then s t + s r else s j) := by
  have hB : ∀ s : ℕ → ℕ, sem (seqP (incP t) (incP u)) s =
      Part.some (fun j => s j + ((if j = t then 1 else 0) + (if j = u then 1 else 0))) := by
    intro s
    rw [sem_seqP, sem_incP, Part.bind_some, sem_incP]
    congr 1
    funext j
    by_cases hjt : j = t
    · subst hjt; simp [htu]
    · by_cases hju : j = u
      · subst hju; simp [hjt]
      · simp [hjt, hju]
  have hloop := sem_loopP_add r (seqP (incP t) (incP u)) (by simp [length_seqP, incP])
    (fun j => (if j = t then 1 else 0) + (if j = u then 1 else 0)) (by simp [hrt, hru])
    (fun _ => True) (fun _ _ _ => trivial) (fun s _ => ⟨hB s, trivial⟩) s trivial
  rw [copyP, sem_seqP, hloop, Part.bind_some, sem_moveP (Ne.symm hru)]
  congr 1
  funext j
  by_cases hju : j = u
  · subst hju; simp [hu, Ne.symm htu]
  · by_cases hjr : j = r
    · subst hjr; simp [Function.update_of_ne (Ne.symm hru), hu, Ne.symm htu, hru, hrt]
    · by_cases hjt : j = t
      · subst hjt; simp [hju, hjr]
      · simp [hju, hjr, hjt]

/-- A counting loop of copies: `t += s n · s r`, and the counter `n` is emptied. -/
theorem sem_loopP_copyP {n r t u : ℕ} (hnr : n ≠ r) (hnt : n ≠ t) (hnu : n ≠ u) (hrt : r ≠ t)
    (hru : r ≠ u) (htu : t ≠ u) (s : ℕ → ℕ) (hu : s u = 0) :
    sem (loopP n (copyP r t u)) s =
      Part.some (fun j => if j = n then 0 else if j = t then s t + s n * s r else s j) := by
  have h := sem_loopP_add n (copyP r t u) (by simp [copyP, length_seqP, loopP, moveP])
    (fun j => if j = t then s r else 0) (by simp [hnt])
    (fun x => x u = 0 ∧ x r = s r)
    (fun x v hx => ⟨by rw [Function.update_of_ne (Ne.symm hnu)]; exact hx.1,
      by rw [Function.update_of_ne (Ne.symm hnr)]; exact hx.2⟩)
    (fun x hx => by
      rw [sem_copyP hrt hru htu x hx.1]
      refine ⟨?_, ?_, ?_⟩
      · congr 1; funext j
        by_cases hj : j = t
        · subst hj; simp [hx.2]
        · simp [hj]
      · simp [Ne.symm htu, hx.1]
      · simp [hrt, hx.2]) s ⟨hu, rfl⟩
  rw [h]
  congr 1
  funext j
  by_cases hj : j = n
  · subst hj; simp
  · rw [Function.update_of_ne hj]
    by_cases hjt : j = t
    · subst hjt; simp [hj]
    · simp [hj, hjt]

/-! ## The prelude computes `k = U²+v` and `i = wU+z` -/

theorem sem_kiPrelude (e U v w z : ℕ) :
    sem kiPrelude (seedRegs e U v w z) = Part.some (regs3 e (U ^ 2 + v) (w * U + z)) := by
  unfold kiPrelude
  rw [sem_seqP, sem_copyP (by decide) (by decide) (by decide) _ (by simp [seedRegs]),
    Part.bind_some, sem_seqP,
    sem_loopP_copyP (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) _
      (by simp [seedRegs]),
    Part.bind_some, sem_seqP,
    sem_loopP_copyP (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) _
      (by simp [seedRegs]),
    Part.bind_some, sem_seqP, sem_clearP, Part.bind_some, sem_seqP,
    sem_moveP (by decide), Part.bind_some, sem_moveP (by decide)]
  congr 1
  funext j
  rcases j with _ | _ | _ | _ | _ | _ | _ | j
  all_goals simp [seedRegs, regs3]
  all_goals ring

/-- **`PreludeComputesKI`.** -/
theorem preludeComputesKI_proof : PreludeComputesKI := by
  intro e U v w z
  have hc : Closed kiPrelude := by unfold kiPrelude; exact closed_seqP _ _
  rw [closed_eval hc, sem_kiPrelude, Part.map_eq_map, Part.map_some]

end RobustGap
