import LocalField.TapeCompiler
import LocalField.Decoder
import RobustGap.C3b
import RobustGap.FiniteControl

namespace LocalField

open RobustGap StateTransition

private theorem decode_encoded_row {t pc : ℕ} {i : CMInstr ℕ}
    (h : instructionAt t pc = encodeInstruction pc i) :
    twoCounterInstruction t pc = encodedInstruction pc i := by
  rw [← encode_instruction_roundtrip pc i 0]
  change (match instructionAt t pc with | 0 => _ | _ + 1 => _) =
    (match instructionAt (tapeCons (encodeInstruction pc i) 0) 0 with | 0 => _ | _ + 1 => _)
  rw [h, show instructionAt (tapeCons (encodeInstruction pc i) 0) 0 =
    encodeInstruction pc i from tapeHead_cons _ _]

private def relocate {Q R : Type} (label : Q → R) : CMInstr Q → CMInstr R
  | .incA q => .incA (label q)
  | .incB q => .incB (label q)
  | .decA q z => .decA (label q) (label z)
  | .decB q z => .decB (label q) (label z)
  | .accept => .accept
  | .reject => .reject

private def live {Q : Type} (M : Q → CMInstr Q) (q : Q) : CMInstr Q :=
  match M q with
  | .reject => .incA q
  | i => i

private theorem live_accept_iff {Q : Type} (M : Q → CMInstr Q) (q : Q) :
    live M q = .accept ↔ M q = .accept := by
  cases h : M q <;> simp [live, h]

private theorem cmAccepts_step {Q : Type} {M : Q → CMInstr Q} {q r : Q} {a b x y : ℕ}
    (h : cmStep M (q, a, b) = some (r, x, y)) :
    CMAccepts M q a b ↔ CMAccepts M r x y := by
  constructor
  · rintro ⟨v, c, d, hw, hv⟩
    rcases Relation.ReflTransGen.cases_head hw with he | ⟨u, hu, huw⟩
    · cases he
      simp [cmStep, hv] at h
    · have he : u = (r, x, y) := Option.mem_unique hu h
      subst u
      exact ⟨v, c, d, huw, hv⟩
  · rintro ⟨v, c, d, hw, hv⟩
    exact ⟨v, c, d, Relation.ReflTransGen.head h hw, hv⟩

private theorem live_reject_reaches {Q : Type} {M : Q → CMInstr Q} {q : Q} {a b : ℕ}
    {s : Q × ℕ × ℕ} (hq : M q = .reject)
    (h : Reaches (cmStep (live M)) (q, a, b) s) : s.1 = q := by
  induction h with
  | refl => rfl
  | @tail u v _ huv ih =>
    obtain ⟨r, x, y⟩ := u
    change r = q at ih
    subst r
    change cmStep (live M) (q, x, y) = some v at huv
    simp [cmStep, live, hq] at huv
    cases huv
    rfl

private theorem live_accepts_iff {Q : Type} (M : Q → CMInstr Q) (q : Q) (a b : ℕ) :
    CMAccepts (live M) q a b ↔ CMAccepts M q a b := by
  have same_step (s : Q × ℕ × ℕ) (hs : M s.1 ≠ .reject) :
      cmStep (live M) s = cmStep M s := by
    obtain ⟨r, x, y⟩ := s
    cases h : M r <;> simp_all [cmStep, live]
  constructor
  · rintro ⟨r, x, y, hw, hr⟩
    refine ⟨r, x, y, ?_, (live_accept_iff M r).mp hr⟩
    suffices aux : ∀ {s t : Q × ℕ × ℕ}, Reaches (cmStep (live M)) s t →
        live M t.1 = .accept → Reaches (cmStep M) s t by exact aux hw hr
    intro s t h
    induction h using Relation.ReflTransGen.head_induction_on with
    | refl => intro; exact .refl
    | @head u v huv hvw ih =>
      intro hh
      by_cases hu : M u.1 = .reject
      · have hq : t.1 = u.1 := by
          obtain ⟨k, c, d⟩ := u
          exact live_reject_reaches hu (Relation.ReflTransGen.head huv hvw)
        rw [hq, live, hu] at hh
        contradiction
      · exact .head (show cmStep M u = some v from (same_step u hu) ▸ huv) (ih hh)
  · rintro ⟨r, x, y, hw, hr⟩
    refine ⟨r, x, y, ?_, (live_accept_iff M r).mpr hr⟩
    generalize ht : (r, x, y) = t at hw ⊢
    clear ht hr
    induction hw with
    | refl => exact .refl
    | @tail u v _ huv ih =>
      apply Relation.ReflTransGen.tail ih
      change cmStep (live M) u = some v
      rw [same_step u]
      · exact huv
      · intro he
        obtain ⟨k, c, d⟩ := u
        change M k = .reject at he
        change cmStep M (k, c, d) = some v at huv
        simp [cmStep, he] at huv

private theorem step_target {Q : Type} {M : Q → CMInstr Q} {q r : Q} {a b x y : ℕ}
    (h : cmStep M (q, a, b) = some (r, x, y)) : r ∈ (M q).targets := by
  cases e : M q <;> simp [cmStep, e] at h
  all_goals first
    | simp [CMInstr.targets, h.1.symm]
    | split at h <;> simp only [Option.some.injEq, Prod.mk.injEq] at h <;>
        simp [CMInstr.targets, h.1.symm]

private theorem relocate_step {Q R : Type} (label : Q → R) (M : Q → CMInstr Q)
    (N : R → CMInstr R) (q : Q) (a b : ℕ) (h : N (label q) = relocate label (M q)) :
    cmStep N (label q, a, b) =
      (cmStep M (q, a, b)).map (fun s => (label s.1, s.2)) := by
  cases e : M q <;> simp [cmStep, h, e, relocate] <;> split <;> rfl

private theorem relocated_accepts {Q R : Type} (label : Q → R) (M : Q → CMInstr Q)
    (N : R → CMInstr R) (S : Set Q)
    (closed : ∀ q ∈ S, ∀ r ∈ (M q).targets, r ∈ S)
    (agrees : ∀ q ∈ S, N (label q) = relocate label (live M q))
    (q : Q) (hq : q ∈ S) (a b : ℕ) :
    CMAccepts N (label q) a b ↔ CMAccepts M q a b := by
  rw [← live_accepts_iff M q a b]
  let tr : (Q × ℕ × ℕ) → (R × ℕ × ℕ) → Prop :=
    fun s t => s.1 ∈ S ∧ t = (label s.1, s.2)
  have start : tr (q, a, b) (label q, a, b) := ⟨hq, rfl⟩
  have H : Respects (cmStep (live M)) (cmStep N) tr := by
    rintro ⟨r, x, y⟩ t ⟨hr, rfl⟩
    have hstep := relocate_step label (live M) N r x y (agrees r hr)
    cases hs : cmStep (live M) (r, x, y) with
    | some s =>
      obtain ⟨u, c, d⟩ := s
      refine ⟨_, ⟨?_, rfl⟩, .single (hstep.trans (congrArg (Option.map _) hs))⟩
      have hu := step_target hs
      cases e : M r
      all_goals rw [live, e] at hu
      all_goals first
        | exact closed r hr u (by simpa [e] using hu)
        | simp [CMInstr.targets] at hu; rwa [hu]
    | none => exact hstep.trans (congrArg (Option.map _) hs)
  have accept (r : Q) (hr : r ∈ S) :
      N (label r) = .accept ↔ live M r = .accept := by
    rw [agrees r hr]
    cases live M r <;> simp [relocate]
  constructor
  · rintro ⟨r, x, y, hw, hr⟩
    obtain ⟨⟨u, c, d⟩, ⟨hu, he⟩, h⟩ := tr_eval_rev H start
      (mem_eval.2 ⟨hw, by simp [cmStep, hr]⟩)
    have he' : r = label u := congrArg Prod.fst he
    exact ⟨u, c, d, (mem_eval.1 h).1, (accept u hu).mp (he' ▸ hr)⟩
  · rintro ⟨r, x, y, hw, hr⟩
    obtain ⟨_, ⟨hu, rfl⟩, h⟩ := tr_eval H start
      (mem_eval.2 ⟨hw, by simp [cmStep, hr]⟩)
    exact ⟨label r, x, y, (mem_eval.1 h).1, (accept r hu).mpr hr⟩

/-- Row zero jumps over the fixed interpreter to the input loader. The loader increments A
once per row, then jumps back to the interpreter's entry with B still zero. -/
private def loadTape (body : List ℕ) (entry seed : ℕ) : ℕ :=
  tape (encodeInstruction 0 (.decB (body.length + 1) (body.length + 1)) ::
    (body ++ (List.range seed).map (fun j => 4 * (body.length + 2 + j) + 1) ++
      [encodeInstruction 0 (.decB entry entry)]))

private theorem loadTape_body {body : List ℕ} {entry seed pc row : ℕ} (h : body[pc]? = some row) :
    instructionAt (loadTape body entry seed) (pc + 1) = row := by
  have hp : pc < body.length := List.getElem?_eq_some_iff.mp h |>.1
  rw [loadTape, instructionAt_tape, List.getElem?_cons_succ, List.getElem?_append_left,
    List.getElem?_append_left hp, h]
  · rfl
  · simpa using hp.trans_le (Nat.le_add_right _ _)

private theorem loadTape_runs (body : List ℕ) (entry seed : ℕ) :
    physicalBlankHalts (loadTape body entry seed) ↔
      CMAccepts (twoCounterInstruction (loadTape body entry seed)) entry seed 0 := by
  let t := loadTape body entry seed
  let n := body.length
  have initial : twoCounterInstruction t 0 = .decB (n + 1) (n + 1) :=
    @decode_encoded_row t 0 (.decB (n + 1) (n + 1)) (by
      simp [t, n, loadTape, instructionAt_tape])
  have fill (j : ℕ) (hj : j < seed) :
      twoCounterInstruction t (n + 1 + j) = .incA (n + 2 + j) := by
    apply @decode_encoded_row _ _ (.incA (n + 2 + j))
    have hi : n + j < (body ++ (List.range seed).map
        (fun j => 4 * (body.length + 2 + j) + 1)).length := by
      simpa [n] using hj
    have hpc : n + 1 + j = (n + j) + 1 := by omega
    dsimp only [t]
    rw [hpc, loadTape, instructionAt_tape, List.getElem?_cons_succ,
      List.getElem?_append_left hi, List.getElem?_append_right (by omega)]
    simp [n, List.getElem?_range hj, encodeInstruction]
  have finish : twoCounterInstruction t (n + 1 + seed) = .decB entry entry := by
    apply @decode_encoded_row _ _ (.decB entry entry)
    have hpc : n + 1 + seed = (n + seed) + 1 := by omega
    dsimp only [t]
    rw [hpc, loadTape, instructionAt_tape, List.getElem?_cons_succ, List.getElem?_append_right]
    · simp [n, encodeInstruction]
    · simp [n]
  have fill_run (j : ℕ) (hj : j ≤ seed) :
      CMAccepts (twoCounterInstruction t) (n + 1) 0 0 ↔
      CMAccepts (twoCounterInstruction t) (n + 1 + j) j 0 := by
    induction j with
    | zero => rfl
    | succ j ih =>
      refine (ih (by omega)).trans (cmAccepts_step ?_)
      simp [cmStep, fill j (by omega), show n + 2 + j = n + 1 + (j + 1) by omega]
  exact (cmAccepts_step (show cmStep (twoCounterInstruction t) (0, 0, 0) =
    some (n + 1, 0, 0) by simp [cmStep, initial])).trans <|
      (fill_run seed le_rfl).trans (cmAccepts_step (by simp [cmStep, finish]))

private theorem primrec_tape : Primrec tape := by
  unfold tape
  have hcons : Primrec₂ (fun (_ : List ℕ) (p : ℕ × ℕ) => tapeCons p.1 p.2) := by
    have power := Primrec₂.unpaired'.mp Nat.Primrec.pow
    exact Primrec.nat_mul.comp
      (power.comp (Primrec.const 2) (Primrec.fst.comp Primrec.snd))
      (Primrec.succ.comp (Primrec.nat_mul.comp (Primrec.const 2) (Primrec.snd.comp Primrec.snd)))
  exact Primrec.list_foldr Primrec.id (Primrec.const 0) hcons

private theorem primrec_loadTape (body : List ℕ) (entry : ℕ) : Primrec (loadTape body entry) := by
  have hrows : Primrec fun seed =>
      (List.range seed).map (fun j => 4 * (body.length + 2 + j) + 1) := by
    apply Primrec.list_map Primrec.list_range
    exact Primrec.succ.comp (Primrec.nat_mul.comp (Primrec.const 4)
      (Primrec.nat_add.comp (Primrec.const (body.length + 2)) Primrec.snd))
  refine primrec_tape.comp ?_
  exact Primrec.list_cons.comp (Primrec.const _)
    (Primrec.list_append.comp (Primrec.list_append.comp (Primrec.const body) hrows)
      (Primrec.const [encodeInstruction 0 (.decB entry entry)]))

/-- Any fixed finite-control counter program admits a computable blank-tape loader for A. -/
private theorem finiteControl_load {Q : Type} (M : Q → CMInstr Q) (S : Set Q)
    (finite : S.Finite) (closed : ∀ q ∈ S, ∀ r ∈ (M q).targets, r ∈ S)
    (q₀ : Q) (hq₀ : q₀ ∈ S) :
    ∃ f : ℕ → ℕ, Computable f ∧ ∀ a, physicalBlankHalts (f a) ↔ CMAccepts M q₀ a 0 := by
  classical
  let roles := finite.toFinset.toList
  let label (q : Q) := roles.idxOf q + 1
  let body := roles.mapIdx (fun j q => encodeInstruction (j + 1) (relocate label (M q)))
  refine ⟨loadTape body (label q₀), (primrec_loadTape body (label q₀)).to_comp, fun a => ?_⟩
  refine (loadTape_runs body (label q₀) a).trans
    (relocated_accepts label M _ S closed ?_ q₀ hq₀ a 0)
  intro q hq
  have hm : q ∈ roles := Finset.mem_toList.mpr (finite.mem_toFinset.mpr hq)
  have hi := List.idxOf_lt_length_iff.mpr hm
  have hrow : body[roles.idxOf q]? =
      some (encodeInstruction (label q) (relocate label (M q))) := by
    dsimp only [body]
    rw [List.getElem?_mapIdx, List.getElem?_eq_getElem hi, List.getElem_idxOf hi]
    rfl
  rw [decode_encoded_row (loadTape_body (entry := label q₀) (seed := a) hrow)]
  cases e : M q <;> simp [e, live, relocate, encodedInstruction, label]

private theorem universalOnBlank : ∃ P : RegProg, ∀ n,
    RegHalts P (fun i => if i = 0 then n else 0) ↔ blankCodeHalts n := by
  have hinput : Computable (fun v : List.Vector ℕ 1 => v.get 0) :=
    Computable.vector_get.comp Computable.id (Computable.const 0)
  have hf : Nat.Partrec' (fun v : List.Vector ℕ 1 => univRun (v.get 0) 0) :=
    Nat.Partrec'.part_iff.2
      (Nat.Partrec.Code.eval_part.comp ((Computable.ofNat Nat.Partrec.Code).comp hinput)
        (Computable.const 0))
  obtain ⟨P, hP⟩ := registerUniversal_proof 1 _ hf
  refine ⟨P, fun n => ?_⟩
  let v : List.Vector ℕ 1 := ⟨[n], rfl⟩
  have hs : vecRegs v = fun i => if i = 0 then n else 0 := by
    funext i
    cases i <;> simp [vecRegs, v, List.Vector.get]
  exact hs ▸ hP v

private theorem godel_blankInput (K n : ℕ) :
    godelCode regPrime K (fun i => if i = 0 then n else 0) =
      if K = 0 then 1 else 2 ^ n := by
  by_cases hK : K = 0
  · simp [hK, godelCode]
  · rw [godelCode, ite_eq_right hK, Finset.prod_eq_single 0]
    · simp [regPrime, Nat.nth_prime_zero_eq_two]
    · intro i _ hi
      simp [hi]
    · intro h
      exact (h (Finset.mem_range.mpr (Nat.pos_of_ne_zero hK))).elim

/-- A computable many-one reduction to the paper's exact numbered tape format. -/
theorem physicalBlankHalts_reduction :
    ∃ f : ℕ → ℕ, Computable f ∧ ∀ n, physicalBlankHalts (f n) ↔ blankCodeHalts n := by
  obtain ⟨P, hP⟩ := universalOnBlank
  let K := regBound P
  let clock := regPrime K
  obtain ⟨S, hfinite, hstart, hclosed⟩ := twoCounterFiniteControl_proof P regPrime clock
  obtain ⟨f, hf, hcorrect⟩ := finiteControl_load (godelProg P regPrime clock)
    S hfinite hclosed (gotoRole P 0) hstart
  let seed (n : ℕ) := if K = 0 then 1 else 2 ^ n
  have hseed : Computable seed := by
    by_cases hK : K = 0
    · simpa [seed, hK] using (Computable.const (α := ℕ) 1)
    · simpa [seed, hK] using
        ((Primrec₂.unpaired'.mp Nat.Primrec.pow).comp (Primrec.const 2) Primrec.id).to_comp
  refine ⟨f ∘ seed, hf.comp hseed, fun n => (hcorrect (seed n)).trans ?_⟩
  have hsim := twoCounterSimulates_proof P regPrime clock
    (fun i _ => regPrime_prime i) (fun _ _ _ _ he => regPrime_strictMono.injective he)
    (regPrime_prime _) (fun _ hi => regPrime_strictMono hi) (fun i => if i = 0 then n else 0)
  rw [godel_blankInput] at hsim
  exact hsim.symm.trans (hP n)

theorem physicalBlankHalts_undecidable : ¬ ComputablePred physicalBlankHalts := by
  intro h
  apply blankCodeHalts_undecidable
  rw [ComputablePred.computable_iff] at h ⊢
  obtain ⟨f, hf, hred⟩ := physicalBlankHalts_reduction
  obtain ⟨b, hb, he⟩ := h
  refine ⟨b ∘ f, hb.comp hf, ?_⟩
  funext n
  simpa only [Function.comp_apply, hred n] using congrFun he (f n)

end LocalField
