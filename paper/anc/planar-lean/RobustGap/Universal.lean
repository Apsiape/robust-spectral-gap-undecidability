import RobustGap.RegMachine

/-!
# C3b: register programs are universal (`RegisterUniversal`)

Every partial recursive function in Mathlib's vector basis `Nat.Partrec'` (built from `Nat.Primrec'`
by composition and unbounded search) has a register program. The proof is by induction on the
derivation; the programs are built from the blocks of `RegMachine` (sequencing, counting loops,
transfer loops). `Computes P b n f`: started with the arguments in registers `b, …, b+n-1` and
zeros from `b+n` on, `P` halts iff `f v` is defined, with `f v` in register `b+n` and every other
register unchanged.

* `callP`: a subroutine call: copy arguments to a fresh block, run a program, move its result,
  clear the block (`sem_callP`).
* `computes_comp` (composition, through `argsP` and `sem_argsP`), `computes_prec` (primitive
  recursion, a counting loop), `computes_rfind` (unbounded search, a loop that halts exactly when
  a zero is found).
* `registerUniversal_proof : RegisterUniversal`.
-/

open StateTransition

namespace RobustGap

set_option hygiene false in
/-- Close a pointwise goal about register states after `split_ifs` (uses the local hypothesis `hz`:
the registers from the output on are empty). -/
local macro "reg_close" : tactic => `(tactic| first
  | omega
  | rfl
  | (rw [Nat.zero_add])
  | (rw [Nat.add_zero])
  | (subst_vars; first | exact (hz _ (by omega)).symm | exact hz _ (by omega)))

/-! ## Specification -/

/-- `P` computes the partial function `f` of `n` arguments at base `b`. -/
def Computes (P : RegProg) (b n : ℕ) (f : List.Vector ℕ n →. ℕ) : Prop :=
  ∀ (s : ℕ → ℕ) (v : List.Vector ℕ n), (∀ i : Fin n, s (b + i) = v.get i) →
    (∀ j, b + n ≤ j → s j = 0) →
    sem P s = (f v).map (fun y => Function.update s (b + n) y)

theorem Computes.congr {P : RegProg} {b n : ℕ} {f g : List.Vector ℕ n →. ℕ} (h : Computes P b n f)
    (hfg : ∀ v, f v = g v) : Computes P b n g := by
  have : f = g := funext hfg
  rwa [← this]

/-! ## Blocks of registers -/

theorem sem_nil (s : ℕ → ℕ) : sem [] s = Part.some s := by
  unfold sem
  rw [eval_terminal (P := []) (c := (0, s)) rfl, Part.map_some]

/-- Empty the registers `B, …, B+n-1`. -/
def clearBlockP (B : ℕ) : ℕ → RegProg
  | 0 => []
  | n + 1 => seqP (clearBlockP B n) (clearP (B + n))

theorem sem_clearBlockP (B : ℕ) : ∀ (n : ℕ) (s : ℕ → ℕ),
    sem (clearBlockP B n) s = Part.some (fun j => if B ≤ j ∧ j < B + n then 0 else s j)
  | 0, s => by
    rw [clearBlockP, sem_nil]
    congr 1
    funext j
    rw [ite_eq_right (by omega)]
  | n + 1, s => by
    rw [clearBlockP, sem_seqP, sem_clearBlockP B n s, Part.bind_some, sem_clearP]
    congr 1
    funext j
    simp only [Function.update_apply]
    split_ifs <;> omega

/-- Copy the registers `src 0, …, src (n-1)` into `dst, …, dst+n-1`, through the temporary `u`. -/
def copyFnP (src : ℕ → ℕ) (dst u : ℕ) : ℕ → RegProg
  | 0 => []
  | n + 1 => seqP (copyFnP src dst u n) (copyP (src n) (dst + n) u)

theorem sem_copyFnP (src : ℕ → ℕ) (dst u : ℕ) : ∀ (n : ℕ) (s : ℕ → ℕ),
    (∀ i < n, src i < dst) → dst + n ≤ u → s u = 0 → (∀ i < n, s (dst + i) = 0) →
    ∃ S, sem (copyFnP src dst u n) s = Part.some S ∧
      (∀ j, (j < dst ∨ dst + n ≤ j) → S j = s j) ∧ (∀ i < n, S (dst + i) = s (src i))
  | 0, s, _, _, _, _ =>
    ⟨s, by rw [copyFnP, sem_nil], fun _ _ => rfl, fun i hi => absurd hi (Nat.not_lt_zero _)⟩
  | n + 1, s, hsrc, hu, hs0, hz => by
    obtain ⟨S, hS, hout, hin⟩ := sem_copyFnP src dst u n s (fun i hi => hsrc i (by omega))
      (by omega) hs0 (fun i hi => hz i (by omega))
    have hsn : src n < dst := hsrc n (by omega)
    have hSu : S u = 0 := by rw [hout u (by omega)]; exact hs0
    rw [copyFnP, sem_seqP, hS, Part.bind_some,
      sem_copyP (r := src n) (t := dst + n) (u := u) (by omega) (by omega) (by omega) S hSu]
    refine ⟨_, rfl, fun j hj => ?_, fun i hi => ?_⟩
    · show (if j = dst + n then S (dst + n) + S (src n) else S j) = s j
      rw [ite_eq_right (by omega)]
      exact hout j (by omega)
    · show (if dst + i = dst + n then S (dst + n) + S (src n) else S (dst + i)) = s (src i)
      by_cases h : i = n
      · rw [h, ite_eq_left rfl, hout (dst + n) (by omega), hz n (by omega), hout (src n) (by omega),
          Nat.zero_add]
      · rw [ite_eq_right (by omega)]
        exact hin i (by omega)

/-- A subroutine call: copy the arguments `src 0, …, src (n-1)` to the block at `B`, run `P` there,
move its result into `out`, and clear the block. -/
def callP (P : RegProg) (n : ℕ) (src : ℕ → ℕ) (B out : ℕ) : RegProg :=
  seqP (copyFnP src B (B + n) n) (seqP P (seqP (moveP (B + n) out) (clearBlockP B n)))

theorem sem_callP {P : RegProg} {n B out : ℕ} {src : ℕ → ℕ} {f : List.Vector ℕ n →. ℕ}
    (hP : Computes P B n f) (hsrc : ∀ i < n, src i < B) (hout : out < B)
    (s : ℕ → ℕ) (hz : ∀ j, B ≤ j → s j = 0) (hs0 : s out = 0) :
    sem (callP P n src B out) s =
      (f (List.Vector.ofFn fun i : Fin n => s (src i))).map (fun y => Function.update s out y) := by
  obtain ⟨S, hS, hout', hin⟩ := sem_copyFnP src B (B + n) n s hsrc le_rfl (hz _ (by omega))
    (fun i _ => hz _ (by omega))
  have hP' := hP S (List.Vector.ofFn fun i : Fin n => s (src i))
    (fun i => by rw [List.Vector.get_ofFn]; exact hin i i.2)
    (fun j hj => by rw [hout' j (Or.inr hj)]; exact hz j (by omega))
  have hSo : S out = 0 := by rw [hout' out (Or.inl hout)]; exact hs0
  unfold callP
  rw [sem_seqP, hS, Part.bind_some, sem_seqP, hP', Part.bind_map, ← Part.bind_some_eq_map]
  congr 1
  funext y
  rw [sem_seqP, sem_moveP (by omega), Part.bind_some, sem_clearBlockP]
  congr 1
  funext j
  by_cases h1 : B ≤ j ∧ j < B + n
  · rw [ite_eq_left h1, Function.update_of_ne (by omega), hz j h1.1]
  · rw [ite_eq_right h1]
    by_cases h2 : j = B + n
    · rw [ite_eq_left h2, Function.update_of_ne (by omega), hz j (by omega)]
    · rw [ite_eq_right h2]
      by_cases h3 : j = out
      · rw [ite_eq_left h3, h3, Function.update_self, Function.update_self,
          Function.update_of_ne (by omega), hSo, Nat.zero_add]
      · rw [ite_eq_right h3, Function.update_of_ne h3, Function.update_of_ne h2,
          hout' j (by omega)]

/-! ## Composition -/

/-- Evaluate the subroutines `Ps 0, Ps 1, …` on the arguments at `b, …, b+m-1`, writing their
results to `R, R+1, …` (scratch block at `B`). -/
def argsP (m b B : ℕ) : ∀ {n : ℕ}, (Fin n → RegProg) → ℕ → RegProg
  | 0, _, _ => []
  | _ + 1, Ps, R =>
    seqP (callP (Ps 0) m (fun i => b + i) B R) (argsP m b B (fun i => Ps i.succ) (R + 1))

/-- The registers `s` with the vector `ys` written at `R, R+1, …`. -/
def setVec (s : ℕ → ℕ) (R : ℕ) {n : ℕ} (ys : List.Vector ℕ n) : ℕ → ℕ :=
  fun j => if R ≤ j ∧ j < R + n then ys.toList.getD (j - R) 0 else s j

theorem vector_get_eq_getD {n : ℕ} (ys : List.Vector ℕ n) (i : Fin n) :
    ys.get i = ys.toList.getD i 0 := by
  rw [List.getD_eq_getElem _ _ (by rw [List.Vector.toList_length]; exact i.2)]
  rw [List.Vector.get_eq_get_toList, List.get_eq_getElem]
  rfl

theorem ofFn_setVec (s : ℕ → ℕ) (R : ℕ) {n : ℕ} (ys : List.Vector ℕ n) :
    (List.Vector.ofFn fun i : Fin n => setVec s R ys (R + i)) = ys := by
  apply List.Vector.ext
  intro i
  rw [List.Vector.get_ofFn, setVec, ite_eq_left (by omega), Nat.add_sub_cancel_left,
    vector_get_eq_getD]

theorem setVec_cons (s : ℕ → ℕ) (R y : ℕ) {n : ℕ} (ys : List.Vector ℕ n) :
    setVec (Function.update s R y) (R + 1) ys = setVec s R (y ::ᵥ ys) := by
  funext j
  unfold setVec
  rw [List.Vector.toList_cons]
  by_cases h0 : j = R
  · rw [ite_eq_right (by omega), ite_eq_left (by omega), h0, Function.update_self, Nat.sub_self,
      List.getD_cons_zero]
  · by_cases h1 : R + 1 ≤ j ∧ j < R + 1 + n
    · rw [ite_eq_left h1, ite_eq_left (by omega), show j - R = j - (R + 1) + 1 by omega,
        List.getD_cons_succ]
    · rw [ite_eq_right h1, ite_eq_right (by omega), Function.update_of_ne h0]

theorem sem_argsP {m b B : ℕ} : ∀ {n : ℕ} (Ps : Fin n → RegProg)
    (g : Fin n → List.Vector ℕ m →. ℕ) (_ : ∀ i, Computes (Ps i) B m (g i)) (R : ℕ)
    (_ : b + m ≤ R) (_ : R + n ≤ B) (s : ℕ → ℕ) (v : List.Vector ℕ m)
    (_ : ∀ i : Fin m, s (b + i) = v.get i) (_ : ∀ j, R ≤ j → s j = 0),
    sem (argsP m b B Ps R) s = (List.Vector.mOfFn fun i => g i v).map (setVec s R)
  | 0, Ps, g, _, R, _, _, s, v, _, _ => by
    rw [argsP, sem_nil, List.Vector.mOfFn, Part.pure_eq_some, Part.map_some]
    congr 1
    funext j
    unfold setVec
    rw [ite_eq_right (by omega)]
  | n + 1, Ps, g, hg, R, hbR, hRB, s, v, hin, hz => by
    have hv : (List.Vector.ofFn fun i : Fin m => s (b + i)) = v :=
      List.Vector.ext fun i => by rw [List.Vector.get_ofFn, hin]
    rw [argsP, sem_seqP, sem_callP (hg 0) (fun i hi => by omega) (by omega) s
      (fun j hj => hz j (by omega)) (hz R le_rfl), hv, Part.bind_map, List.Vector.mOfFn,
      Part.bind_eq_bind, Part.map_bind]
    congr 1
    funext y
    rw [sem_argsP (fun i => Ps i.succ) (fun i => g i.succ) (fun i => hg i.succ) (R + 1) (by omega)
      (by omega) _ v (fun i => by rw [Function.update_of_ne (by omega)]; exact hin i)
      (fun j hj => by rw [Function.update_of_ne (by omega)]; exact hz j (by omega)),
      Part.bind_eq_bind, Part.map_bind, ← Part.bind_some_eq_map]
    congr 1
    funext ys
    rw [Part.pure_eq_some, Part.map_some, setVec_cons]

/-- **Composition.** -/
theorem computes_comp {m n : ℕ} {f : List.Vector ℕ n →. ℕ} {g : Fin n → List.Vector ℕ m →. ℕ}
    (hf : ∀ B, ∃ P, Computes P B n f) (hg : ∀ i B, ∃ P, Computes P B m (g i)) (b : ℕ) :
    ∃ P, Computes P b m (fun v => (List.Vector.mOfFn fun i => g i v) >>= f) := by
  obtain ⟨R, hR⟩ : ∃ R, R = b + m + 1 := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B, B = R + n := ⟨_, rfl⟩
  choose Pg hPg using fun i => hg i B
  obtain ⟨Pf, hPf⟩ := hf B
  refine ⟨seqP (argsP m b B Pg R) (seqP (callP Pf n (fun i => R + i) B (b + m)) (clearBlockP R n)),
    ?_⟩
  intro s v hin hz
  beta_reduce
  rw [sem_seqP, sem_argsP Pg g hPg R (by omega) (by omega) s v hin (fun j hj => hz j (by omega)),
    Part.bind_map]
  change _ = Part.map _ ((List.Vector.mOfFn fun i => g i v).bind f)
  refine Eq.trans ?_ (Part.map_bind f (List.Vector.mOfFn fun i => g i v) _).symm
  congr 1
  funext ys
  have hzero : ∀ j, B ≤ j → setVec s R ys j = 0 := fun j hj => by
    unfold setVec; rw [ite_eq_right (by omega)]; exact hz j (by omega)
  have hout : setVec s R ys (b + m) = 0 := by
    unfold setVec; rw [ite_eq_right (by omega)]; exact hz _ le_rfl
  rw [sem_seqP, sem_callP hPf (fun i hi => by omega) (by omega) _ hzero hout, ofFn_setVec,
    Part.bind_map, ← Part.bind_some_eq_map]
  congr 1
  funext y
  rw [sem_clearBlockP]
  congr 1
  funext j
  by_cases h1 : R ≤ j ∧ j < R + n
  · rw [ite_eq_left h1, Function.update_of_ne (by omega), hz j (by omega)]
  · rw [ite_eq_right h1]
    by_cases h2 : j = b + m
    · rw [h2, Function.update_self, Function.update_self]
    · rw [Function.update_of_ne h2, Function.update_of_ne h2]
      unfold setVec
      rw [ite_eq_right h1]

/-! ## Zero, successor, projections -/

theorem computes_zero (b : ℕ) : Computes [] b 0 (fun _ => Part.some 0) := by
  intro s v _ hz
  rw [sem_nil, Part.map_some]
  congr 1
  funext j
  by_cases h : j = b + 0
  · rw [h, Function.update_self, hz _ le_rfl]
  · rw [Function.update_of_ne h]

theorem computes_succ (b : ℕ) :
    Computes (seqP (copyP b (b + 1) (b + 2)) (incP (b + 1))) b 1
      (fun v => Part.some (Nat.succ v.head)) := by
  intro s v hin hz
  have h0 : s b = v.head := by
    have := hin 0
    simp only [Fin.val_zero, Nat.add_zero] at this
    rw [this, List.Vector.get_zero]
  rw [sem_seqP, sem_copyP (by omega) (by omega) (by omega) s (hz _ (by omega)), Part.bind_some,
    sem_incP, Part.map_some]
  congr 1
  funext j
  by_cases h : j = b + 1
  · rw [h, Function.update_self, Function.update_self, ite_eq_left rfl, hz (b + 1) le_rfl, h0, Nat.zero_add]
  · rw [Function.update_of_ne h, Function.update_of_ne h, ite_eq_right h]

theorem computes_get {n : ℕ} (i : Fin n) (b : ℕ) :
    Computes (copyP (b + i) (b + n) (b + n + 1)) b n (fun v => Part.some (v.get i)) := by
  intro s v hin hz
  rw [sem_copyP (by omega) (by omega) (by omega) s (hz _ (by omega)), Part.map_some, hin i]
  congr 1
  funext j
  by_cases h : j = b + n
  · rw [h, Function.update_self, ite_eq_left rfl, hz (b + n) le_rfl, Nat.zero_add]
  · rw [Function.update_of_ne h, ite_eq_right h]

/-! ## Primitive recursion -/

/-- **Primitive recursion**, by a counting loop. -/
theorem computes_prec {n : ℕ} {f : List.Vector ℕ n → ℕ} {g : List.Vector ℕ (n + 2) → ℕ}
    (hf : ∀ B, ∃ P, Computes P B n (fun v => Part.some (f v)))
    (hg : ∀ B, ∃ P, Computes P B (n + 2) (fun v => Part.some (g v))) (b : ℕ) :
    ∃ P, Computes P b (n + 1) (fun v : List.Vector ℕ (n + 1) =>
      Part.some (v.head.rec (f v.tail) fun y IH => g (y ::ᵥ IH ::ᵥ v.tail))) := by
  obtain ⟨acc, hacc⟩ : ∃ x, x = b + (n + 1) := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ x, x = b + n + 2 := ⟨_, rfl⟩
  obtain ⟨cnt, hcnt⟩ : ∃ x, x = b + n + 3 := ⟨_, rfl⟩
  obtain ⟨t, ht⟩ : ∃ x, x = b + n + 4 := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ x, x = b + n + 5 := ⟨_, rfl⟩
  obtain ⟨Pf, hPf⟩ := hf B
  obtain ⟨Pg, hPg⟩ := hg B
  let srcG : ℕ → ℕ := fun i => if i = 0 then y else if i = 1 then acc else b + 1 + (i - 2)
  let body : RegProg :=
    seqP (callP Pg (n + 2) srcG B t) (seqP (clearP acc) (seqP (moveP t acc) (incP y)))
  refine ⟨seqP (callP Pf n (fun i => b + 1 + i) B acc)
    (seqP (copyP b cnt B) (seqP (loopP cnt body) (clearP y))), ?_⟩
  intro s v hin hz
  have hzB : ∀ j, B ≤ j → s j = 0 := fun j hj => hz j (by omega)
  -- the recursion values and the loop states
  let Fv : ℕ → ℕ := fun j => Nat.rec (f v.tail) (fun y IH => g (y ::ᵥ IH ::ᵥ v.tail)) j
  let St : ℕ → ℕ → ℕ → ℕ := fun j c k =>
    if k = acc then Fv j else if k = y then j else if k = cnt then c else s k
  have hya : y ≠ acc := by omega
  have hca : cnt ≠ acc := by omega
  have hcy : cnt ≠ y := by omega
  have hSt_acc : ∀ j c, St j c acc = Fv j := fun j c => by simp only [St, ↓reduceIte]
  have hSt_y : ∀ j c, St j c y = j := fun j c => by simp only [St, hya, ↓reduceIte]
  have hSt_cnt : ∀ j c, St j c cnt = c := fun j c => by simp only [St, hca, hcy, ↓reduceIte]
  have hSt_other : ∀ j c k, k ≠ acc → k ≠ y → k ≠ cnt → St j c k = s k :=
    fun j c k h1 h2 h3 => by simp only [St, h1, h2, h3, ↓reduceIte]
  have hStz : ∀ j c k, B ≤ k → St j c k = 0 := fun j c k hk => by
    rw [hSt_other j c k (by omega) (by omega) (by omega)]; exact hzB k hk
  have htail : ∀ i : Fin n, s (b + 1 + i) = v.tail.get i := fun i => by
    rw [List.Vector.get_tail_succ, ← hin i.succ, Fin.val_succ]
    congr 1
    omega
  -- one pass of the body
  have hbody : ∀ j c, sem body (St j c) = Part.some (St (j + 1) c) := by
    intro j c
    have hvec : (List.Vector.ofFn fun i : Fin (n + 2) => St j c (srcG i)) =
        (j ::ᵥ Fv j ::ᵥ v.tail) := by
      apply List.Vector.ext
      intro i
      rw [List.Vector.get_ofFn]
      rcases i with ⟨_ | _ | k, hk⟩
      · show St j c (srcG 0) = _
        rw [show srcG 0 = y by simp [srcG], hSt_y]
        rfl
      · show St j c (srcG 1) = _
        rw [show srcG 1 = acc by simp [srcG], hSt_acc]
        rfl
      · show St j c (srcG (k + 2)) = _
        have hk' : k < n := by omega
        rw [show srcG (k + 2) = b + 1 + k by
          simp only [srcG]; rw [ite_eq_right (by omega), ite_eq_right (by omega)]; omega,
          hSt_other j c (b + 1 + k) (by omega) (by omega) (by omega), htail ⟨k, hk'⟩]
        rfl
    have hsrc : ∀ i < n + 2, srcG i < B := fun i hi => by
      simp only [srcG]
      by_cases h0 : i = 0
      · rw [ite_eq_left h0]; omega
      · rw [ite_eq_right h0]
        by_cases h1 : i = 1
        · rw [ite_eq_left h1]; omega
        · rw [ite_eq_right h1]; omega
    have hcall := sem_callP (src := srcG) (out := t) hPg hsrc (by omega) (St j c)
      (hStz j c) (by rw [hSt_other j c t (by omega) (by omega) (by omega)]; exact hz t (by omega))
    rw [hvec, Part.map_some] at hcall
    simp only [body]
    rw [sem_seqP, hcall, Part.bind_some, sem_seqP, sem_clearP, Part.bind_some, sem_seqP,
      sem_moveP (by omega), Part.bind_some, sem_incP]
    congr 1
    funext k
    simp only [Function.update_apply, St]
    split_ifs <;> reg_close
  -- the loop
  have hbodylen : 0 < body.length := by
    simp only [body]
    rw [length_seqP, length_seqP]
    simp [clearP]
  have hloop : ∀ c j, sem (loopP cnt body) (St j c) = Part.some (St (j + c) 0) := by
    intro c
    induction c with
    | zero =>
      intro j
      rw [sem_loopP cnt body hbodylen, ite_eq_left (hSt_cnt j 0), Nat.add_zero]
    | succ c ih =>
      intro j
      rw [sem_loopP cnt body hbodylen, ite_eq_right (by rw [hSt_cnt]; omega), hSt_cnt,
        show Function.update (St j (c + 1)) cnt (c + 1 - 1) = St j c by
          funext k
          simp only [Function.update_apply, St]
          split_ifs <;> reg_close,
        hbody, Part.bind_some, show j + (c + 1) = j + 1 + c by omega]
      exact ih (j + 1)
  -- assemble
  have hfirst := sem_callP (src := fun i => b + 1 + i) (out := acc) hPf (fun i hi => by omega)
    (by omega) s hzB (hz acc (by omega))
  rw [show (List.Vector.ofFn fun i : Fin n => s (b + 1 + i)) = v.tail from
    List.Vector.ext fun i => by rw [List.Vector.get_ofFn, htail], Part.map_some] at hfirst
  have hs_y : s y = 0 := hz y (by omega)
  have hs_cnt : s cnt = 0 := hz cnt (by omega)
  have hs_b : s b = v.head := by
    have := hin 0
    simp only [Fin.val_zero, Nat.add_zero] at this
    rw [this, List.Vector.get_zero]
  have hinit : (fun j => if j = cnt then Function.update s acc (f v.tail) cnt +
        Function.update s acc (f v.tail) b else Function.update s acc (f v.tail) j) =
        St 0 v.head := by
    funext k
    simp only [Function.update_apply, St]
    split_ifs <;> reg_close
  rw [sem_seqP, hfirst, Part.bind_some, sem_seqP,
    sem_copyP (by omega) (by omega) (by omega) _
      (by rw [Function.update_of_ne (by omega)]; exact hzB B le_rfl),
    Part.bind_some, sem_seqP, hinit, hloop, Part.bind_some, sem_clearP, Part.map_some,
    Nat.zero_add]
  congr 1
  funext k
  simp only [Function.update_apply, St]
  split_ifs <;> reg_close

/-! ## Unbounded search -/

/-- **Unbounded search** (`Nat.rfind`), by a loop that stops at the first zero. -/
theorem computes_rfind {n : ℕ} {f : List.Vector ℕ (n + 1) → ℕ}
    (hf : ∀ B, ∃ P, Computes P B (n + 1) (fun v => Part.some (f v))) (b : ℕ) :
    ∃ P, Computes P b n (fun v => Nat.rfind fun k => Part.some (decide (f (k ::ᵥ v) = 0))) := by
  obtain ⟨y, hy⟩ : ∃ x, x = b + n := ⟨_, rfl⟩
  obtain ⟨F, hF⟩ : ∃ x, x = b + n + 1 := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ x, x = b + n + 2 := ⟨_, rfl⟩
  obtain ⟨Pf, hPf⟩ := hf B
  let srcF : ℕ → ℕ := fun i => if i = 0 then y else b + (i - 1)
  let callF : RegProg := callP Pf (n + 1) srcF B F
  let body : RegProg := seqP (clearP F) (seqP (incP y) callF)
  refine ⟨seqP callF (loopP F body), ?_⟩
  intro s v hin hz
  beta_reduce
  have hzB : ∀ j, B ≤ j → s j = 0 := fun j hj => hz j (by omega)
  let T : ℕ → ℕ → ℕ := fun k r => if r = F then f (k ::ᵥ v) else if r = y then k else s r
  have hFy : F ≠ y := by omega
  have hT_F : ∀ k, T k F = f (k ::ᵥ v) := fun k => by simp only [T, ↓reduceIte]
  have hcall : ∀ k, sem callF (Function.update s y k) = Part.some (T k) := by
    intro k
    have hvec : (List.Vector.ofFn fun i : Fin (n + 1) => Function.update s y k (srcF i)) =
        (k ::ᵥ v) := by
      apply List.Vector.ext
      intro i
      rw [List.Vector.get_ofFn]
      rcases i with ⟨_ | i, hi⟩
      · show Function.update s y k (srcF 0) = _
        rw [show srcF 0 = y by simp [srcF], Function.update_self]
        rfl
      · show Function.update s y k (srcF (i + 1)) = _
        rw [show srcF (i + 1) = b + i by
            simp only [srcF]; rw [ite_eq_right (by omega)]; omega,
          Function.update_of_ne (by omega), hin ⟨i, by omega⟩]
        rfl
    have hsrc : ∀ i < n + 1, srcF i < B := fun i hi => by
      simp only [srcF]
      by_cases h0 : i = 0
      · rw [ite_eq_left h0]; omega
      · rw [ite_eq_right h0]; omega
    have h := sem_callP (src := srcF) (out := F) hPf hsrc (by omega) (Function.update s y k)
      (fun j hj => by rw [Function.update_of_ne (by omega)]; exact hzB j hj)
      (by rw [Function.update_of_ne hFy]; exact hz F (by omega))
    rw [hvec, Part.map_some] at h
    simp only [callF]
    rw [h]
    congr 1
    funext r
    simp only [Function.update_apply, T]
  have hbody : ∀ k x, sem body (Function.update (T k) F x) = Part.some (T (k + 1)) := by
    intro k x
    simp only [body]
    rw [sem_seqP, sem_clearP, Part.bind_some, sem_seqP, sem_incP, Part.bind_some,
      show Function.update (Function.update (Function.update (T k) F x) F 0) y
          (Function.update (Function.update (T k) F x) F 0 y + 1) =
          Function.update s y (k + 1) by
        funext r
        simp only [Function.update_apply, T]
        split_ifs <;> reg_close,
      hcall]
  have hbodylen : 0 < body.length := by
    simp only [body]
    rw [length_seqP]
    simp [clearP]
  have hstart : sem callF s = Part.some (T 0) := by
    rw [← hcall 0]
    congr 1
    funext r
    by_cases h : r = y
    · rw [h, Function.update_self, hz y (by omega)]
    · rw [Function.update_of_ne h]
  rw [sem_seqP, hstart, Part.bind_some]
  by_cases hex : ∃ k, f (k ::ᵥ v) = 0
  · -- halting: the first zero
    have hloop : ∀ d j, j + d = Nat.find hex →
        sem (loopP F body) (T j) = Part.some (T (Nat.find hex)) := by
      intro d
      induction d with
      | zero =>
        intro j hj
        rw [Nat.add_zero] at hj
        subst hj
        rw [sem_loopP F body hbodylen, ite_eq_left (by rw [hT_F]; exact Nat.find_spec hex)]
      | succ d ih =>
        intro j hj
        have hne : f (j ::ᵥ v) ≠ 0 := Nat.find_min hex (by omega)
        rw [sem_loopP F body hbodylen, ite_eq_right (by rw [hT_F]; exact hne), hbody,
          Part.bind_some, ih (j + 1) (by omega)]
    have hfind : (Nat.rfind fun k => Part.some (decide (f (k ::ᵥ v) = 0))) =
        Part.some (Nat.find hex) := by
      refine Part.eq_some_iff.2 (Nat.mem_rfind.2 ⟨?_, fun {m} hm => ?_⟩)
      · simp [Nat.find_spec hex]
      · simp [Nat.find_min hex hm]
    rw [hloop _ 0 (Nat.zero_add _), hfind, Part.map_some]
    congr 1
    funext r
    have hfz := Nat.find_spec hex
    simp only [Function.update_apply, T]
    split_ifs <;> first | omega | (subst_vars; rw [hfz, hz _ (by omega)])
  · -- divergence: no zero is ever found
    have hdiv : ¬ (sem (loopP F body) (T 0)).Dom := by
      intro hd
      have := loopP_induction F body hbodylen
        (fun t => ∀ k, t = T k → ∃ k', f (k' ::ᵥ v) = 0)
        (fun t ht k htk => ⟨k, by rw [htk, hT_F] at ht; exact ht⟩)
        (fun t _ IH k htk => IH (T (k + 1)) (by rw [htk, hbody]; exact Part.mem_some _) (k + 1) rfl)
        (T 0) hd 0 rfl
      exact hex this
    have hnd : ¬ (Nat.rfind fun k => Part.some (decide (f (k ::ᵥ v) = 0))).Dom := by
      rintro ⟨k, hk, _⟩
      exact hex ⟨k, by simpa using hk⟩
    rw [Part.eq_none_iff'.2 hdiv, Part.eq_none_iff'.2 hnd, Part.map_none]

/-! ## Universality -/

theorem computes_primrec' {n : ℕ} {f : List.Vector ℕ n → ℕ} (hf : Nat.Primrec' f) :
    ∀ b, ∃ P, Computes P b n (fun v => Part.some (f v)) := by
  induction hf with
  | zero => exact fun b => ⟨[], computes_zero b⟩
  | succ => exact fun b => ⟨_, computes_succ b⟩
  | get i => exact fun b => ⟨_, computes_get i b⟩
  | comp g _ _ ihf ihg =>
    intro b
    obtain ⟨P, hP⟩ := computes_comp (g := fun i v => Part.some (g i v)) ihf ihg b
    refine ⟨P, hP.congr fun v => ?_⟩
    rw [show (List.Vector.mOfFn fun i => Part.some (g i v)) =
      Part.some (List.Vector.ofFn fun i => g i v) from List.Vector.mOfFn_pure _]
    exact Part.bind_some _ _
  | prec _ _ ihf ihg => exact computes_prec ihf ihg

theorem computes_partrec' {n : ℕ} {f : List.Vector ℕ n →. ℕ} (hf : Nat.Partrec' f) :
    ∀ b, ∃ P, Computes P b n f := by
  induction hf with
  | prim hf => exact computes_primrec' hf
  | comp g _ _ ihf ihg => exact computes_comp ihf ihg
  | rfind _ ihf => exact computes_rfind ihf

/-- **`RegisterUniversal`.** -/
theorem registerUniversal_proof : RegisterUniversal := by
  intro n f hf
  obtain ⟨P, hP⟩ := computes_partrec' hf 0
  refine ⟨P, fun v => ?_⟩
  rw [regHalts_iff_sem, hP (vecRegs v) v (fun i => ?_) (fun j hj => ?_)]
  · rfl
  · simp [vecRegs]
  · simp [vecRegs, show ¬ j < n by omega]

end RobustGap
