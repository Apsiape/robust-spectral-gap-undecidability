import Mathlib.Algebra.BigOperators.Associated
import RobustGap.RegMachine

/-!
# C3b: the two-counter simulation (`TwoCounterSimulates`)

The paper's Gödel compilation (`godelProg`, machine.tex, proof of Lemma 3.1, paragraphs 2 and 3)
simulates a register program `P` on two counters. The simulation relation `gRel` relates a register
configuration `(pc, s)` to the counter configuration `(gotoRole P pc, c^t · godel(s), 0)` for some
clock exponent `t`. Each register instruction is matched by its macro:
* `macro_inc`: an increment multiplies `a` by `cℓ` (multiplication loop, then the transfer back);
* `macro_dec_pos`: a successful decrement divides by `ℓ` and multiplies by `c` (divisibility test
  with remainder zero, then transfer in batches of `c`);
* `macro_dec_zero`: a zero branch multiplies by `c` (divisibility test with remainder `ρ ≠ 0`, then
  transfer in batches of `cℓ` and append `c·ρ`).
Each macro starts with the entry tests `a > 0` and `b = 0`. `gRel_respects` packages this as
Mathlib's `StateTransition.Respects`, which transfers halting in both directions.
-/

open StateTransition

namespace RobustGap

/-! ## Generic two-counter steps -/

section CM

variable {Q : Type} {M : Q → CMInstr Q}

theorem cm_incA {q q' : Q} (h : M q = .incA q') (a b : ℕ) :
    cmStep M (q, a, b) = some (q', a + 1, b) := by simp [cmStep, h]

theorem cm_incB {q q' : Q} (h : M q = .incB q') (a b : ℕ) :
    cmStep M (q, a, b) = some (q', a, b + 1) := by simp [cmStep, h]

theorem cm_decA_zero {q q' qz : Q} (h : M q = .decA q' qz) (b : ℕ) :
    cmStep M (q, 0, b) = some (qz, 0, b) := by simp [cmStep, h]

theorem cm_decA_succ {q q' qz : Q} (h : M q = .decA q' qz) (a b : ℕ) :
    cmStep M (q, a + 1, b) = some (q', a, b) := by simp [cmStep, h]

theorem cm_decB_zero {q q' qz : Q} (h : M q = .decB q' qz) (a : ℕ) :
    cmStep M (q, a, 0) = some (qz, a, 0) := by simp [cmStep, h]

theorem cm_decB_succ {q q' qz : Q} (h : M q = .decB q' qz) (a b : ℕ) :
    cmStep M (q, a, b + 1) = some (q', a, b) := by simp [cmStep, h]

theorem cm_head {x y z : Q × ℕ × ℕ} (h : cmStep M x = some y) (h' : Reaches (cmStep M) y z) :
    Reaches (cmStep M) x z :=
  Relation.ReflTransGen.head h h'

/-- A batch of `m` unit increments of `a` through the distinct states `f 0, …, f (m-1)`. -/
theorem batchA (f : ℕ → Q) (m : ℕ) (q : Q)
    (hM : ∀ j, j < m → M (f j) = .incA (if j + 1 < m then f (j + 1) else q)) :
    ∀ k j a b, j + k + 1 = m → Reaches (cmStep M) (f j, a, b) (q, a + (k + 1), b) := by
  intro k
  induction k with
  | zero =>
    intro j a b hj
    have h := cm_incA (hM j (by omega)) a b
    rw [ite_eq_right (by omega)] at h
    exact Relation.ReflTransGen.single h
  | succ k ih =>
    intro j a b hj
    have h := cm_incA (hM j (by omega)) a b
    rw [ite_eq_left (by omega)] at h
    refine cm_head h ?_
    have := ih (j + 1) (a + 1) b (by omega)
    rwa [show a + 1 + (k + 1) = a + (k + 1 + 1) by omega] at this

/-- A batch of `m` unit increments of `b` through the distinct states `f 0, …, f (m-1)`. -/
theorem batchB (f : ℕ → Q) (m : ℕ) (q : Q)
    (hM : ∀ j, j < m → M (f j) = .incB (if j + 1 < m then f (j + 1) else q)) :
    ∀ k j a b, j + k + 1 = m → Reaches (cmStep M) (f j, a, b) (q, a, b + (k + 1)) := by
  intro k
  induction k with
  | zero =>
    intro j a b hj
    have h := cm_incB (hM j (by omega)) a b
    rw [ite_eq_right (by omega)] at h
    exact Relation.ReflTransGen.single h
  | succ k ih =>
    intro j a b hj
    have h := cm_incB (hM j (by omega)) a b
    rw [ite_eq_left (by omega)] at h
    refine cm_head h ?_
    have := ih (j + 1) a (b + 1) (by omega)
    rwa [show b + 1 + (k + 1) = b + (k + 1 + 1) by omega] at this

/-- A whole batch of `m ≥ 1` increments of `a`, from its first state. -/
theorem batchA_full (f : ℕ → Q) (m : ℕ) (q : Q) (hm : 0 < m)
    (hM : ∀ j, j < m → M (f j) = .incA (if j + 1 < m then f (j + 1) else q)) (a b : ℕ) :
    Reaches (cmStep M) (f 0, a, b) (q, a + m, b) := by
  have := batchA f m q hM (m - 1) 0 a b (by omega)
  rwa [show m - 1 + 1 = m by omega] at this

/-- A whole batch of `m ≥ 1` increments of `b`, from its first state. -/
theorem batchB_full (f : ℕ → Q) (m : ℕ) (q : Q) (hm : 0 < m)
    (hM : ∀ j, j < m → M (f j) = .incB (if j + 1 < m then f (j + 1) else q)) (a b : ℕ) :
    Reaches (cmStep M) (f 0, a, b) (q, a, b + m) := by
  have := batchB f m q hM (m - 1) 0 a b (by omega)
  rwa [show m - 1 + 1 = m by omega] at this

end CM

/-! ## The macros of the compiled machine -/

section Macros

variable {P : RegProg} {ℓ : ℕ → ℕ} {c : ℕ}

/-- Macro entry: with `a > 0` and `b = 0`, the tests pass and the macro body starts. -/
theorem entry_reaches {pc : ℕ} {q : GRole} (hq : godelProg P ℓ c (.chkB pc) = .decB .reject q)
    (a : ℕ) (ha : 0 < a) :
    Reaches₁ (cmStep (godelProg P ℓ c)) (.entry pc, a, 0) (q, a, 0) := by
  obtain ⟨a', rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
  refine Relation.TransGen.head' (cm_decA_succ (M := godelProg P ℓ c) (q := .entry pc) rfl a' 0) ?_
  refine cm_head (cm_incA (M := godelProg P ℓ c) (q := .restore pc) rfl a' 0) ?_
  exact Relation.ReflTransGen.single (cm_decB_zero hq _)

/-- Transfer `b` back into `a`. -/
theorem back_loop {pc r l : ℕ} (hpc : P[pc]? = some (.inc r l)) :
    ∀ b a, Reaches (cmStep (godelProg P ℓ c)) (.backDec pc, a, b) (gotoRole P l, a + b, 0) := by
  have hD : godelProg P ℓ c (.backDec pc) = .decB (.backInc pc) (gotoRole P l) := by
    simp [godelProg, hpc]
  intro b
  induction b with
  | zero => intro a; exact Relation.ReflTransGen.single (cm_decB_zero hD a)
  | succ b ih =>
    intro a
    refine cm_head (cm_decB_succ hD a b)
      (cm_head (cm_incA (M := godelProg P ℓ c) (q := GRole.backInc pc) rfl a b) ?_)
    have := ih (a + 1)
    rwa [show a + 1 + b = a + (b + 1) by omega] at this

/-- The multiplication loop: "repeatedly decrement `a` once and increment `b` `m` times until
`a=0`", here with `m = cℓ`. -/
theorem mul_loop {pc r l : ℕ} (hpc : P[pc]? = some (.inc r l)) (hm : 0 < c * ℓ r) :
    ∀ a b, Reaches (cmStep (godelProg P ℓ c)) (.mulDec pc, a, b)
      (.backDec pc, 0, b + c * ℓ r * a) := by
  intro a
  induction a with
  | zero =>
    intro b
    rw [Nat.mul_zero, Nat.add_zero]
    exact Relation.ReflTransGen.single
      (cm_decA_zero (M := godelProg P ℓ c) (q := GRole.mulDec pc) rfl b)
  | succ a ih =>
    intro b
    refine cm_head (cm_decA_succ (M := godelProg P ℓ c) (q := GRole.mulDec pc) rfl a b) ?_
    refine (batchB_full (M := godelProg P ℓ c) (GRole.mulInc pc) (c * ℓ r) (.mulDec pc) hm
      (fun j _ => by simp [godelProg, hpc]) a b).trans ?_
    have := ih (b + c * ℓ r)
    rwa [show b + c * ℓ r + c * ℓ r * a = b + c * ℓ r * (a + 1) by ring] at this

/-- **Increment macro**: "A register increment multiplies `a` by `cℓ`". -/
theorem macro_inc {pc r l : ℕ} (hpc : P[pc]? = some (.inc r l)) (hm : 0 < c * ℓ r) (a : ℕ)
    (ha : 0 < a) :
    Reaches₁ (cmStep (godelProg P ℓ c)) (.entry pc, a, 0) (gotoRole P l, c * ℓ r * a, 0) := by
  refine (entry_reaches (q := .mulDec pc) (by simp [godelProg, hpc]) a ha).trans_left ?_
  refine (mul_loop hpc hm a 0).trans ?_
  have := back_loop (ℓ := ℓ) (c := c) hpc (0 + c * ℓ r * a) 0
  rwa [show 0 + (0 + c * ℓ r * a) = c * ℓ r * a by omega] at this

/-- The divisibility test: "empty `a`, count the remainder modulo `ℓ` in the finite state, and
accumulate the quotient in `b`". -/
theorem div_loop {pc r l lz : ℕ} (hpc : P[pc]? = some (.decjz r l lz)) (hL : 0 < ℓ r) :
    ∀ a ρ b, ρ < ℓ r → Reaches (cmStep (godelProg P ℓ c)) (.divDec pc ρ, a, b)
      (if (ρ + a) % ℓ r = 0 then .okDec pc else .zDec pc ((ρ + a) % ℓ r), 0,
        b + (ρ + a) / ℓ r) := by
  have hD : ∀ ρ, godelProg P ℓ c (.divDec pc ρ) =
      .decA (if ρ + 1 < ℓ r then .divDec pc (ρ + 1) else .divInc pc)
        (if ρ = 0 then .okDec pc else .zDec pc ρ) := fun ρ => by simp [godelProg, hpc]
  intro a
  induction a with
  | zero =>
    intro ρ b hρ
    rw [Nat.add_zero, Nat.mod_eq_of_lt hρ, Nat.div_eq_of_lt hρ, Nat.add_zero]
    exact Relation.ReflTransGen.single (cm_decA_zero (hD ρ) b)
  | succ a ih =>
    intro ρ b hρ
    refine cm_head (cm_decA_succ (hD ρ) a b) ?_
    by_cases h1 : ρ + 1 < ℓ r
    · rw [ite_eq_left h1]
      have := ih (ρ + 1) b h1
      rwa [show ρ + 1 + a = ρ + (a + 1) by omega] at this
    · rw [ite_eq_right h1]
      have hρ1 : ρ + 1 = ℓ r := by omega
      refine cm_head (cm_incB (M := godelProg P ℓ c) (q := GRole.divInc pc) rfl a b) ?_
      have := ih 0 (b + 1) hL
      have e1 : (ρ + (a + 1)) % ℓ r = (0 + a) % ℓ r := by
        rw [show ρ + (a + 1) = a + ℓ r by omega, Nat.add_mod_right, Nat.zero_add]
      have e2 : b + (ρ + (a + 1)) / ℓ r = b + 1 + (0 + a) / ℓ r := by
        rw [show ρ + (a + 1) = a + ℓ r * 1 by omega, Nat.add_mul_div_left _ _ hL, Nat.zero_add]
        omega
      rwa [e1, e2]

/-- "If the remainder is zero, transfer `b` to `a` in batches of `c`." -/
theorem ok_loop {pc r l lz : ℕ} (hpc : P[pc]? = some (.decjz r l lz)) (hc : 0 < c) :
    ∀ b a, Reaches (cmStep (godelProg P ℓ c)) (.okDec pc, a, b) (gotoRole P l, a + c * b, 0) := by
  have hD : godelProg P ℓ c (.okDec pc) = .decB (.okInc pc 0) (gotoRole P l) := by
    simp [godelProg, hpc]
  intro b
  induction b with
  | zero => intro a; exact Relation.ReflTransGen.single (cm_decB_zero hD a)
  | succ b ih =>
    intro a
    refine cm_head (cm_decB_succ hD a b) ?_
    refine (batchA_full (M := godelProg P ℓ c) (GRole.okInc pc) c (.okDec pc) hc
      (fun j _ => rfl) a b).trans ?_
    have := ih (a + c)
    rwa [show a + c + c * b = a + c * (b + 1) by ring] at this

/-- "Otherwise transfer in batches of `cℓ`" ... -/
theorem z_loop {pc r l lz ρ : ℕ} (hpc : P[pc]? = some (.decjz r l lz)) (hm : 0 < c * ℓ r) :
    ∀ b a, Reaches (cmStep (godelProg P ℓ c)) (.zDec pc ρ, a, b)
      (.zApp pc ρ 0, a + c * ℓ r * b, 0) := by
  intro b
  induction b with
  | zero =>
    intro a
    rw [Nat.mul_zero, Nat.add_zero]
    exact Relation.ReflTransGen.single
      (cm_decB_zero (M := godelProg P ℓ c) (q := GRole.zDec pc ρ) rfl a)
  | succ b ih =>
    intro a
    refine cm_head (cm_decB_succ (M := godelProg P ℓ c) (q := GRole.zDec pc ρ) rfl a b) ?_
    refine (batchA_full (M := godelProg P ℓ c) (GRole.zInc pc ρ) (c * ℓ r) (.zDec pc ρ) hm
      (fun j _ => by simp [godelProg, hpc]) a b).trans ?_
    have := ih (a + c * ℓ r)
    rwa [show a + c * ℓ r + c * ℓ r * b = a + c * ℓ r * (b + 1) by ring] at this

/-- "... and append `c` times the recorded remainder." -/
theorem z_app {pc r l lz ρ : ℕ} (hpc : P[pc]? = some (.decjz r l lz)) (hm : 0 < c * ρ) (a : ℕ) :
    Reaches (cmStep (godelProg P ℓ c)) (.zApp pc ρ 0, a, 0) (gotoRole P lz, a + c * ρ, 0) :=
  batchA_full (M := godelProg P ℓ c) (GRole.zApp pc ρ) (c * ρ) (gotoRole P lz) hm
    (fun j _ => by simp [godelProg, hpc]) a 0

/-- **Successful decrement macro**: "divides by `ℓ` and multiplies by `c`". -/
theorem macro_dec_pos {pc r l lz : ℕ} (hpc : P[pc]? = some (.decjz r l lz)) (hL : 0 < ℓ r)
    (hc : 0 < c) (q : ℕ) (ha : 0 < ℓ r * q) :
    Reaches₁ (cmStep (godelProg P ℓ c)) (.entry pc, ℓ r * q, 0) (gotoRole P l, c * q, 0) := by
  refine (entry_reaches (q := .divDec pc 0) (by simp [godelProg, hpc]) _ ha).trans_left ?_
  have hd := div_loop (c := c) hpc hL (ℓ r * q) 0 0 hL
  rw [Nat.zero_add, Nat.mul_mod_right, ite_eq_left rfl, Nat.mul_div_cancel_left _ hL,
    Nat.zero_add] at hd
  refine hd.trans ?_
  have := ok_loop (ℓ := ℓ) (c := c) hpc hc q 0
  rwa [Nat.zero_add] at this

/-- **Zero-branch macro**: "a zero branch multiplies by `c`". -/
theorem macro_dec_zero {pc r l lz : ℕ} (hpc : P[pc]? = some (.decjz r l lz)) (hL : 0 < ℓ r)
    (hc : 0 < c) (a : ℕ) (ha : 0 < a) (hnd : a % ℓ r ≠ 0) :
    Reaches₁ (cmStep (godelProg P ℓ c)) (.entry pc, a, 0) (gotoRole P lz, c * a, 0) := by
  refine (entry_reaches (q := .divDec pc 0) (by simp [godelProg, hpc]) _ ha).trans_left ?_
  have hd := div_loop (c := c) hpc hL a 0 0 hL
  rw [Nat.zero_add, ite_eq_right hnd, Nat.zero_add] at hd
  refine hd.trans ((z_loop (c := c) hpc (Nat.mul_pos hc hL) _ 0).trans ?_)
  have := z_app (ℓ := ℓ) (c := c) hpc (Nat.mul_pos hc (Nat.pos_of_ne_zero hnd)) (0 + c * ℓ r * (a / ℓ r))
  rwa [show 0 + c * ℓ r * (a / ℓ r) + c * (a % ℓ r) = c * a by
    rw [Nat.zero_add, Nat.mul_assoc, ← Nat.mul_add, Nat.div_add_mod]] at this

end Macros

/-! ## Gödel codes -/

section Godel

variable {ℓ : ℕ → ℕ}

theorem godelCode_update {K r : ℕ} (hr : r < K) (s : ℕ → ℕ) (v : ℕ) :
    godelCode ℓ K (Function.update s r v) =
      ℓ r ^ v * ∏ i ∈ (Finset.range K).erase r, ℓ i ^ s i := by
  unfold godelCode
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_range.2 hr), Function.update_self]
  congr 1
  apply Finset.prod_congr rfl
  intro i hi
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]

theorem godelCode_eq {K r : ℕ} (hr : r < K) (s : ℕ → ℕ) :
    godelCode ℓ K s = ℓ r ^ s r * ∏ i ∈ (Finset.range K).erase r, ℓ i ^ s i := by
  conv_lhs => rw [← Function.update_eq_self r s]
  exact godelCode_update hr s (s r)

theorem godelCode_succ {K r : ℕ} (hr : r < K) (s : ℕ → ℕ) :
    godelCode ℓ K (Function.update s r (s r + 1)) = godelCode ℓ K s * ℓ r := by
  rw [godelCode_update hr, godelCode_eq hr s, pow_succ]
  ring

theorem godelCode_pos {K : ℕ} (hℓ : ∀ i < K, (ℓ i).Prime) (s : ℕ → ℕ) : 0 < godelCode ℓ K s :=
  Finset.prod_pos fun i hi => pow_pos (hℓ i (Finset.mem_range.1 hi)).pos _

/-- The register prime `ℓ_r` divides `c^t · godel(s)` only when register `r` is positive. -/
theorem not_dvd_of_zero {K r c t : ℕ} (hr : r < K) (hℓ : ∀ i < K, (ℓ i).Prime)
    (hinj : ∀ i < K, ∀ j < K, ℓ i = ℓ j → i = j) (hc : c.Prime) (hlt : ∀ i < K, ℓ i < c)
    (s : ℕ → ℕ) (h0 : s r = 0) : ¬ ℓ r ∣ c ^ t * godelCode ℓ K s := by
  have hp := hℓ r hr
  rw [godelCode_eq hr, h0, pow_zero, one_mul]
  intro hd
  rcases (Nat.Prime.dvd_mul hp).1 hd with h | h
  · have := (Nat.prime_dvd_prime_iff_eq hp hc).1 (hp.dvd_of_dvd_pow h)
    exact absurd this (ne_of_lt (hlt r hr))
  · obtain ⟨i, hi, hdi⟩ := (Prime.dvd_finsetProd_iff hp.prime _).1 h
    have hiK : i < K := Finset.mem_range.1 (Finset.mem_of_mem_erase hi)
    have := (Nat.prime_dvd_prime_iff_eq hp (hℓ i hiK)).1 (hp.dvd_of_dvd_pow hdi)
    exact Finset.ne_of_mem_erase hi (hinj r hr i hiK this).symm

end Godel

/-! ## The simulation -/

theorem reg_lt_regBound {P : RegProg} {ins : RegInstr} (h : ins ∈ P) : ins.reg < regBound P := by
  induction P with
  | nil => simp at h
  | cons a P ih =>
    simp only [regBound, List.foldr_cons] at ih ⊢
    rcases List.mem_cons.1 h with rfl | h
    · omega
    · have := ih h
      omega

/-- The simulation relation: label `pc` and registers `s` correspond to the role `gotoRole P pc`
with `a = c^t · godel(s)` for some clock exponent `t`, and `b = 0`. -/
def gRel (P : RegProg) (ℓ : ℕ → ℕ) (c K : ℕ) (x : ℕ × (ℕ → ℕ)) (y : GRole × ℕ × ℕ) : Prop :=
  y.1 = gotoRole P x.1 ∧ y.2.2 = 0 ∧ ∃ t, y.2.1 = c ^ t * godelCode ℓ K x.2

theorem gotoRole_accept {P : RegProg} {pc : ℕ} (h : P.length ≤ pc) : gotoRole P pc = .accept := by
  simp [gotoRole, not_lt.2 h]

theorem gotoRole_entry {P : RegProg} {pc : ℕ} (h : pc < P.length) : gotoRole P pc = .entry pc := by
  simp [gotoRole, h]

theorem gRel_respects {P : RegProg} {ℓ : ℕ → ℕ} {c : ℕ}
    (hℓ : ∀ i < regBound P, (ℓ i).Prime)
    (hinj : ∀ i < regBound P, ∀ j < regBound P, ℓ i = ℓ j → i = j) (hc : c.Prime)
    (hlt : ∀ i < regBound P, ℓ i < c) :
    Respects (regStep P) (cmStep (godelProg P ℓ c)) (gRel P ℓ c (regBound P)) := by
  rintro ⟨pc, s⟩ ⟨q, a, b⟩ ⟨hq, hb, t, ha⟩
  simp only at hq hb ha
  subst hq hb ha
  have hcpos : 0 < c := hc.pos
  have hgpos := godelCode_pos hℓ s
  have hapos : 0 < c ^ t * godelCode ℓ (regBound P) s := Nat.mul_pos (pow_pos hcpos t) hgpos
  cases hpc : P[pc]? with
  | none =>
    have hge : P.length ≤ pc := List.getElem?_eq_none_iff.1 hpc
    have hstep : regStep P (pc, s) = none := regStep_none_iff.2 hge
    rw [hstep]
    show cmStep (godelProg P ℓ c) (gotoRole P pc, c ^ t * godelCode ℓ (regBound P) s, 0) = none
    rw [gotoRole_accept hge]
    rfl
  | some ins =>
    have hpcl : pc < P.length := by
      by_contra h
      rw [List.getElem?_eq_none_iff.2 (not_lt.1 h)] at hpc
      simp at hpc
    have hr := reg_lt_regBound (List.mem_of_getElem? hpc)
    have hstep : regStep P (pc, s) = some (instrStep ins s) := by
      rw [regStep_eq, hpc]
      rfl
    rw [hstep]
    dsimp only
    rw [gotoRole_entry hpcl]
    cases ins with
    | inc r l =>
      simp only [RegInstr.reg] at hr
      have hm : 0 < c * ℓ r := Nat.mul_pos hcpos (hℓ r hr).pos
      refine ⟨_, ⟨rfl, rfl, t + 1, ?_⟩, macro_inc hpc hm _ hapos⟩
      simp only [instrStep]
      rw [godelCode_succ hr, pow_succ]
      ring
    | decjz r l lz =>
      simp only [RegInstr.reg] at hr
      have hL : 0 < ℓ r := (hℓ r hr).pos
      by_cases h0 : s r = 0
      · have hnd : (c ^ t * godelCode ℓ (regBound P) s) % ℓ r ≠ 0 := by
          intro hmod
          exact not_dvd_of_zero hr hℓ hinj hc hlt s h0 (Nat.dvd_of_mod_eq_zero hmod)
        refine ⟨_, ⟨?_, rfl, t + 1, ?_⟩, macro_dec_zero hpc hL hcpos _ hapos hnd⟩
        · simp [instrStep, h0]
        · simp only [instrStep, h0, ↓reduceIte]
          rw [pow_succ]
          ring
      · have hss : Function.update (Function.update s r (s r - 1)) r
            (Function.update s r (s r - 1) r + 1) = s := by
          rw [Function.update_idem, Function.update_self,
            Nat.sub_add_cancel (Nat.pos_of_ne_zero h0), Function.update_eq_self]
        have hga : c ^ t * godelCode ℓ (regBound P) s =
            ℓ r * (c ^ t * godelCode ℓ (regBound P) (Function.update s r (s r - 1))) := by
          conv_lhs => rw [← hss, godelCode_succ hr]
          ring
        have hgoal := macro_dec_pos (c := c) hpc hL hcpos
          (c ^ t * godelCode ℓ (regBound P) (Function.update s r (s r - 1)))
          (by rw [← hga]; exact hapos)
        rw [← hga] at hgoal
        refine ⟨_, ⟨?_, rfl, t + 1, ?_⟩, hgoal⟩
        · simp [instrStep, h0]
        · simp only [instrStep, h0, ↓reduceIte]
          rw [pow_succ]
          ring

/-- **`TwoCounterSimulates`** (proof of Lemma 3.1, paragraphs 2 and 3, unbounded machine). -/
theorem twoCounterSimulates_proof : TwoCounterSimulates := by
  intro P ℓ c hℓ hinj hc hlt s
  have H := gRel_respects hℓ hinj hc hlt
  have h0 : gRel P ℓ c (regBound P) (0, s) (gotoRole P 0, godelCode ℓ (regBound P) s, 0) :=
    ⟨rfl, rfl, 0, by rw [pow_zero, one_mul]⟩
  constructor
  · rintro ⟨x, hr, hx⟩
    obtain ⟨y, hy, hym⟩ := tr_eval H h0 (mem_eval.2 ⟨hr, hx⟩)
    obtain ⟨pc, s'⟩ := x
    have hge : P.length ≤ pc := regStep_none_iff.1 hx
    obtain ⟨q, a', b'⟩ := y
    refine ⟨q, a', b', (mem_eval.1 hym).1, ?_⟩
    have hq : q = gotoRole P pc := hy.1
    rw [hq, gotoRole_accept hge]
    rfl
  · rintro ⟨q, a', b', hr, hq⟩
    have hterm : cmStep (godelProg P ℓ c) (q, a', b') = none := by simp [cmStep, hq]
    have hdom := (tr_eval_dom H h0).1 (Part.dom_iff_mem.2 ⟨_, mem_eval.2 ⟨hr, hterm⟩⟩)
    obtain ⟨x, hx⟩ := Part.dom_iff_mem.1 hdom
    exact ⟨x, (mem_eval.1 hx).1, (mem_eval.1 hx).2⟩

end RobustGap
