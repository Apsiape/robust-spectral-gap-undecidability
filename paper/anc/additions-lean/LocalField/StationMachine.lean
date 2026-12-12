import LocalField.Material
import RobustGap.DefsC3b
import Mathlib.Data.Nat.Factorization.Basic

namespace LocalField

/-- The tape cell and decoding of FINAL.md §2.5. -/
def tapeCons (head tail : ℕ) : ℕ := 2 ^ head * (2*tail+1)

def tapeHead (t : ℕ) : ℕ := t.factorization 2

def tapeTail (t : ℕ) : ℕ := ((t / 2 ^ tapeHead t) - 1) / 2

theorem tapeHead_cons (head tail : ℕ) : tapeHead (tapeCons head tail) = head := by
  have hp : Nat.Prime 2 := Nat.prime_two
  have ho : ¬ 2 ∣ 2*tail+1 := by omega
  rw [tapeHead, tapeCons, Nat.factorization_mul (by positivity) (by positivity), Finsupp.add_apply,
    Nat.factorization_pow, Finsupp.smul_apply, hp.factorization_self,
    Nat.factorization_eq_zero_of_not_dvd ho, smul_eq_mul, Nat.mul_one, Nat.add_zero]

theorem tapeTail_cons (head tail : ℕ) : tapeTail (tapeCons head tail) = tail := by
  rw [tapeTail, tapeHead_cons, tapeCons, Nat.mul_comm, Nat.mul_div_cancel _ (by positivity)]
  omega

/-- Fall through a positive tape and return zero on exhaustion. Zero is the halt instruction. -/
def instructionAt : ℕ → ℕ → ℕ
  | t, 0 => tapeHead t
  | t, pc+1 => instructionAt (tapeTail t) pc

theorem instructionAt_cons_succ (head tail pc : ℕ) :
    instructionAt (tapeCons head tail) (pc+1) = instructionAt tail pc := by
  rw [instructionAt, tapeTail_cons]

def twoCounterInstruction (t pc : ℕ) : RobustGap.CMInstr ℕ :=
  match instructionAt t pc with
  | 0 => .accept
  | i+1 =>
    let j := i/4
    match i%4 with
    | 0 => .incA j
    | 1 => .incB j
    | 2 => .decA (tapeTail (j+1)) (tapeHead (j+1))
    | _ => .decB (tapeTail (j+1)) (tapeHead (j+1))

def physicalBlankHalts (t : ℕ) : Prop :=
  RobustGap.CMAccepts (twoCounterInstruction t) 0 0 0

/-- A clocked ROM step. Operand p denotes the factor p+2, strictly below the clock 251. -/
inductive RomOp where
  | inc (p : Fin 249) (next : ℕ)
  | dec (p : Fin 249) (positive onZero : ℕ)
  | jump (next : ℕ)
  | halt
  deriving DecidableEq

structure RomState where
  pc : ℕ
  counter : ℕ
  deriving DecidableEq

def primeOperand (p : Fin 249) : ℕ := p.val+2

def romNext (code : Array RomOp) (s : RomState) : Option RomState :=
  match code[s.pc]? with
  | some (.inc p next) => some ⟨next, s.counter * primeOperand p * 251⟩
  | some (.dec p positive onZero) =>
    if primeOperand p ∣ s.counter then some ⟨positive, (s.counter / primeOperand p) * 251⟩
    else some ⟨onZero, s.counter * 251⟩
  | some (.jump next) => some ⟨next, s.counter * 251⟩
  | _ => none

def boundedNext (code : Array RomOp) (M : ℕ) (s : RomState) : Option RomState :=
  (romNext code s).filter (fun next => decide (next.counter ≤ M))

def romAccepts (code : Array RomOp) (M : Option ℕ) (s : RomState) : Prop :=
  ∃ t, Relation.ReflTransGen (fun a b =>
    (match M with | none => romNext code a | some m => boundedNext code m a) = some b) s t ∧
    code[t.pc]? = some .halt

theorem boundedNext_exact {code : Array RomOp} {M : ℕ} {s t : RomState} :
    boundedNext code M s = some t ↔ romNext code s = some t ∧ t.counter ≤ M := by
  unfold boundedNext
  cases romNext code s with
  | none => simp [Option.filter]
  | some v =>
    by_cases he : v = t
    · subst t
      by_cases h : v.counter ≤ M <;> simp [Option.filter, h]
    · by_cases h : v.counter ≤ M <;> simp [Option.filter, h, he]

theorem romStep_grows {code : Array RomOp} {s t : RomState} (hs : 0 < s.counter)
    (hstep : romNext code s = some t) : s.counter < t.counter := by
  have hmul : s.counter < s.counter * 251 := by omega
  unfold romNext at hstep
  split at hstep
  · rename_i p next _
    cases hstep
    exact hmul.trans_le (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (by
      unfold primeOperand
      positivity)))
  · rename_i p ppos pzero _
    split at hstep
    · rename_i hd
      cases hstep
      have he := Nat.div_mul_cancel hd
      have hp : primeOperand p < 251 := by
        unfold primeOperand
        have := p.isLt
        omega
      have hq : 0 < s.counter / primeOperand p := by
        by_contra! hq
        rw [Nat.eq_zero_of_le_zero hq, Nat.zero_mul] at he
        omega
      calc
        s.counter = (s.counter / primeOperand p) * primeOperand p := he.symm
        _ < _ := Nat.mul_lt_mul_of_pos_left hp hq
    · cases hstep
      exact hmul
  · cases hstep
    exact hmul
  · contradiction

theorem boundedRom_sound {code : Array RomOp} {M : ℕ} {s : RomState}
    (h : romAccepts code (some M) s) : romAccepts code none s := by
  obtain ⟨t, hrun, ht⟩ := h
  refine ⟨t, ?_, ht⟩
  clear ht
  induction hrun with
  | refl => exact .refl
  | tail _ he ih => exact .tail ih (boundedNext_exact.mp he).1

theorem boundedRom_eventually {code : Array RomOp} {s : RomState}
    (h : romAccepts code none s) : ∃ M₀, ∀ M ≥ M₀, romAccepts code (some M) s := by
  obtain ⟨t, hrun, ht⟩ := h
  have he : ∃ M₀, ∀ M ≥ M₀, Relation.ReflTransGen
      (fun a b => boundedNext code M a = some b) s t := by
    clear ht
    induction hrun with
    | refl => exact ⟨s.counter, fun _ _ => .refl⟩
    | @tail a b _ hstep ih =>
      obtain ⟨M₀, hM₀⟩ := ih
      refine ⟨max M₀ b.counter, fun M hM => .tail (hM₀ M ((le_max_left _ _).trans hM)) ?_⟩
      exact boundedNext_exact.mpr ⟨hstep, (le_max_right _ _).trans hM⟩
  obtain ⟨M₀, hM⟩ := he
  exact ⟨M₀, fun M hm => ⟨t, hM M hm, ht⟩⟩

/-- The input valuation is stored at prime seven. -/
def stationSeed (l : ℕ) : RomState := ⟨0, 7 ^ l⟩

def stationLength (n : ℕ) : ℕ := 2 ^ (32+n)
def ordinaryCount (n : ℕ) : ℕ := 2 ^ (3 * largeExponent * stationLength n / 4)

/-- The shared triple forwarded to the three projection jobs. -/
def stationTriple (T n : ℕ) : ℕ × ℕ × ℕ :=
  (2^T * stationLength n, (2^T-1) * stationLength n, (2^T-2) * stationLength n)

theorem stationTriple_progression (T n : ℕ) (hT : 1 ≤ T) :
    (stationTriple T n).1 = (stationTriple T n).2.1 + stationLength n ∧
      (stationTriple T n).2.1 = (stationTriple T n).2.2 + stationLength n := by
  have h2 : 2 ≤ (2 : ℕ)^T := by simpa using Nat.pow_le_pow_right (by decide : 0 < 2) hT
  let k := stationLength n
  have h₁ : 2^T = 2^T-1+1 := by omega
  have h₂ : 2^T-1 = 2^T-2+1 := by omega
  refine ⟨?_, ?_⟩
  · change 2^T*k = (2^T-1)*k+k
    calc 2^T*k = (2^T-1+1)*k := congrArg (· * k) h₁
      _ = _ := by simp [add_mul]
  · change (2^T-1)*k = (2^T-2)*k+k
    calc (2^T-1)*k = (2^T-2+1)*k := congrArg (· * k) h₂
      _ = _ := by simp [add_mul]

end LocalField

