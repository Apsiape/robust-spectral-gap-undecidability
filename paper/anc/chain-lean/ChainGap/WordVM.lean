import ChainGap.Finite
import ChainGap.ROM

/-! Indexed evaluation of the literal level-one program (§12.4.4). -/
namespace ChainGap.WordVM

@[irreducible] def words : Array ℕ := ROM.image.flatten.toArray

def rom (address : ℕ) : ℕ := words[address % 65536]?.getD 0

structure Instruction where
  opcode : ℕ
  dest : ℕ
  left : ℕ
  right : ℕ
  literal : ℕ
  deriving DecidableEq, BEq, ReflBEq, LawfulBEq

def decode (w : ℕ) : Instruction :=
  ⟨w % 16, (w >>> 4) % 65536, (w >>> 20) % 65536, (w >>> 36) % 65536, w >>> 52⟩

def wordResult (W a b : ℕ) (op : Instruction) : ℕ :=
  let N := 2 ^ W
  match op.opcode with
  | 1 => op.literal % N
  | 2 => a ^^^ b
  | 3 => a &&& b
  | 4 => (a + b) % N
  | 5 => (N + a - b) % N
  | 6 => (2 * a) % N
  | 7 => a / 2
  | 8 => a / (2 ^ (W - 1))
  | 9 => rom a
  | _ => 0

structure State where
  pc : ℕ
  reg : ℕ → ℕ

def initial (level name param label : ℕ) : State :=
  ⟨0, fun r => match r with
    | 3 => level | 4 => name | 5 => param | 6 => label | _ => 0⟩

def step (W : ℕ) (s : State) : Option State :=
  let op := decode (rom s.pc)
  let a := s.reg op.left
  let b := s.reg op.right
  let next := (s.pc + 1) % 65536
  if op.opcode = 0 then none
  else if op.opcode = 10 then some ⟨if a = 0 then op.literal % 65536 else next, s.reg⟩
  else if op.opcode = 11 then some ⟨a % 65536, s.reg⟩
  else some ⟨next, Function.update s.reg op.dest (wordResult W a b op)⟩

/-- Reaching the fuel bound also has a total value. Proving that the published
renderer always reaches its stop within this bound is a separate obligation. -/
def run (W : ℕ) : ℕ → State → State
  | 0, s => s
  | fuel + 1, s => match step W s with
    | none => s
    | some s' => run W fuel s'

def queryWith (execute : ℕ → ℕ → State → State) (level name param label : ℕ) : ℕ :=
  let s := execute (256 * fieldWidth level) ((level + 2 ^ 20) ^ 128)
    (initial level name param label)
  s.reg 2

def query : ℕ → ℕ → ℕ → ℕ → ℕ := queryWith run

/-- Shift lowering: one word shift for every unit of the count. -/
def leftLoop (N : ℕ) : ℕ → ℕ → ℕ
  | 0, a => a
  | k + 1, a => leftLoop N k (2 * a % N)

theorem leftLoop_correct (N k a : ℕ) (h : a < N) :
    leftLoop N k a = (a * 2 ^ k) % N := by
  induction k generalizing a with
  | zero => simp [leftLoop, Nat.mod_eq_of_lt h]
  | succ k ih =>
    rw [leftLoop, ih _ (Nat.mod_lt _ (by omega)), Nat.mod_mul_mod, pow_succ]
    congr 1
    ring

def rightLoop : ℕ → ℕ → ℕ
  | 0, a => a
  | k + 1, a => rightLoop k (a / 2)

theorem rightLoop_correct (k a : ℕ) : rightLoop k a = a / 2 ^ k := by
  induction k generalizing a with
  | zero => simp [rightLoop]
  | succ k ih => rw [rightLoop, ih, Nat.div_div_eq_div_mul, pow_succ, Nat.mul_comm 2]

/-- The multiplication loop preserves the accumulator plus remaining product
modulo the word base. -/
theorem multiplyStep (N a b acc : ℕ) :
    ((acc + a * (b % 2)) % N + (2 * a % N) * (b / 2)) % N =
      (acc + a * b) % N := by
  rw [Nat.mod_add_mod, ← Nat.add_mod_mod, Nat.mod_mul_mod, Nat.add_mod_mod]
  have hb := Nat.mod_add_div b 2
  congr 1
  calc
    acc + a * (b % 2) + 2 * a * (b / 2) = acc + a * (b % 2 + 2 * (b / 2)) := by ring
    _ = acc + a * b := by rw [hb]

/-- One descending trial preserves Euclidean division's invariant and halves
the remainder bound. -/
theorem divideStep (d x q bit r : ℕ) (hr : r < 2 * (bit * d)) (hx : x = r + q * d) :
    let take := bit * d ≤ r
    let r' := if take then r - bit * d else r
    let q' := if take then q + bit else q
    x = r' + q' * d ∧ r' < bit * d := by
  dsimp only
  by_cases h : bit * d ≤ r
  · rw [if_pos h, if_pos h, Nat.add_mul]
    omega
  · simpa [h] using And.intro hx (Nat.lt_of_not_ge h)

/-- Multiplication lowers to double, halve and conditional addition. -/
def multiplyLoop (N : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, acc => acc % N
  | k + 1, a, b, acc =>
    multiplyLoop N k (2 * a % N) (b / 2) ((acc + a * (b % 2)) % N)

theorem multiplyLoop_correct (N k a b acc : ℕ) (hb : b < 2 ^ k) :
    multiplyLoop N k a b acc = (acc + a * b) % N := by
  induction k generalizing a b acc with
  | zero =>
    have h : b = 0 := by simp at hb; omega
    simp [multiplyLoop, h]
  | succ k ih =>
    have h : b / 2 < 2 ^ k := (Nat.div_lt_iff_lt_mul (by decide)).mpr
      (by simpa only [pow_succ] using hb)
    rw [multiplyLoop, ih _ _ _ h, multiplyStep]

/-- Trial division after finding the upper trial buffer. -/
def quotientLoop (d : ℕ) : ℕ → ℕ → ℕ → ℕ × ℕ
  | 0, r, q => (r, q)
  | k + 1, r, q =>
    let bit := 2 ^ k
    if bit * d ≤ r then quotientLoop d k (r - bit * d) (q + bit)
    else quotientLoop d k r q

theorem quotientLoop_invariant (d k r q : ℕ) (hr : r < 2 ^ k * d) :
    (quotientLoop d k r q).1 < d ∧
      (quotientLoop d k r q).1 + (quotientLoop d k r q).2 * d = r + q * d := by
  induction k generalizing r q with
  | zero => simpa [quotientLoop] using hr
  | succ k ih =>
    rw [pow_succ] at hr
    have h : r < 2 * (2^k * d) := by
      simpa only [Nat.mul_comm 2 _, Nat.mul_assoc, Nat.mul_left_comm] using hr
    have step := divideStep d (r + q * d) q (2 ^ k) r h rfl
    unfold quotientLoop
    by_cases take : 2 ^ k * d ≤ r
    · simp only [ite_eq_left take] at step ⊢
      obtain ⟨h₁,h₂⟩ := ih _ _ step.2
      exact ⟨h₁, h₂.trans step.1.symm⟩
    · simp only [ite_eq_right take] at step ⊢
      exact ih _ _ step.2

/-- Top-bit comparison in an even word modulus. The source size
bounds restrict each input to the lower half of the word. -/
theorem comparisonBit (half a b : ℕ) (ha : a < half) (hb : b < half) :
    (2 * half + a - b) % (2 * half) / half = if a < b then 1 else 0 := by
  have hp : 0 < half := by omega
  by_cases h : a < b
  · rw [ite_eq_left h, Nat.mod_eq_of_lt (by omega)]
    apply (Nat.div_eq_iff (by omega)).mpr
    omega
  · rw [ite_eq_right h, show 2 * half + a - b = (a - b) + 2 * half by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt (by omega), Nat.div_eq_of_lt (by omega)]

/-- The parsed ROM contains the occupied words; addresses in its zero padding
read the stop instruction. -/
theorem literalROM_size : words.size = 12757 := by
  rw [words, List.size_toArray, ROM.image_size]

theorem rom_padding (address : ℕ) (h : 12757 ≤ address % 65536) :
    rom address = 0 := by
  rw [rom, Array.getElem?_eq_none (literalROM_size.symm ▸ h), Option.getD_none]

/-- Every word fetched by the VM, including zero padding, has valid operand
fields. A writing instruction cannot modify the PC or zero register, and
the operands that are actually read never address the PC register. -/
theorem literalROM_wellFormed (address : ℕ) :
    ROM.validWord (rom address) := by
  unfold rom
  cases h : words[address % 65536]? with
  | none => decide
  | some word =>
    change ROM.validWord word
    have hm : word ∈ words := Array.mem_of_getElem? h
    rw [words] at hm
    exact ROM.valid_of_mem word (List.mem_toArray.mp hm)

private theorem writingDest (s : State)
    (h₀ : (decode (rom s.pc)).opcode ≠ 0)
    (h₁₀ : (decode (rom s.pc)).opcode ≠ 10)
    (h₁₁ : (decode (rom s.pc)).opcode ≠ 11) :
    2 ≤ (decode (rom s.pc)).dest := by
  obtain ⟨_, hOpcode, _, _, _, hWrite, _, _, _⟩ := literalROM_wellFormed s.pc
  change (decode (rom s.pc)).opcode ≤ 11 at hOpcode
  apply hWrite
  change 1 ≤ (decode (rom s.pc)).opcode ∧ (decode (rom s.pc)).opcode ≤ 9
  omega

theorem step_preserves_reserved (W : ℕ) {s t : State} (h : step W s = some t) :
    t.pc < 65536 ∧ t.reg 0 = s.reg 0 ∧ t.reg 1 = s.reg 1 := by
  unfold step at h
  dsimp only at h
  split at h
  · contradiction
  · rename_i hn
    split at h
    · injection h with e
      subst t
      refine ⟨?_, rfl, rfl⟩
      split <;> apply Nat.mod_lt _ (by decide)
    · rename_i hn₁₀
      split at h
      · injection h with e
        subst t
        exact ⟨Nat.mod_lt _ (by decide), rfl, rfl⟩
      · rename_i hn₁₁
        have hd := writingDest s hn hn₁₀ hn₁₁
        injection h with e
        subst t
        refine ⟨Nat.mod_lt _ (by decide), ?_, ?_⟩ <;>
          exact Function.update_of_ne (by omega) _ _

/-- An execution that has already stopped cannot use the extra fuel. -/
theorem run_eq_of_stopped (W fuel : ℕ) (s : State) (stop : step W s = none) :
    run W fuel s = s := by
  cases fuel <;> simp [run, stop]

theorem run_add (W first rest : ℕ) (s : State) :
    run W (first + rest) s = run W rest (run W first s) := by
  induction first generalizing s with
  | zero => simp [run]
  | succ first ih =>
    rw [Nat.succ_add]
    cases h : step W s with
    | none => simp [run, h, run_eq_of_stopped W rest s h]
    | some t => simpa only [run, h] using ih t

end ChainGap.WordVM
