import ChainGap.WordVM

/-! Expression fragment of the word compiler. Source values are word
residues; comparisons have the lower-half precondition from §12.4.5.
The lowering here models the arithmetic loops, independently of register
allocation and the serialized statement compiler. -/
namespace ChainGap.WordVM

inductive BinOp
  | add | sub | mul | div | rem | shiftLeft | shiftRight | xor | and | equal | less

inductive Expr
  | literal (n : ℕ)
  | register (address : ℕ)
  | lookup (address : Expr)
  | binary (op : BinOp) (left right : Expr)

def sourceOp (N : ℕ) (op : BinOp) (a b : ℕ) : ℕ :=
  match op with
  | .add => a + b
  | .sub => N + a - b
  | .mul => a * b
  | .div => a / b
  | .rem => a % b
  | .shiftLeft => a * 2 ^ b
  | .shiftRight => a / 2 ^ b
  | .xor => a ^^^ b
  | .and => a &&& b
  | .equal => if a = b then 1 else 0
  | .less => if a < b then 1 else 0

def sourceEval (N : ℕ) (regs : ℕ → ℕ) : Expr → ℕ
  | .literal n => n % N
  | .register r => regs r % N
  | .lookup addr => rom (sourceEval N regs addr) % N
  | .binary op x y => sourceOp N op (sourceEval N regs x) (sourceEval N regs y) % N

def compiledOp (W : ℕ) (op : BinOp) (a b : ℕ) : ℕ :=
  let N := 2 ^ (W+1)
  match op with
  | .mul => multiplyLoop N (W+1) a b 0
  | .div => if b = 0 then 0 else (quotientLoop b (W+1) a 0).2
  | .rem => if b = 0 then a else (quotientLoop b (W+1) a 0).1
  | .shiftLeft => leftLoop N b a
  | .shiftRight => rightLoop b a
  | .less => (N + a - b) % N / 2 ^ W
  | _ => sourceOp N op a b

def compiledEval (W : ℕ) (regs : ℕ → ℕ) : Expr → ℕ
  | .literal n => n % 2 ^ (W+1)
  | .register r => regs r % 2 ^ (W+1)
  | .lookup addr => rom (compiledEval W regs addr) % 2 ^ (W+1)
  | .binary op x y => compiledOp W op (compiledEval W regs x) (compiledEval W regs y) % 2 ^ (W+1)

def comparisonRange (W : ℕ) (regs : ℕ → ℕ) : Expr → Prop
  | .literal _ | .register _ => True
  | .lookup addr => comparisonRange W regs addr
  | .binary op x y => comparisonRange W regs x ∧ comparisonRange W regs y ∧
    match op with
    | .less => sourceEval (2 ^ (W+1)) regs x < 2 ^ W ∧
        sourceEval (2 ^ (W+1)) regs y < 2 ^ W
    | _ => True

private theorem sourceEval_lt (N : ℕ) (regs : ℕ → ℕ) (expr : Expr) (hN : 0 < N) :
    sourceEval N regs expr < N := by
  cases expr <;> exact Nat.mod_lt _ hN

theorem divRemLoop_correct (a b W : ℕ) (ha : a < 2 ^ W) (hb : 0 < b) :
    quotientLoop b W a 0 = (a % b, a / b) := by
  have h : a < 2 ^ W * b := ha.trans_le
    (Nat.le_mul_of_pos_right _ hb)
  obtain ⟨lt, recombine⟩ := quotientLoop_invariant b W a 0 h
  generalize hq : quotientLoop b W a 0 = s at lt recombine ⊢
  obtain ⟨r,q⟩ := s
  simp only [zero_mul, add_zero] at lt recombine
  have hr : (r + q * b) % b = r := by
    rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt lt]
  have hq' : (r + q * b) / b = q := by
    rw [Nat.mul_comm q b, Nat.add_mul_div_left _ _ hb, Nat.div_eq_of_lt lt, zero_add]
  rw [← recombine, hr, hq']

theorem expressionLowering (W : ℕ) (regs : ℕ → ℕ) (expr : Expr)
    (range : comparisonRange W regs expr) :
    compiledEval W regs expr = sourceEval (2 ^ (W+1)) regs expr := by
  induction expr with
  | literal => rfl
  | register => rfl
  | lookup addr ih =>
    simp only [compiledEval, sourceEval, ih range]
  | binary op x y ix iy =>
    obtain ⟨rx,ry,range⟩ := range
    simp only [compiledEval, sourceEval, ix rx, iy ry]
    let N := 2 ^ (W+1)
    let a := sourceEval N regs x
    let b := sourceEval N regs y
    have hN : 0 < N := by dsimp [N]; positivity
    have ha := sourceEval_lt N regs x hN
    have hb := sourceEval_lt N regs y hN
    change compiledOp W op a b % N = sourceOp N op a b % N
    cases op
    case mul =>
      change multiplyLoop N (W+1) a b 0 % N = a*b % N
      rw [multiplyLoop_correct _ _ _ _ _ hb, zero_add, Nat.mod_mod]
    case div =>
      by_cases h : b = 0
      · simp [compiledOp, sourceOp, h]
      · rw [compiledOp, ite_eq_right h, divRemLoop_correct _ _ _ ha (Nat.pos_of_ne_zero h)]
        rfl
    case rem =>
      by_cases h : b = 0
      · simp [compiledOp, sourceOp, h]
      · rw [compiledOp, ite_eq_right h, divRemLoop_correct _ _ _ ha (Nat.pos_of_ne_zero h)]
        rfl
    case shiftLeft =>
      change leftLoop N b a % N = a * 2^b % N
      rw [leftLoop_correct _ _ _ ha, Nat.mod_mod]
    case shiftRight =>
      simp only [compiledOp, sourceOp, rightLoop_correct]
    case less =>
      obtain ⟨ra,rb⟩ := range
      have hx : N = 2 * 2 ^ W := by dsimp [N]; rw [pow_succ, Nat.mul_comm]
      change (N + a - b) % N / 2 ^ W % N = (if a < b then 1 else 0) % N
      rw [hx, comparisonBit _ _ _ ra rb]
    all_goals rfl

end ChainGap.WordVM
