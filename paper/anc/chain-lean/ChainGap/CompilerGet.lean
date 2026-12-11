import ChainGap.CompilerShift
import ChainGap.PackedLayout

/-! Symbolic execution of the emitted `get(x, i, h)` definition. Its two
shift loops consume fuel linear in their counts, even for symbolic fields. -/
namespace ChainGap.WordVM

attribute [local irreducible] rom run

def getRightShift : ShiftSite := ⟨123, 503, 504, 505, 24, 25, false⟩
def getMaskShift : ShiftSite := ⟨131, 507, 508, 509, 506, 26, true⟩

structure GetFragment : Prop where
  rightShift : ShiftFragment getRightShift
  oneForShift : decode (rom 130) = ⟨1, 506, 0, 0, 1⟩
  maskShift : ShiftFragment getMaskShift
  oneForSub : decode (rom 138) = ⟨1, 510, 0, 0, 1⟩
  subtract : decode (rom 139) = ⟨5, 511, 509, 510, 0⟩
  mask : decode (rom 140) = ⟨3, 512, 505, 511, 0⟩
  result : decode (rom 141) = ⟨2, 23, 512, 1, 0⟩
  ret : decode (rom 142) = ⟨11, 0, 27, 0, 0⟩

def getFuel (offset width : ℕ) : ℕ := (3 + (4 * offset + 1)) + 1 + (3 + (4 * width + 1)) + 5

/-- Including the return instruction, the compiled getter has the stated
value and does not alter registers outside its result and temporaries. -/
theorem getFragment_executes (W : ℕ) (fragment : GetFragment) (r : ℕ → ℕ)
    (hzero : r 1 = 0) (input : r 24 < 2 ^ W) (offset : r 25 < 2 ^ W)
    (width : r 26 < W) :
    let s := run W (getFuel (r 25) (r 26)) ⟨123, r⟩
    s.pc = r 27 % 65536 ∧ s.reg 23 = fieldGet (r 24) (r 25) (r 26) ∧
      ∀ i, i ≠ 23 → (i < 503 ∨ 512 < i) → s.reg i = r i := by
  let x := r 24 / 2 ^ r 25
  let p := (2 : ℕ) ^ r 26
  have pos : 0 < W := by omega
  have one : 1 < (2 : ℕ) ^ W := one_lt_pow₀ (by decide) (by omega)
  have hpow : p < (2 : ℕ) ^ W := Nat.pow_lt_pow_right (by decide) width
  have hcount : r 26 < (2 : ℕ) ^ W := width.trans (Nat.lt_two_pow_self (n := W))
  have ppos : 0 < p := by dsimp [p]; positivity
  have sub : ((2 : ℕ) ^ W + p - 1) % 2 ^ W = p - 1 := by
    rw [show 2 ^ W + p - 1 = (p - 1) + 2 ^ W by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  let r1 := Function.update (Function.update (Function.update r 503 1) 505 x) 504 0
  let r2 := Function.update r1 506 1
  let r3 := Function.update (Function.update (Function.update r2 507 1) 509 p) 508 0
  let r4 := Function.update r3 510 1
  let r5 := Function.update r4 511 (p - 1)
  let r6 := Function.update r5 512 (x % p)
  let r7 := Function.update r6 23 (x % p)
  have A : run W (3 + (4 * r 25 + 1)) ⟨123, r⟩ = ⟨130, r1⟩ := by
    simpa [getRightShift, r1, x] using
      shiftFragment_state W getRightShift fragment.rightShift r pos hzero offset input
  have B : step W ⟨130, r1⟩ = some ⟨131, r2⟩ := by
    rw [step, fragment.oneForShift]
    change some (State.mk 131 (Function.update r1 506 (1 % 2 ^ W))) = some ⟨131, r2⟩
    rw [Nat.mod_eq_of_lt one]
  have inZero : r2 1 = 0 := by simp [r2, r1, hzero]
  have inCount : r2 26 = r 26 := by simp [r2, r1]
  have inValue : r2 506 = 1 := by simp [r2]
  have C : run W (3 + (4 * r 26 + 1)) ⟨131, r2⟩ = ⟨138, r3⟩ := by
    have trace := shiftFragment_state W getMaskShift fragment.maskShift r2 pos inZero
      (by change r2 26 < 2 ^ W; rwa [inCount])
      (by change r2 506 < 2 ^ W; rwa [inValue])
    change run W (3 + (4 * r2 26 + 1)) ⟨131, r2⟩ =
      ⟨138, Function.update
        (Function.update (Function.update r2 507 1) 509 (r2 506 * 2 ^ r2 26 % 2 ^ W))
        508 0⟩ at trace
    rw [inCount, inValue, one_mul, Nat.mod_eq_of_lt hpow] at trace
    exact trace
  have D : step W ⟨138, r3⟩ = some ⟨139, r4⟩ := by
    rw [step, fragment.oneForSub]
    change some (State.mk 139 (Function.update r3 510 (1 % 2 ^ W))) = some ⟨139, r4⟩
    rw [Nat.mod_eq_of_lt one]
  have E : step W ⟨139, r4⟩ = some ⟨140, r5⟩ := by
    rw [step, fragment.subtract]
    change some (State.mk 140 (Function.update r4 511 ((2 ^ W + r4 509 - r4 510) % 2 ^ W))) =
      some ⟨140, r5⟩
    have ha : r4 509 = p := by simp [r4, r3]
    have hb : r4 510 = 1 := by simp [r4]
    rw [ha, hb, sub]
  have F : step W ⟨140, r5⟩ = some ⟨141, r6⟩ := by
    rw [step, fragment.mask]
    change some (State.mk 141 (Function.update r5 512 (r5 505 &&& r5 511))) = some ⟨141, r6⟩
    have ha : r5 505 = x := by simp [r5, r4, r3, r2, r1]
    have hb : r5 511 = p - 1 := by simp [r5]
    rw [ha, hb, show p = 2 ^ r 26 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  have G : step W ⟨141, r6⟩ = some ⟨142, r7⟩ := by
    rw [step, fragment.result]
    change some (State.mk 142 (Function.update r6 23 (r6 512 ^^^ r6 1))) = some ⟨142, r7⟩
    have ha : r6 512 = x % p := by simp [r6]
    have hb : r6 1 = 0 := by simp [r6, r5, r4, r3, r2, r1, hzero]
    rw [ha, hb, Nat.xor_zero]
  have H : step W ⟨142, r7⟩ = some ⟨r 27 % 65536, r7⟩ := by
    rw [step, fragment.ret]
    change some (State.mk (r7 27 % 65536) r7) = some ⟨r 27 % 65536, r7⟩
    have ha : r7 27 = r 27 := by simp [r7, r6, r5, r4, r3, r2, r1]
    rw [ha]
  have after : run W (getFuel (r 25) (r 26)) ⟨123, r⟩ = ⟨r 27 % 65536, r7⟩ := by
    rw [getFuel, run_add W ((3 + (4 * r 25 + 1)) + 1 + (3 + (4 * r 26 + 1))) 5,
      run_add W ((3 + (4 * r 25 + 1)) + 1) (3 + (4 * r 26 + 1)), run_add W (3 + (4 * r 25 + 1)) 1, A]
    have oneStep : run W 1 ⟨130, r1⟩ = ⟨131, r2⟩ := by simp only [run, B]
    rw [oneStep, C]
    simp only [run, D, E, F, G, H]
  dsimp only
  rw [after]
  refine ⟨rfl, by simp [r7, x, p, fieldGet], ?_⟩
  intro i output scratch
  have different (j : ℕ) (hj : 503 ≤ j ∧ j ≤ 512) : i ≠ j := by omega
  simp [r7, r6, r5, r4, r3, r2, r1, output, different 503 (by decide),
    different 504 (by decide), different 505 (by decide), different 506 (by decide),
    different 507 (by decide), different 508 (by decide), different 509 (by decide),
    different 510 (by decide), different 511 (by decide), different 512 (by decide)]

end ChainGap.WordVM
