import ChainGap.SeedBounds

/-! Isolate all input-dependent weights from the finite table renderer.
A coefficient is indexed by the corresponding scalar in §14. -/
namespace ChainGap

abbrev Coeff := Fin 6 → ℚ

def atom (i : Fin 6) (a : ℚ) : Coeff := fun j => if j = i then a else 0

def evalCoeff (w : Coeff) : Coeff →ₗ[ℚ] ℚ where
  toFun c := ∑ i, c i * w i
  map_add' c d := by
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
  map_smul' a c := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum, mul_assoc]

@[simp] theorem evalAtom (w : Coeff) (i : Fin 6) (a : ℚ) :
    evalCoeff w (atom i a) = a * w i := by
  simp [evalCoeff, atom, ite_mul]

def reading (row target : Word) (coeff : Coeff) : Coeff :=
  if row = target then coeff else 0

@[simp] theorem evalReading (w : Coeff) (row target : Word) (c : Coeff) :
    evalCoeff w (reading row target c) = deltaEntry row target (evalCoeff w c) := by
  by_cases h : row = target <;> simp [reading, deltaEntry, h]

def zAtom (n : ℕ) : Fin 6 := ⟨3 + min n 2, by omega⟩

def weights (k : ℕ) : Coeff :=
  ![1, tPrice k / period k, tPrice k,
    1 / (1 + zPrice k ^ 2), zPrice k / (1 + zPrice k ^ 2),
    zPrice k ^ 2 / (1 + zPrice k ^ 2)]

@[simp] theorem weight_zero (k : ℕ) : weights k 0 = 1 := rfl
@[simp] theorem weight_one (k : ℕ) : weights k 1 = tPrice k / period k := rfl
@[simp] theorem weight_two (k : ℕ) : weights k 2 = tPrice k := rfl

private theorem deltaZero (r c : Word) : deltaEntry r c 0 = 0 := by
  simp [deltaEntry]

private theorem deltaAdd (r c : Word) (x y : ℚ) :
    deltaEntry r c (x + y) = deltaEntry r c x + deltaEntry r c y := by
  by_cases h : r = c <;> simp [deltaEntry, h]

private theorem deltaSub (r c : Word) (x y : ℚ) :
    deltaEntry r c (x - y) = deltaEntry r c x - deltaEntry r c y := by
  by_cases h : r = c <;> simp [deltaEntry, h]

theorem weightZ (k n : ℕ) (hn : n ≤ 2) :
    weights k (zAtom n) = zPrice k ^ n / (1 + zPrice k ^ 2) := by
  interval_cases n <;> simp [weights, zAtom]

def lineCoeff (closed : Bool) (row col : Word) (i : Fin 4) : Coeff :=
  let a := letter (col i)
  if a < 2 then 0 else
    ∑ b : Fin 2, reading row (changedLetter col i (b + 2)) (if closed then
      atom (zAtom (4 - (b.val + 2) - (a - 2))) (sign (b.val + 2 ≠ a))
    else atom 0 (sign (b.val + 2 ≠ a) / 2))

theorem lineCoeff_reads (k : ℕ) (closed : Bool) (row col : Word) (i : Fin 4) :
    evalCoeff (weights k) (lineCoeff closed row col i) = lineEntry k closed row col i := by
  dsimp only [lineCoeff, lineEntry]
  by_cases h : letter (col i) < 2
  · simp [h]
  · simp only [ite_eq_right h, map_sum, evalReading]
    apply Finset.sum_congr rfl
    intro b hb
    have hn : 4 - (b.val + 2) - (letter (col i) - 2) ≤ 2 := by omega
    cases closed
    · simp [weights, div_eq_mul_inv]
    · simp only [ite_true, evalAtom, weightZ _ _ hn]

def unitCoeff (row col : Word) (i : Fin 4) : Coeff :=
  let a := col i
  if a < 2 then 0 else
    let m := marking a
    (1/4 : ℚ) • (reading row col
      (atom 0 (flag (simulator a % 2 ^ 43024 / 4 ≠ m) +
        if m = 0 then 0 else flag (letter a = 1)) + atom 1 1) +
      if m = 0 then 0 else lineCoeff false row col i)

theorem unitCoeff_reads (k : ℕ) (row col : Word) (i : Fin 4) :
    evalCoeff (weights k) (unitCoeff row col i) = unitEntry k row col i := by
  dsimp only [unitEntry, unitCoeff]
  by_cases h : col i < 2
  · simp [h]
  · by_cases hm : marking (col i) = 0 <;>
      simp only [ite_eq_right h, map_smul, map_add, evalReading, evalAtom, smul_eq_mul,
        weight_zero, weight_one, one_mul, mul_one, hm, ite_true, ite_false, map_zero,
        lineCoeff_reads, deltaAdd, deltaZero] <;> ring

def edgeTests (a b : ℕ) : ℚ :=
    (if b < 2 then 0 else
      flag ((simulator b % 2 = 1) ≠ (a = 0)) +
        if a = 0 then (2 : ℚ) ^ 20 * (1 - (marking b : ℚ)) else 0) +
    (if a < 2 then 0 else
      flag ((simulator a / 2 % 2 = 1) ≠ (b = 1)) + flag (b = 1 ∧ letter a = 0))

def pairCoeff (row col : Word) (i : Fin 3) : Coeff :=
  let l : Fin 4 := i.castSucc
  let r : Fin 4 := i.succ
  let a := col l
  let b := col r
  let x := letter a
  let y := letter b
  let selector := if a < 2 ∨ b < 2 then 0 else
    if marking b ≠ 0 then
      reading row col (atom 0 (flag (x = 0)) - atom 2 1) + lineCoeff true row col l
    else atom 0 (deltaEntry row col (flag (¬((x = 0 ∧ y ≠ 1) ∨ (x ≠ 0 ∧ y = 1)))) +
      ∑ bit : Fin 2, moveEntry row col l r bit)
  (1/3 : ℚ) • (atom 0 (deltaEntry row col (edgeTests a b)) + selector)

theorem pairCoeff_reads (k : ℕ) (row col : Word) (i : Fin 3) :
    evalCoeff (weights k) (pairCoeff row col i) = pairEntry k row col i := by
  dsimp only [pairEntry, pairCoeff, edgeTests]
  by_cases h : col i.castSucc < 2 ∨ col i.succ < 2
  · simp only [h, ite_true, map_smul, map_add, evalAtom, weight_zero,
      mul_one, add_zero, smul_eq_mul]
    ring
  · rw [ite_eq_right h, ite_eq_right h]
    by_cases hm : marking (col i.succ) ≠ 0
    · simp only [ite_eq_left hm, map_smul, map_add, map_sub,
        evalAtom, evalReading, lineCoeff_reads, weight_zero, weight_two,
        deltaSub, mul_one, one_mul, smul_eq_mul]
      ring
    · simp only [ite_eq_right hm, map_smul, map_add, evalAtom, weight_zero, mul_one, smul_eq_mul]
      ring

def coefficient (row col : Word) : Coeff :=
  atom 0 (padEntry row col + ∑ u : Fin 4, ∑ i : Fin 4, ∑ c : Fin 7,
    queryEntry row col i (u.val + 1) c) +
  (∑ i : Fin 4, unitCoeff row col i) +
  (∑ i : Fin 3, pairCoeff row col i)

theorem coefficients_realize (k : ℕ) (row col : Word) :
    evalCoeff (weights k) (coefficient row col) = rawEntry k row col := by
  simp only [rawEntry, coefficient, map_add, map_sum, evalAtom, weight_zero, mul_one, unitCoeff_reads, pairCoeff_reads]

end ChainGap
