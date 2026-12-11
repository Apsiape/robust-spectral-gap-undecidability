import LocalField.StationROM

namespace LocalField

/-- The interpreter prefix uses only these three emitted macro forms. A blocked multiplication
takes the N edge. Inexact division restores the counter before it takes its other edge. -/
inductive JobMacro where
  | mul (factor next : ℕ)
  | div (factor positive inexact : ℕ)
  | id (next : ℕ)
  | down (next : ℕ)
  deriving DecidableEq, Repr

def romWidth : RomOp → ℕ
  | .inc .. => 2
  | .dec .. => 3
  | .jump .. | .halt => 1

def jobAddress (rom : List RomOp) (pc : ℕ) : ℕ :=
  ((rom.take pc).map romWidth).sum

def jobBlock (address : ℕ → ℕ) (cleanup here : ℕ) : RomOp → List JobMacro
  | .inc p next => [.mul (primeOperand p) (here + 1), .mul 251 (address next)]
  | .dec p positive onZero =>
    [.div (primeOperand p) (here + 1) (here + 2), .mul 251 (address positive),
      .mul 251 (address onZero)]
  | .jump next => [.mul 251 (address next)]
  | .halt => [.id cleanup]

theorem jobBlock_length (address : ℕ → ℕ) (cleanup here : ℕ) (op : RomOp) :
    (jobBlock address cleanup here op).length = romWidth op := by cases op <;> rfl

private def jobBlocks (address : ℕ → ℕ) (cleanup : ℕ) :
    ℕ → List RomOp → List JobMacro
  | _, [] => []
  | here, op :: ops => jobBlock address cleanup here op ++
      jobBlocks address cleanup (here + romWidth op) ops

/-- The lowerer assigns consecutive addresses to the emitted instruction blocks. -/
def jobPrefix (rom : List RomOp) : List JobMacro :=
  jobBlocks (jobAddress rom) (jobAddress rom rom.length) 0 rom

private theorem jobBlocks_length (address : ℕ → ℕ) (cleanup here : ℕ) (rom : List RomOp) :
    (jobBlocks address cleanup here rom).length = (rom.map romWidth).sum := by
  induction rom generalizing here with
  | nil => rfl
  | cons op ops ih =>
    simp [jobBlocks, jobBlock_length, ih]

theorem jobPrefix_length (rom : List RomOp) :
    (jobPrefix rom).length = jobAddress rom rom.length := by
  simp [jobPrefix, jobBlocks_length, jobAddress]

private theorem jobBlocks_get (address : ℕ → ℕ) (cleanup here : ℕ) {rom : List RomOp}
    {pc j : ℕ} {op : RomOp} (hop : rom[pc]? = some op) (hj : j < romWidth op) :
    (jobBlocks address cleanup here rom)[jobAddress rom pc + j]? =
      (jobBlock address cleanup (here + jobAddress rom pc) op)[j]? := by
  induction rom generalizing pc here with
  | nil => simp at hop
  | cons row tail ih =>
    cases pc with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hop
      subst row
      simp [jobAddress, jobBlocks, List.getElem?_append_left, jobBlock_length, hj]
    | succ pc =>
      simp only [List.getElem?_cons_succ] at hop
      have haddr : jobAddress (row :: tail) (pc + 1) = romWidth row + jobAddress tail pc := rfl
      rw [haddr, jobBlocks, List.getElem?_append_right]
      · rw [jobBlock_length]
        rw [show romWidth row + jobAddress tail pc + j - romWidth row =
          jobAddress tail pc + j by omega, ← Nat.add_assoc]
        exact ih (here := here + romWidth row) hop
      · rw [jobBlock_length]
        omega

/-- At all instruction boundaries, the corresponding emitted rows are the exact lowering block. -/
theorem jobPrefix_get {rom : List RomOp} {pc j : ℕ} {op : RomOp} {suffix : List JobMacro}
    (hop : rom[pc]? = some op) (hj : j < romWidth op) :
    (jobPrefix rom ++ suffix)[jobAddress rom pc + j]? =
      (jobBlock (jobAddress rom) (jobAddress rom rom.length) (jobAddress rom pc) op)[j]? := by
  have h := jobBlocks_get (jobAddress rom) (jobAddress rom rom.length) 0 hop hj
  rw [Nat.zero_add] at h
  have hlt : jobAddress rom pc + j < (jobPrefix rom).length := by
    rw [List.getElem?_eq_getElem (l := jobBlock _ _ _ _) (by
      simpa only [jobBlock_length] using hj)] at h
    exact (List.getElem?_eq_some_iff.mp h).1
  rw [List.getElem?_append_left hlt]
  exact h


/-- Every address in the prefix belongs to one emitted ROM block. -/
theorem jobAddress_cover (rom : List RomOp) (address : ℕ)
    (inside : address < jobAddress rom rom.length) :
    ∃ pc j op, rom[pc]? = some op ∧ j < romWidth op ∧ address = jobAddress rom pc + j := by
  induction rom generalizing address with
  | nil => simp [jobAddress] at inside
  | cons op tail ih =>
    by_cases first : address < romWidth op
    · exact ⟨0, address, op, rfl, first, by simp [jobAddress]⟩
    · have bound : address - romWidth op < jobAddress tail tail.length := by
        change address < romWidth op + jobAddress tail tail.length at inside
        omega
      obtain ⟨pc, j, row, hrow, hj, addr⟩ := ih (address - romWidth op) bound
      refine ⟨pc + 1, j, row, hrow, hj, ?_⟩
      change address = romWidth op + jobAddress tail pc + j
      omega


def jobMacroNext (program : List JobMacro) (M : ℕ) (s : RomState) : Option RomState :=
  match program[s.pc]? with
  | some (.mul factor next) =>
    if s.counter * factor ≤ M then some ⟨next, s.counter * factor⟩ else none
  | some (.div factor yes no) =>
    if factor ∣ s.counter then some ⟨yes, s.counter / factor⟩ else some ⟨no, s.counter⟩
  | some (.id next) => some ⟨next, s.counter⟩
  | some (.down next) => if s.counter = 0 then none else some ⟨next, s.counter - 1⟩
  | none => none

/-- Dispatch for the I, D and J paths. Each instruction uses at most one arithmetic macro
before the clock multiplication. A halt instead enters the cleanup suffix. -/
def jobDispatch (rom : List RomOp) (suffix : List JobMacro) (M : ℕ) (s : RomState) :
    Option RomState :=
  let f := jobMacroNext (jobPrefix rom ++ suffix) M
  let input := ⟨jobAddress rom s.pc, s.counter⟩
  match rom[s.pc]? with
  | some (.inc ..) | some (.dec ..) => (f input).bind f
  | some (.jump ..) | some .halt => f input
  | none => none

/-- Exact capacity behaviour through the complete instruction, including overflow in the clock
row. This theorem is at macro boundaries, with the arithmetic macros interpreted by their
multiply/divide/restore specifications. -/
theorem jobDispatch_exact (rom : Array RomOp) (suffix : List JobMacro) (M : ℕ) (s : RomState) :
    jobDispatch rom.toList suffix M s =
      if rom[s.pc]? = some .halt then some ⟨jobAddress rom.toList rom.size, s.counter⟩
      else (boundedNext rom M s).map
        (fun t => ⟨jobAddress rom.toList t.pc, t.counter⟩) := by
  have hr : rom.toList[s.pc]? = rom[s.pc]? := Array.getElem?_toList
  have getBlock {op : RomOp} (hop : rom[s.pc]? = some op) {j : ℕ} (hj : j < romWidth op) :=
    jobPrefix_get (suffix := suffix) (hr.trans hop) hj
  cases h : rom[s.pc]? with
  | none => simp [jobDispatch, hr, h, boundedNext, romNext]
  | some op =>
    cases op with
    | halt =>
      have h0 := getBlock h (j := 0) (by simp [romWidth])
      simp [jobBlock] at h0
      simp [jobDispatch, hr, h, jobMacroNext, h0]
    | jump next =>
      have h0 := getBlock h (j := 0) (by simp [romWidth])
      simp [jobBlock] at h0
      by_cases hc : s.counter * 251 ≤ M
      · simp [jobDispatch, hr, h, jobMacroNext, h0, boundedNext, romNext, hc]
      · simp [jobDispatch, hr, h, jobMacroNext, h0, boundedNext, romNext, hc, Nat.lt_of_not_ge hc]
    | inc p next =>
      have h0 := getBlock h (j := 0) (by simp [romWidth])
      have h1 := getBlock h (j := 1) (by simp [romWidth])
      simp [jobBlock] at h0 h1
      have hle : s.counter * primeOperand p ≤ s.counter * primeOperand p * 251 :=
        Nat.le_mul_of_pos_right _ (by decide)
      by_cases hc : s.counter * primeOperand p * 251 ≤ M
      · simp [jobDispatch, hr, h, jobMacroNext, h0, h1, boundedNext, romNext, hc, hle.trans hc]
      · by_cases hm : s.counter * primeOperand p ≤ M <;>
          simp [jobDispatch, hr, h, jobMacroNext, h0, h1, boundedNext, romNext, hc, hm] <;> omega
    | dec p yes no =>
      have h0 := getBlock h (j := 0) (by simp [romWidth])
      have h1 := getBlock h (j := 1) (by simp [romWidth])
      have h2 := getBlock h (j := 2) (by simp [romWidth])
      simp [jobBlock] at h0 h1 h2
      by_cases hd : primeOperand p ∣ s.counter
      · by_cases hc : s.counter / primeOperand p * 251 ≤ M <;>
          simp [jobDispatch, hr, h, jobMacroNext, h0, h1, boundedNext, romNext, hd, hc, Nat.lt_of_not_ge]
      · by_cases hc : s.counter * 251 ≤ M <;>
          simp [jobDispatch, hr, h, jobMacroNext, h0, h2, boundedNext, romNext, hd, hc, Nat.lt_of_not_ge]

end LocalField
