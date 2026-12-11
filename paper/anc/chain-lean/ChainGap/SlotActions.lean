import ChainGap.SourceMoves

/-! Head, tape and parking bit edits used by `act` and `sweep`.
An address of `none` denotes the departure site's tape bit. -/
namespace ChainGap.SourceMoves

abbrev SlotBits := Option ℕ → Bool

inductive SlotGate
  | identity
  | x
  | cnot
  | toffoli
  | swap (a b : Option ℕ)

private def flipPortZero (enabled : Bool) (bits : SlotBits) : SlotBits :=
  if enabled then Function.update bits (some 0) (!(bits (some 0))) else bits

def SlotGate.apply : SlotGate → SlotBits → SlotBits
  | .identity => id
  | .x => flipPortZero true
  | .cnot => fun bits => flipPortZero (bits (some 1)) bits
  | .toffoli => fun bits => flipPortZero (bits (some 1) && bits (some 2)) bits
  | .swap a b => fun bits => bits ∘ Equiv.swap a b

private theorem twice_flipPortZero (enable : Bool) (bits : SlotBits) :
    flipPortZero enable (flipPortZero enable bits) = bits := by
  cases enable <;> simp [flipPortZero, Function.update_idem, Function.update_eq_self]

private theorem flipPortZero_other (state : SlotBits) (enable : Bool) (i : Option ℕ)
    (h : i ≠ some 0) : flipPortZero enable state i = state i := by
  cases enable <;> simp [flipPortZero, Function.update_of_ne h]

theorem slotGate_involutive (gate : SlotGate) : Function.Involutive gate.apply := by
  intro bits
  cases gate with
  | identity => rfl
  | x => exact twice_flipPortZero _ _
  | cnot =>
    change flipPortZero (flipPortZero (bits (some 1)) bits (some 1))
      (flipPortZero (bits (some 1)) bits) = bits
    rw [flipPortZero_other _ _ _ (by decide), twice_flipPortZero]
  | toffoli =>
    change flipPortZero (flipPortZero (bits (some 1) && bits (some 2)) bits (some 1) &&
      flipPortZero (bits (some 1) && bits (some 2)) bits (some 2))
      (flipPortZero (bits (some 1) && bits (some 2)) bits) = bits
    rw [flipPortZero_other _ _ (some 1) (by decide),
      flipPortZero_other _ _ (some 2) (by decide), twice_flipPortZero]
  | swap a b =>
    funext i
    change bits (Equiv.swap a b (Equiv.swap a b i)) = bits i
    exact congrArg bits (Equiv.swap_apply_self _ _ _)

def SlotGate.preservesPass : SlotGate → Prop
  | .swap a b => a ≠ some 5 ∧ b ≠ some 5
  | _ => True

theorem slotGate_pass (gate : SlotGate) (safe : gate.preservesPass) (bits : SlotBits) :
    gate.apply bits (some 5) = bits (some 5) := by
  cases gate with
  | identity => rfl
  | x | cnot | toffoli =>
    exact flipPortZero_other _ _ _ (by decide)
  | swap a b =>
    obtain ⟨ha, hb⟩ := safe
    change bits (Equiv.swap a b (some 5)) = bits (some 5)
    rw [Equiv.swap_apply_of_ne_of_ne ha.symm hb.symm]

/-- At a departure or turn, one pass either exchanges a port with a head
or tape position or applies the middle classical gate. An H in the middle
has an identity stripped action and is recorded separately. -/
def gateAtSlot (m slot opcode position : ℕ) (turn : Bool) (wire : ℕ → ℕ) : SlotGate :=
  if opcode = 0 then .identity
  else if slot = 3 ∧ turn then
    match opcode with
    | 1 => .x
    | 2 => .cnot
    | 3 => .toffoli
    | _ => .identity
  else if slot < 3 ∨ 4 ≤ slot ∧ slot < 7 then
    let port := if 3 < slot then 6 - slot else slot
    if port = 0 ∨ port = 1 ∧ (opcode = 2 ∨ opcode = 3) ∨ port = 2 ∧ opcode = 3 then
      let w := wire port
      if w < 3*m ∧ turn then .swap (some port) (some w)
      else if w = 3*m + position then .swap (some port) none
      else .identity
    else .identity
  else .identity

theorem gateAtSlot_preservesPass (m slot opcode position : ℕ)
    (turn : Bool) (wire : ℕ → ℕ) (safe : ∀ port < 3, wire port ≠ 5) :
    (gateAtSlot m slot opcode position turn wire).preservesPass := by
  unfold gateAtSlot
  split
  · trivial
  split
  · split <;> trivial
  · split
    · rename_i hs
      let port := if 3 < slot then 6 - slot else slot
      have hport : port < 3 := by dsimp [port]; split <;> omega
      change (if port = 0 ∨ port = 1 ∧ (opcode = 2 ∨ opcode = 3) ∨ port = 2 ∧ opcode = 3
        then if wire port < 3*m ∧ turn then SlotGate.swap (some port) (some (wire port))
             else if wire port = 3*m + position then SlotGate.swap (some port) none
             else SlotGate.identity
        else SlotGate.identity).preservesPass
      split
      · split
        · exact ⟨by simpa using show port ≠ 5 by omega, by simpa using safe port hport⟩
        · split
          · exact ⟨by simpa using show port ≠ 5 by omega, by decide⟩
          · trivial
      · trivial
    · trivial

def enabled (processing : Bool) (bits : SlotBits) : Bool :=
  !processing || bits (some 5)

def actData (processing : Bool) (gate : SlotGate) (bits : SlotBits) : SlotBits :=
  if enabled processing bits then gate.apply bits else bits

theorem actData_involutive (processing : Bool) (gate : SlotGate)
    (safe : processing → gate.preservesPass) : Function.Involutive (actData processing gate) := by
  intro bits
  cases processing
  · simp [actData, enabled, slotGate_involutive gate bits]
  · have same := slotGate_pass gate (safe rfl) bits
    by_cases start : bits (some 5)
    · have start' : gate.apply bits (some 5) := same ▸ start
      simpa [actData, enabled, start, start'] using slotGate_involutive gate bits
    · simp [actData, enabled, start]

def actHadamard (slot opcode : ℕ) (turn processing : Bool) (bits : SlotBits) : Bool :=
  (decide (slot = 3 ∧ opcode = 4) && turn) && enabled processing bits

def replaceHead (bits : SlotBits) (a b : Bool) : SlotBits :=
  Function.update (Function.update bits (some 0) a) (some 3) b

/-- The two Hadamard bits are unchanged by the stripped move. Their
replacement cannot change the processing enable or Hadamard tag. -/
theorem actHadamard_fiber (m position : ℕ) (wire : ℕ → ℕ)
    (processing : Bool) (bits : SlotBits) (a b : Bool) :
    actData processing (gateAtSlot m 3 4 position true wire) bits = bits ∧
    actData processing (gateAtSlot m 3 4 position true wire) (replaceHead bits a b) =
      replaceHead bits a b ∧
    actHadamard 3 4 true processing (replaceHead bits a b) =
      actHadamard 3 4 true processing bits := by
  have bit5 : replaceHead bits a b (some 5) = bits (some 5) := by
    rw [replaceHead, Function.update_of_ne (by decide : some 5 ≠ some 3),
      Function.update_of_ne (by decide : some 5 ≠ some 0)]
  simp [actData, gateAtSlot, SlotGate.apply, actHadamard, enabled, bit5]

/-- At one of the two parking cuts the legal source has a zero park bit
and the legal destination has a zero head bit. The shift and restore
formulas are the two directions of this exchange. -/
def parkSwap (index : ℕ) (state : SlotBits × Bool) : SlotBits × Bool :=
  (Function.update state.1 (some index) state.2, state.1 (some index))

theorem parkSwap_involutive (index : ℕ) : Function.Involutive (parkSwap index) := by
  rintro ⟨bits, parked⟩
  simp [parkSwap, Function.update_idem, Function.update_eq_self]

end ChainGap.SourceMoves
