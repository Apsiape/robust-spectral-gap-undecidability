import ChainGap.Finite

/-! Reversal of the clock edits in `level_rule.py` on decoded labels.
This file treats the canonical forms and pair-guard facts used by the edits
explicitly, before packing or evaluating the word program. -/
namespace ChainGap.SourceMoves

/-- The fields cleared by a clock edit are represented by the constructor.
The static fields and tape are unchanged by the first five one-site edits. -/
inductive Clock
  | idle
  | chooser (owner : ℕ)
  | acquiring (owner group param : ℕ)
  | trail (owner group param pass : ℕ) (park : Bool)
  | head (owner group param pass data : ℕ) (park : Bool)
  deriving DecidableEq

/-- A partial edit with its final-side bit. -/
def Reverses {α : Type} (edit : α → Option (α × Bool)) : Prop :=
  ∀ ⦃x y side⦄, edit x = some (y, side) → edit y = some (x, !side)

/-- A failed legality check disables both ends of a reversed edit. -/
def withGuard {α : Type} (legal : α → Bool)
    (edit : α → Option (α × Bool)) (x : α) : Option (α × Bool) :=
  if legal x then
    match edit x with
    | none => none
    | some (y, side) => if legal y then some (y, side) else none
  else none

theorem withGuard_reverses {α : Type} (legal : α → Bool)
    (edit : α → Option (α × Bool)) (reverses : Reverses edit) :
    Reverses (withGuard legal edit) := by
  intro x y side move
  cases hx : legal x
  · simp [withGuard, hx] at move
  cases candidate : edit x with
  | none => simp [withGuard, hx, candidate] at move
  | some desc =>
    obtain ⟨mate, s⟩ := desc
    cases hy : legal mate
    · simp [withGuard, hx, candidate, hy] at move
    · have hm : mate = y ∧ s = side := by simpa [withGuard, hx, candidate, hy] using move
      obtain ⟨rfl, rfl⟩ := hm
      simp [withGuard, hy, reverses candidate, hx]

def relative (b address group : ℕ) : ℕ := b * group + address - 2

def arity (owner : ℕ) : ℕ := 1 + (owner - 3) / 100

def lastPosition (b name : ℕ) : ℕ := arity name * b - 3

/-- Request 203, colour 0. In either direction the site is at address 2
because the chooser form requires that address. -/
def enter (address : ℕ) : Clock → Option (Clock × Bool)
  | .idle => if address = 2 then some (.chooser 1, false) else none
  | .chooser 1 => if address = 2 then some (.idle, true) else none
  | _ => none

theorem enter_reverses (address : ℕ) : Reverses (enter address) := by
  intro x y side move
  cases x with
  | idle =>
    by_cases h : address = 2
    · simp only [enter, h, ite_true, Option.some.injEq, Prod.mk.injEq] at move
      obtain ⟨rfl, rfl⟩ := move
      simp [enter, h]
    · simp [enter, h] at move
  | chooser owner =>
    cases owner with
    | zero => simp [enter] at move
    | succ owner =>
      cases owner with
      | zero =>
        by_cases h : address = 2
        · simp only [enter, h, ite_true, Option.some.injEq, Prod.mk.injEq] at move
          obtain ⟨rfl, rfl⟩ := move
          simp [enter, h]
        · simp [enter, h] at move
      | succ owner => simp [enter] at move
  | acquiring | trail | head => simp [enter] at move

/-- Requests 204 and 205 use opposite parities of the chooser edge. -/
def changeChooser (parity : Fin 2) : Clock → Option (Clock × Bool)
  | .chooser name =>
    if 1 ≤ name ∧ name ≤ 402 then
      if name % 2 = parity.val then
        if name < 402 then some (.chooser (name + 1), false) else none
      else if name > 1 then some (.chooser (name - 1), true) else none
    else none
  | _ => none

theorem changeChooser_reverses (parity : Fin 2) : Reverses (changeChooser parity) := by
  intro x y side move
  cases x with
  | chooser name =>
    have hp := parity.isLt
    by_cases valid : 1 ≤ name ∧ name ≤ 402
    · by_cases same : name % 2 = parity.val
      · by_cases step : name < 402
        · simp only [changeChooser, valid, same, step, ite_true] at move
          obtain ⟨rfl, rfl⟩ := move
          have nextValid : 1 ≤ name + 1 ∧ name + 1 ≤ 402 := by omega
          have nextParity : (name + 1) % 2 ≠ parity.val := by omega
          simp [changeChooser, nextValid, nextParity, show 1 < name + 1 by omega]
        · simp [changeChooser, valid, same, step] at move
      · by_cases step : name > 1
        · simp only [changeChooser, valid, same, step, ite_true, ite_false] at move
          obtain ⟨rfl, rfl⟩ := move
          have prevValid : 1 ≤ name - 1 ∧ name - 1 ≤ 402 := by omega
          have prevParity : (name - 1) % 2 = parity.val := by omega
          simp [changeChooser, prevValid, prevParity, show name - 1 < 402 by omega,
            show name - 1 + 1 = name by omega]
        · simp [changeChooser, valid, same, step] at move
    · simp [changeChooser, valid] at move
  | idle | acquiring | trail | head => simp [changeChooser] at move

theorem chooserEven_reverses : Reverses (changeChooser 0) := by
  exact changeChooser_reverses 0

theorem chooserOdd_reverses : Reverses (changeChooser 1) := by
  exact changeChooser_reverses 1

theorem acquisitionStart (b address group : ℕ) (block : 3 ≤ b) (positive : 0 < address)
    (valid : 2 ≤ b * group + address) (first : relative b address group = 0) :
    address = 2 ∧ group = 0 := by
  unfold relative at first
  cases group with
  | zero => simp only [Nat.mul_zero, zero_add] at first valid; omega
  | succ group => rw [Nat.mul_succ] at first; omega

/-- Request 206. At the first acquisition position the group is zero and
the pair guard fixes the parameter to the left site's supplied value for
owner 2. For all other owners canonical labels have parameter zero. -/
def exit (address supplied : ℕ) : Clock → Option (Clock × Bool)
  | .chooser owner =>
    if address = 2 then some (.acquiring owner 0 (if owner = 2 then supplied else 0), false)
    else none
  | .acquiring owner group param =>
    if address = 2 ∧ group = 0 ∧ param = (if owner = 2 then supplied else 0)
    then some (.chooser owner, true) else none
  | _ => none

theorem exit_reverses (address supplied : ℕ) : Reverses (exit address supplied) := by
  intro x y side move
  cases x with
  | chooser owner =>
    by_cases h : address = 2
    · simp only [exit, h, ite_true, Option.some.injEq, Prod.mk.injEq] at move
      obtain ⟨rfl, rfl⟩ := move
      simp [exit, h]
    · simp [exit, h] at move
  | acquiring owner group param =>
    by_cases h : address = 2 ∧ group = 0 ∧ param = (if owner = 2 then supplied else 0)
    · simp only [exit, h] at move
      obtain ⟨rfl, rfl⟩ := move
      obtain ⟨ha, rfl, rfl⟩ := h
      simp [exit, ha]
    · simp [exit, h] at move
  | idle | trail | head => simp [exit] at move

/-- Request 207 exchanges the last acquisition label and the newborn head.
The head register and park bit are zero on the newborn endpoint. -/
def birth (b address : ℕ) : Clock → Option (Clock × Bool)
  | .acquiring owner group param =>
    if relative b address group = lastPosition b owner
    then some (.head owner group param 1 0 false, false) else none
  | .head owner group param pass data park =>
    if relative b address group = lastPosition b owner ∧ pass = 1 ∧ data = 0 ∧ park = false
    then some (.acquiring owner group param, true) else none
  | _ => none

theorem birth_reverses (b address : ℕ) : Reverses (birth b address) := by
  intro x y side move
  cases x with
  | acquiring owner group param =>
    by_cases last : relative b address group = lastPosition b owner
    · simp only [birth, last, ite_true, Option.some.injEq, Prod.mk.injEq] at move
      obtain ⟨rfl, rfl⟩ := move
      simp [birth, last]
    · simp [birth, last] at move
  | head owner group param pass data park =>
    by_cases last : relative b address group = lastPosition b owner ∧ pass = 1 ∧
        data = 0 ∧ park = false
    · simp only [birth, last] at move
      obtain ⟨rfl, rfl⟩ := move
      obtain ⟨h, rfl, rfl, rfl⟩ := last
      simp [birth, h]
    · simp [birth, last] at move
  | idle | chooser | trail => simp [birth] at move

/-- The successor-address check and the consecutive relative positions fix
the group carried into the new acquisition site. -/
theorem acquisitionGroup (b a a' g g' : ℕ) (hb : 0 < b)
    (ha : 0 < a ∧ a ≤ b) (next : a' = a % b + 1)
    (hmin : 2 ≤ b * g + a) (hmin' : 2 ≤ b * g' + a')
    (consecutive : relative b a' g' = relative b a g + 1) :
    g' = g + if a = b then 1 else 0 := by
  have summed : b * g' + a' = b * g + a + 1 := by
    unfold relative at consecutive
    omega
  by_cases seam : a = b
  · subst a
    simp only [Nat.mod_self, zero_add] at next
    have hh : b * g' = b * (g + 1) := by rw [Nat.mul_succ]; omega
    simpa using Nat.eq_of_mul_eq_mul_left hb hh
  · rw [Nat.mod_eq_of_lt (by omega)] at next
    have hh : b * g' = b * g := by omega
    simpa only [seam, ite_false, add_zero] using Nat.eq_of_mul_eq_mul_left hb hh

/-- Request 303 on the two changing sites. On a legal reverse endpoint,
the pair guard requires the common owner and parameter and the successor
group. The trail has phase zero and no parked bit at acquisition time. -/
def acquire (b address : ℕ) : Clock × Clock → Option ((Clock × Clock) × Bool)
  | (.acquiring owner group param, .idle) =>
    if relative b address group < lastPosition b owner then
      some ((.trail owner group param 0 false,
        .acquiring owner (group + if address = b then 1 else 0) param), false)
    else none
  | (.trail owner group param 0 false, .acquiring rightOwner rightGroup rightParam) =>
    if relative b address group < lastPosition b owner ∧
      rightOwner = owner ∧ rightGroup = group + (if address = b then 1 else 0) ∧ rightParam = param
    then some ((.acquiring owner group param, .idle), true)
    else none
  | _ => none

theorem acquire_reverses (b address : ℕ) : Reverses (acquire b address) := by
  rintro ⟨x, z⟩ y side move
  cases x <;> cases z <;> try solve | simp [acquire] at move
  case acquiring.idle owner group param =>
    by_cases before : relative b address group < lastPosition b owner
    · simp only [acquire, before, ite_true, Option.some.injEq, Prod.mk.injEq] at move
      obtain ⟨rfl, rfl⟩ := move
      simp [acquire, before]
    · simp [acquire, before] at move
  case trail.acquiring owner group param pass park rightOwner rightGroup rightParam =>
    cases pass with
    | succ pass => simp [acquire] at move
    | zero =>
      cases park with
      | true => simp [acquire] at move
      | false =>
        by_cases ok : relative b address group < lastPosition b owner ∧ rightOwner = owner ∧
          rightGroup = group + (if address = b then 1 else 0) ∧ rightParam = param
        · simp only [acquire, ok] at move
          obtain ⟨rfl, rfl⟩ := move
          obtain ⟨h, rfl, rfl, rfl⟩ := ok
          simp [acquire, h]
        · simp [acquire, ok] at move

/-- Used by requests 208 and 209. The two directions evaluate the same
indexed pass. At an ordinary turn that pass acts as a reversible bit edit. -/
def turn (P endpoint parity : ℕ) (position : ℕ → ℕ)
    (act : ℕ → (ℕ × Bool) → (ℕ × Bool)) : Clock × Bool → Option ((Clock × Bool) × Bool)
  | (.head owner group param j data park, tape) =>
    let forward := j % 2 = parity
    let pass := if forward then j else j - 1
    if position group = endpoint ∧ 1 ≤ pass ∧ pass < P then
      let (nextData, nextTape) := act pass (data, tape)
      some ((.head owner group param (if forward then pass + 1 else pass)
        nextData park, nextTape), decide (¬forward))
    else none
  | _ => none

theorem turn_reverses (P endpoint parity : ℕ) (hp : parity < 2) (position : ℕ → ℕ)
    (act : ℕ → (ℕ × Bool) → (ℕ × Bool))
    (involutive : ∀ pass, Function.Involutive (act pass)) :
    Reverses (turn P endpoint parity position act) := by
  rintro ⟨clock, tape⟩ y side move
  cases clock <;> try solve | simp [turn] at move
  case head owner group param j data park =>
    by_cases forward : j % 2 = parity
    · by_cases ok : position group = endpoint ∧ 1 ≤ j ∧ j < P
      · have hnext : (j + 1) % 2 ≠ parity := by omega
        generalize hdata : act j (data, tape) = out at *
        obtain ⟨a, t⟩ := out
        have undo : act j (a, t) = (data, tape) := hdata ▸ involutive j (data, tape)
        simp [turn, forward, ok, hdata] at move
        obtain ⟨rfl, rfl⟩ := move
        simp [turn, hnext, ok, undo]
      · simp [turn, forward, ok] at move
    · by_cases ok : position group = endpoint ∧ 1 ≤ j - 1 ∧ j - 1 < P
      · have hnext : (j - 1) % 2 = parity := by omega
        have hprev : j - 1 + 1 = j := by omega
        generalize hdata : act (j - 1) (data, tape) = out at *
        obtain ⟨a, t⟩ := out
        have undo : act (j - 1) (a, t) = (data, tape) := hdata ▸ involutive (j - 1) (data, tape)
        simp [turn, forward, ok, hdata] at move
        obtain ⟨rfl, rfl⟩ := move
        simp [turn, hnext, ok, undo, hprev]
      · simp [turn, forward, ok] at move

theorem oddTurn_reverses (P : ℕ) (position : ℕ → ℕ) (act : ℕ → (ℕ × Bool) → (ℕ × Bool))
    (involutive : ∀ pass, Function.Involutive (act pass)) :
    Reverses (turn P 0 1 position act) := by
  exact turn_reverses _ _ _ (by decide) _ _ involutive

theorem evenTurn_reverses (P last : ℕ) (position : ℕ → ℕ)
    (act : ℕ → (ℕ × Bool) → (ℕ × Bool))
    (involutive : ∀ pass, Function.Involutive (act pass)) :
    Reverses (turn P last 0 position act) := by
  exact turn_reverses _ _ _ (by decide) _ _ involutive

/-- The departure site's head register, park bit, and tape bit. The
arrival site's tape and park bits are unchanged by a sweep. -/
abbrev SweepData := ℕ × Bool × Bool

/-- Requests 304 and 305 in departure-arrival order. The same geometry
predicate holds on the two endpoints because the edit preserves the names,
groups and parameter. The inverse transport restores the old park bit
and departure tape before returning the head to the departure site. -/
def sweep (parity : ℕ) (adjacent : ℕ → ℕ → Prop) [DecidableRel adjacent]
    (transport : ℕ → ℕ → ℕ → ℕ → SweepData ≃ SweepData) :
    (Clock × Clock) × Bool → Option (((Clock × Clock) × Bool) × Bool)
  | ((.head n g pa j h px, .trail ny gy py jy parkY), tape) =>
    if 0 < j ∧ jy + 1 = j ∧ j % 2 = parity ∧ adjacent g gy ∧ ny = n ∧ py = pa then
      let (data, park, nextTape) := transport n pa j g (h, px, tape)
      some (((.trail n g pa j park, .head n gy pa j data parkY), nextTape), false)
    else none
  | ((.trail n g pa j px, .head ny gy py jy h parkY), tape) =>
    if 0 < j ∧ jy = j ∧ j % 2 = parity ∧ adjacent g gy ∧ ny = n ∧ py = pa then
      let (data, park, prevTape) := (transport n pa j g).symm (h, px, tape)
      some (((.head n g pa j data park, .trail n gy pa (j - 1) parkY), prevTape), true)
    else none
  | _ => none

theorem sweep_reverses (parity : ℕ) (adjacent : ℕ → ℕ → Prop) [DecidableRel adjacent]
    (transport : ℕ → ℕ → ℕ → ℕ → SweepData ≃ SweepData) :
    Reverses (sweep parity adjacent transport) := by
  rintro ⟨⟨x, z⟩, tape⟩ y side move
  cases x <;> cases z <;> try solve | simp [sweep] at move
  case head.trail n g pa j h px ny gy py jy parkY =>
    by_cases ok : 0 < j ∧ jy + 1 = j ∧ j % 2 = parity ∧ adjacent g gy ∧ ny = n ∧ py = pa
    · obtain ⟨pos, phase, hp, ha, sameName, sameParam⟩ := ok
      subst ny
      subst py
      have prev : j - 1 = jy := by omega
      generalize hdata : transport n pa j g (h, px, tape) = out at *
      obtain ⟨data, park, nextTape⟩ := out
      have undo : (transport n pa j g).symm (data, park, nextTape) = (h, px, tape) :=
        hdata ▸ Equiv.symm_apply_apply _ _
      simp [sweep, pos, phase, hp, ha, hdata] at move
      obtain ⟨rfl, rfl⟩ := move
      simp [sweep, pos, hp, ha, undo, prev]
    · simp [sweep, ok] at move
  case trail.head n g pa j px ny gy py jy h parkY =>
    by_cases ok : 0 < j ∧ jy = j ∧ j % 2 = parity ∧ adjacent g gy ∧ ny = n ∧ py = pa
    · obtain ⟨pos, phase, hp, ha, sameName, sameParam⟩ := ok
      subst jy
      subst ny
      subst py
      have prev : j - 1 + 1 = j := by omega
      generalize hdata : (transport n pa j g).symm (h, px, tape) = out at *
      obtain ⟨data, park, prevTape⟩ := out
      have undo : transport n pa j g (data, park, prevTape) = (h, px, tape) :=
        hdata ▸ Equiv.apply_symm_apply _ _
      simp [sweep, pos, hp, ha, hdata] at move
      obtain ⟨rfl, rfl⟩ := move
      simp [sweep, pos, hp, ha, undo, prev]
    · simp [sweep, ok] at move

theorem sweepLeft_reverses (adjacent : ℕ → ℕ → Prop) [DecidableRel adjacent]
    (transport : ℕ → ℕ → ℕ → ℕ → SweepData ≃ SweepData) :
    Reverses (sweep 1 adjacent transport) := by
  exact sweep_reverses _ _ _

theorem sweepRight_reverses (adjacent : ℕ → ℕ → Prop) [DecidableRel adjacent]
    (transport : ℕ → ℕ → ℕ → ℕ → SweepData ≃ SweepData) :
    Reverses (sweep 0 adjacent transport) := by
  exact sweep_reverses _ _ _


end ChainGap.SourceMoves
