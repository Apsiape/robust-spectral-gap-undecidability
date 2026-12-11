import RobustGap.Defs
import Mathlib.Data.Nat.Size
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-! Finite combinatorics and exact scalar bounds used by the open-chain construction. -/
namespace ChainGap

/-- A disabled register is in a different status at the ends of this event. -/
def disability {α : Type*} [DecidableEq α] (before after : Finset α) : Finset α :=
  (before \ after) ∪ (after \ before)

/-- Lemma 6, in terms of the incidence of events on missing registers. The image of
one chosen incident event per register is a cover. Conversely, a cover cannot
account for more disabilities than the sum of the event degrees. -/
theorem vertexCover {α β : Type*} [DecidableEq α] [DecidableEq β]
    (missing : Finset α) (events : Finset β) (incident : β → Finset α) (D : ℕ)
    (covers : missing ⊆ events.biUnion incident)
    (degree : ∀ e ∈ events, (incident e).card ≤ D) :
    missing.card ≤ events.card * D := by
  classical
  calc
    missing.card ≤ (events.biUnion incident).card := Finset.card_le_card covers
    _ ≤ ∑ e ∈ events, (incident e).card := Finset.card_biUnion_le
    _ ≤ ∑ _e ∈ events, D := Finset.sum_le_sum degree
    _ = _ := by simp

/-- Contract after paying one unit for each affected survivor and one per event. -/
theorem contractionArithmetic (events upper D : ℕ)
    (budget : ℕ) (hcover : upper ≤ D * events) (hbudget : events + upper ≤ budget) :
    upper ≤ D * budget / (D + 1) := by
  apply (Nat.le_div_iff_mul_le (by omega)).2
  calc
    upper * (D + 1) = D * upper + upper := by ring
    _ ≤ D * (events + upper) := by rw [Nat.mul_add, Nat.add_comm (D * events)]; omega
    _ ≤ D * budget := Nat.mul_le_mul_left _ hbudget

/-- Greedy independent set used in Lemma 6. The adjacency may have
been obtained by forgetting multiplicities in the disability graph. -/
theorem disabilityIndependent {α : Type*} [DecidableEq α]
    (adj : α → Finset α) (D : ℕ) (degree : ∀ x, (adj x).card ≤ D)
    (noLoop : ∀ x, x ∉ adj x) (symm : ∀ x y, y ∈ adj x → x ∈ adj y)
    (events : Finset α) :
    ∃ I ⊆ events, (∀ x ∈ I, ∀ y ∈ I, y ∉ adj x) ∧
      events.card ≤ (D + 1) * I.card := by
  suffices h : ∀ n (s : Finset α), s.card = n →
    ∃ I ⊆ s, (∀ x ∈ I, ∀ y ∈ I, y ∉ adj x) ∧ s.card ≤ (D + 1) * I.card by
    exact h _ _ rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro s hcard
    by_cases hs : s.Nonempty
    · obtain ⟨a, ha⟩ := hs
      let N := insert a (adj a)
      let remaining := s \ N
      have hsub : remaining ⊆ s := Finset.sdiff_subset
      have hnot : a ∉ remaining := by simp [remaining, N]
      have hlt : remaining.card < n := by
        rw [← hcard]
        exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
          ⟨hsub, fun e => hnot (e.symm ▸ ha)⟩)
      obtain ⟨I, hI, hind, hlarge⟩ := ih _ hlt _ rfl
      have haI : a ∉ I := fun h => hnot (hI h)
      have outside (x : α) (hx : x ∈ I) : x ∉ adj a := by
        have h := (Finset.mem_sdiff.mp (hI hx)).2
        exact fun hx' => h (Finset.mem_insert_of_mem hx')
      refine ⟨insert a I, Finset.insert_subset_iff.mpr ⟨ha, hI.trans hsub⟩, ?_, ?_⟩
      · intro x hx y hy
        rcases Finset.mem_insert.mp hx with hx | hx
        · subst x
          rcases Finset.mem_insert.mp hy with hy | hy
          · subst y
            exact noLoop a
          · exact outside y hy
        · rcases Finset.mem_insert.mp hy with hy | hy
          · subst y
            exact fun bad => outside x hx (symm x a bad)
          · exact hind x hx y hy
      · have hc := Finset.card_le_card_sdiff_add_card (s := s) (t := N)
        have hN : N.card ≤ D + 1 := by
          rw [show N.card = (adj a).card + 1 from Finset.card_insert_of_notMem (noLoop a)]
          exact Nat.add_le_add_right (degree a) 1
        rw [Finset.card_insert_of_notMem haI, Nat.mul_succ]
        exact hc.trans (Nat.add_le_add hlarge hN)
    · have h : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp hs
      subst s
      exact ⟨∅, by simp, by simp, by simp⟩

theorem disabilityCover {α : Type*} [DecidableEq α]
    (adj : α → Finset α) (D : ℕ) (degree : ∀ x, (adj x).card ≤ D)
    (noLoop : ∀ x, x ∉ adj x) (symm : ∀ x y, y ∈ adj x → x ∈ adj y)
    (events : Finset α) :
    ∃ cover ⊆ events,
      (∀ x ∈ events, ∀ y ∈ events, y ∈ adj x → x ∈ cover ∨ y ∈ cover) ∧
      cover.card ≤ D * events.card / (D + 1) := by
  obtain ⟨I, hI, hind, hlarge⟩ := disabilityIndependent adj D degree noLoop symm events
  let cover := events \ I
  refine ⟨cover, Finset.sdiff_subset, ?_, ?_⟩
  · intro x hx y hy edge
    by_cases hxi : x ∈ I
    · exact Or.inr (Finset.mem_sdiff.mpr ⟨hy, fun hyi => hind x hxi y hyi edge⟩)
    · exact Or.inl (Finset.mem_sdiff.mpr ⟨hx, hxi⟩)
  · apply contractionArithmetic I.card cover.card D events.card
    · have heq : cover.card + I.card = events.card := Finset.card_sdiff_add_card_eq_card hI
      rw [← heq, Nat.add_mul, Nat.one_mul] at hlarge
      omega
    · have heq : cover.card + I.card = events.card := Finset.card_sdiff_add_card_eq_card hI
      omega

/-- Reach arithmetic in Lemma 10a. For a zero-based offset in the first
group, the last touched group is at relative index at most seventeen. -/
theorem eighteenGroups (r b offset length : ℕ)
    (hr : r + 12 ≤ b) (ho : offset < b) (hl : length ≤ r) :
    (offset + (length + 16 * b + 12) - 1) / b < 18 := by
  apply (Nat.div_lt_iff_lt_mul (by omega)).2
  omega

theorem eighteenContraction (m : ℕ) : 18 * m / 19 ≤ 100 * m / 101 := by
  apply (Nat.le_div_iff_mul_le (by decide)).2
  have h := (Nat.le_div_iff_mul_le (by decide : 0 < 19)).1
    (le_refl (18 * m / 19))
  omega

/-- In both regions the pass index and gate index use the same origin. -/
def cycleOrigin (E pass : ℕ) : ℕ := if pass > E + 12 then E + 13 else 5
def gateSlot (E pass : ℕ) : ℕ := (pass - cycleOrigin E pass) / 8
def localPass (E pass : ℕ) : ℕ := (pass - cycleOrigin E pass) % 8

theorem checkSlot (E slot r : ℕ) (hr : r < 8)
    (h : 5 + 8 * slot + r ≤ E + 12) :
    gateSlot E (5 + 8 * slot + r) = slot ∧ localPass E (5 + 8 * slot + r) = r := by
  have hh : ¬5 + 8 * slot + r > E + 12 := by omega
  simp only [gateSlot, localPass, cycleOrigin, if_neg hh]
  omega

theorem processingSlot (E slot r : ℕ) (hr : r < 8) :
    gateSlot E (E + 13 + 8 * slot + r) = slot ∧
      localPass E (E + 13 + 8 * slot + r) = r := by
  have hh : E + 13 + 8 * slot + r > E + 12 := by omega
  simp only [gateSlot, localPass, cycleOrigin, if_pos hh]
  omega

/-- The port restoration part of the eight-pass slot. Each exchange is its
own inverse; the exchanged operands see exactly the named gate. -/
theorem slotRestoresPorts {α : Type*} (left middle right : α ≃ α) (gate : α → α) (x : α) :
    let setup := left.trans middle |>.trans right
    left.symm (middle.symm (right.symm (gate (right (middle (left x)))))) =
      setup.symm (gate (setup x)) := rfl

/-- Blocks 4–6 on a paired payload. XOR is the only operation on the work
register. A controlled exchange aligns the input to the first side. -/
def alignPair (partner : ℕ → ℕ) (x : ℕ) (side : Bool) : ℕ × ℕ :=
  let y := partner x
  let (x', y') := if side then (y, x) else (x, y)
  (x', y' ^^^ partner x')

theorem alignmentClean (partner : ℕ → ℕ) (hinv : Function.Involutive partner)
    (x : ℕ) (side : Bool) :
    alignPair partner x side = (if side then partner x else x, 0) := by
  cases side <;> simp [alignPair, hinv x]

/-- In aligned coordinates the Hadamard, controlled copy and Hadamard
act on the side amplitudes by the complementary and minus projectors.
The two Hadamards contribute a combined factor of one half. -/
noncomputable def alignedReadout (a b : ℂ) : (ℂ × ℂ) × (ℂ × ℂ) :=
  let plus := (a + b) / 2
  let minus := (a - b) / 2
  ((plus, plus), (minus, -minus))

theorem blockIdentity (a b : ℂ) :
    let A : ℂ × ℂ := ((a - b) / 2, (b - a) / 2)
    alignedReadout a b = ((a - A.1, b - A.2), A) := by
  dsimp [alignedReadout]
  congr 2 <;> ring

/-- Pad types, independent of the internal simulator and marker fields. -/
inductive SiteKind | leftPad | rightPad | data deriving DecidableEq

def firstField : SiteKind → ℤ
  | .leftPad => -1 | .rightPad => 2 | .data => 0
def lastField : SiteKind → ℤ
  | .leftPad => 2 | .rightPad => -1 | .data => 0

def padCost (L i : ℕ) (s : SiteKind) : ℤ :=
  (if i + 3 < L then firstField s else 0) +
  (if 3 ≤ i then lastField s else 0) +
  (if i < 3 then 1 else if L ≤ i + 3 then 1 else 0)

def prescribedKind (L i : ℕ) : SiteKind :=
  if i < 3 then .leftPad else if L ≤ i + 3 then .rightPad else .data

/-- The field (32), with the scalar offset distributed to the six pad sites. -/
theorem padField (L i : ℕ) (hL : 7 ≤ L) (hi : i < L) (s : SiteKind) :
    (s = prescribedKind L i → padCost L i s = 0) ∧
    (s ≠ prescribedKind L i → 1 ≤ padCost L i s) := by
  by_cases hl : i < 3
  · have hr : i + 3 < L := by omega
    have hm : ¬3 ≤ i := by omega
    cases s <;> simp [padCost, prescribedKind, hl, hr, hm, firstField, lastField]
  · by_cases hr : L ≤ i + 3
    · have hf : ¬ i + 3 < L := by omega
      have hm : 3 ≤ i := by omega
      cases s <;> simp [padCost, prescribedKind, hl, hr, hf, hm, firstField, lastField]
    · have hf : i + 3 < L := by omega
      have hm : 3 ≤ i := by omega
      cases s <;> simp [padCost, prescribedKind, hl, hr, hf, hm, firstField, lastField]

/-- A scaled determinant of a positive spectrum bounds its least entry.
Here the determinant hypothesis is the integrality certificate used in (30). -/
theorem determinantBound (n : ℕ) (s : ℕ → ℝ) (Q B : ℝ)
    (hQ : 0 < Q) (hB : 0 < B)
    (positive : ∀ i, 0 ≤ s i) (bounded : ∀ i, s i ≤ B)
    (determinant : 1 ≤ Q ^ (n + 1) * ∏ i ∈ Finset.range (n + 1), s i) :
    1 / (Q ^ (n + 1) * B ^ n) ≤ s n := by
  have hprod : ∏ i ∈ Finset.range n, s i ≤ B ^ n := by
    clear determinant
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.prod_range_succ, pow_succ]
      exact mul_le_mul ih (bounded n) (positive n) (by positivity)
  rw [Finset.prod_range_succ] at determinant
  apply (div_le_iff₀ (by positivity)).2
  calc
    1 ≤ Q ^ (n + 1) * ((∏ i ∈ Finset.range n, s i) * s n) := determinant
    _ ≤ Q ^ (n + 1) * (B ^ n * s n) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hprod (positive n)) (by positivity)
    _ = _ := by ring

def fieldWidth (n : ℕ) : ℕ := 2048 * (n + 2 ^ 20).size + 16
def blockSize (n : ℕ) : ℕ := (n + 2 ^ 20) ^ 2048
def period (k : ℕ) : ℕ := ∏ n ∈ Finset.range k, blockSize (n + 1)
def siteWidth : ℕ := 688384
def simulatorDimension : ℕ := 2 ^ siteWidth
def localDimension : ℕ := 2 + 8 * simulatorDimension

theorem localDimension_value : localDimension = 2 + 2 ^ 688387 := by
  have h : siteWidth + 3 = 688387 := rfl
  rw [← h, pow_add, localDimension, simulatorDimension, show (2:ℕ)^3 = 8 by decide,
    Nat.mul_comm 8]

theorem widthAtPowers (ell : ℕ) (hel : 21 ≤ ell) :
    2048 * ell + 16 ≤ 2 ^ (ell - 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hel
  induction k with
  | zero => decide
  | succ k ih =>
    rw [show 21 + (k + 1) - 1 = (21 + k - 1) + 1 by omega, pow_succ]
    omega

theorem wordWidthBound (n : ℕ) : fieldWidth n ≤ n + 2 ^ 20 := by
  let v := n + 2 ^ 20
  have hs : 21 ≤ v.size := by
    exact Nat.lt_size.mpr (by dsimp [v]; omega)
  apply (widthAtPowers _ hs).trans
  change 2 ^ (v.size - 1) ≤ v
  exact Nat.lt_size.mp (by omega)

end ChainGap
