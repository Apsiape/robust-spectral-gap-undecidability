import Lean

/-! Read the fixed hexadecimal ROM as lists of numerals so that each block
can be checked by kernel reduction. -/
namespace ChainGap.WordVM.ROM
open Lean Elab Term

elab "hex_rom% " input:term : term => do
  let expr ← elabTermEnsuringType input (mkConst ``String)
  let .lit (.strVal source) := expr
    | throwErrorAt input "expected literal ROM text"
  let mut words := #[]
  for line in source.splitOn "\n" do
    let line := (line.dropEndWhile (· == '\r')).toString
    if !line.isEmpty then
      let mut word := 0
      for c in line.toList do
        if '0' ≤ c && c ≤ '9' then
          word := 16 * word + (c.toNat - '0'.toNat)
        else if 'a' ≤ c && c ≤ 'f' then
          word := 16 * word + (c.toNat - 'a'.toNat + 10)
        else
          throwErrorAt input "invalid hexadecimal digit in the ROM"
      words := words.push word
  let pages := (List.range ((words.size + 63) / 64)).map fun i =>
    (words.extract (64 * i) (64 * (i+1))).toList
  return toExpr pages

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def image : List (List Nat) := hex_rom% (include_str "../data/words.hex")

def validWord (w : Nat) : Prop :=
  let op := w % 16
  let dest := (w >>> 4) % 65536
  let left := (w >>> 20) % 65536
  let right := (w >>> 36) % 65536
  let literal := w >>> 52
  w < 2 ^ 244 ∧ op ≤ 11 ∧ dest < 5826 ∧ left < 5826 ∧ right < 5826 ∧
    (1 ≤ op ∧ op ≤ 9 → 2 ≤ dest) ∧ (op = 10 → literal < 12757) ∧
    (2 ≤ op → 0 < left) ∧ (2 ≤ op ∧ op ≤ 5 → 0 < right)

instance (w : Nat) : Decidable (validWord w) := by unfold validWord; infer_instance

private def validPage (page : List Nat) : Bool := page.all fun w => decide (validWord w)

private theorem validated_cons (page : List Nat) (pages : List (List Nat))
    (this : validPage page = true) (rest : pages.all validPage = true) :
    (page :: pages).all validPage = true := by simp [this, rest]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem image_valid : image.all validPage = true := by
  unfold image
  iterate 200
    apply validated_cons
    · decide
  rfl

theorem valid_of_mem (w : Nat) (h : w ∈ image.flatten) : validWord w := by
  obtain ⟨page, hm, hw⟩ := List.mem_flatten.mp h
  have hp := List.all_eq_true.mp image_valid page hm
  exact of_decide_eq_true (List.all_eq_true.mp hp w hw)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem image_size : image.flatten.length = 12757 := by
  rw [List.length_flatten]
  decide

end ChainGap.WordVM.ROM
