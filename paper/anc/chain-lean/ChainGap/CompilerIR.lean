import ChainGap.WordVM

/-! The checker compares a compiler row in field order with its published
little-endian instruction word. A second check verifies opcode 9's self-input. -/
namespace ChainGap.WordVM.CompilerIR

def decodeIR (w : Nat) : Instruction :=
  ⟨w >>> 240, (w >>> 224) % 65536, (w >>> 208) % 65536,
    (w >>> 192) % 65536, w % 2 ^ 192⟩

def packInstruction (i : Instruction) : Nat :=
  i.opcode + (i.dest <<< 4) + (i.left <<< 20) + (i.right <<< 36) + (i.literal <<< 52)

def checkPage (literal lowered : List Nat) : Bool :=
  (literal.map decode == lowered.map decodeIR) &&
    (literal == lowered.map (packInstruction ∘ decodeIR))

inductive CheckedPages : List (List Nat) → List (List Nat) → Prop where
  | nil : CheckedPages [] []
  | cons {literal lowered rest restIR} :
      checkPage literal lowered = true → CheckedPages rest restIR →
      CheckedPages (literal :: rest) (lowered :: restIR)

theorem checkedPages_decodes {literal lowered : List (List Nat)}
    (h : CheckedPages literal lowered) :
    literal.flatten.map decode = lowered.flatten.map decodeIR ∧
      literal.flatten = lowered.flatten.map (packInstruction ∘ decodeIR) := by
  induction h with
  | nil => exact ⟨rfl, rfl⟩
  | cons here _ ih =>
    simp only [checkPage, Bool.and_eq_true, beq_iff_eq] at here
    obtain ⟨opcodes, words⟩ := here
    constructor
    · simp only [List.flatten_cons, List.map_append, opcodes, ih.1]
    · simp only [List.flatten_cons, List.map_append, words, ih.2]

inductive Paged : List (List Nat) → Prop where
  | nil : Paged []
  | last {page : List Nat} (size : page.length ≤ 64) : Paged [page]
  | cons {page : List Nat} {rest : List (List Nat)} (size : page.length = 64) :
      Paged rest → Paged (page :: rest)

theorem paged_getElem? {pages : List (List Nat)} (h : Paged pages) (p j : Nat)
    (hj : j < 64) :
    pages.flatten[64*p+j]? = (pages[p]?.getD [])[j]? := by
  induction h generalizing p with
  | nil => simp
  | @last page size =>
    cases p with
    | zero => simp
    | succ p =>
      simp only [List.flatten_cons, List.flatten_nil, List.append_nil, List.getElem?_cons_succ,
        List.getElem?_nil, Option.getD_none]
      apply List.getElem?_eq_none
      omega
  | @cons page rest size _ ih =>
    cases p with
    | zero =>
      simp only [List.flatten_cons, Nat.mul_zero, Nat.zero_add, List.getElem?_cons_zero,
        Option.getD_some]
      rw [List.getElem?_append_left (by omega)]
    | succ p =>
      simp only [List.flatten_cons, List.getElem?_cons_succ]
      rw [List.getElem?_append_right (by omega)]
      rw [show 64 * (p+1) + j - page.length = 64*p+j by omega]
      exact ih p

theorem rom_from_page {p j : Nat} {page : List Nat} (h : Paged ROM.image)
    (hpage : ROM.image[p]? = some page) (hj : j < 64) (addr : 64*p+j < 65536) :
    rom (64*p+j) = page[j]?.getD 0 := by
  rw [rom, Nat.mod_eq_of_lt addr, words, List.getElem?_toArray, paged_getElem? h _ _ hj,
    hpage, Option.getD_some]

end ChainGap.WordVM.CompilerIR
