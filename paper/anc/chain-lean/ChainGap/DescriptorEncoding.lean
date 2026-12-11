import ChainGap.PackedLayout
import ChainGap.SourceMoves

namespace ChainGap

structure DecodedMove (α : Type) where
  target : α
  final : Bool
  stripH : Bool

def moveWord (target : ℕ) (final stripH : Bool) : ℕ :=
  (1 + 2 * final.toNat + 4 * stripH.toNat) + 16 * target

private theorem moveWord_mod (target : ℕ) (final stripH : Bool) :
    moveWord target final stripH % 16 = 1 + 2 * final.toNat + 4 * stripH.toNat := by
  rw [moveWord, Nat.add_mul_mod_self_left]
  cases final <;> cases stripH <;> decide

private theorem moveWord_bit (target : ℕ) (final stripH : Bool) (i : ℕ) (hi : i < 4) :
    (moveWord target final stripH).testBit i =
      (1 + 2 * final.toNat + 4 * stripH.toNat).testBit i := by
  have h : (moveWord target final stripH % (2 ^ 4)).testBit i =
      (moveWord target final stripH).testBit i := by
    rw [Nat.testBit_mod_two_pow]
    simp [hi]
  rw [← h, show (2 : ℕ)^4 = 16 by decide, moveWord_mod]

theorem moveWord_reads (target : ℕ) (final stripH : Bool) :
    moveWord target final stripH / 16 = target ∧ active (moveWord target final stripH) ∧
      finalSide (moveWord target final stripH) = final ∧
      hadamard (moveWord target final stripH) = stripH := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [moveWord, Nat.add_mul_div_left _ _ (by decide)]
    have h : 1 + 2 * final.toNat + 4 * stripH.toNat < 16 := by
      cases final <;> cases stripH <;> decide
    rw [Nat.div_eq_of_lt h, zero_add]
  · rw [active, moveWord_bit _ _ _ _ (by decide)]
    cases final <;> cases stripH <;> decide
  · rw [finalSide, moveWord_bit _ _ _ _ (by decide)]
    cases final <;> cases stripH <;> decide
  · rw [hadamard, moveWord_bit _ _ _ _ (by decide)]
    cases final <;> cases stripH <;> decide

def decodedHadamard {α : Type} (find : α → Option (DecodedMove α)) (d : DecodedMove α) : Bool :=
  if d.final then d.stripH else ((find d.target).map DecodedMove.stripH).getD false

private theorem reverse_decoded {α : Type} (find : α → Option (DecodedMove α))
    (reversible : SourceMoves.Reverses (fun x =>
      (find x).map (fun d => (d.target, d.final))))
    {x : α} {d : DecodedMove α} (seen : find x = some d) :
    ∃ back, find d.target = some back ∧ back.target = x ∧ back.final = !d.final := by
  have reverse := @reversible x d.target d.final (by simp only [seen, Option.map_some])
  cases back : find d.target with
  | none => simp [back] at reverse
  | some b =>
    have same : (b.target, b.final) = (x, !d.final) := by simpa only [back, Option.map_some,
      Option.some.injEq] using reverse
    exact ⟨b, rfl, Prod.mk.inj same⟩

/-- An exact word equation for each successful decoded candidate is enough
to use the reversal proof. Inactive columns need only have a clear active
flag. The diagonal bit has no role in the matching certificate. -/
theorem packedMatching_of_decoded {α : Type} (B o : ℕ) (encode : α ≃ Fin B)
    (find : α → Option (DecodedMove α)) (f : ℕ → ℕ) (replace : α → HeadPair → α)
    (inactive : ∀ x, find x = none → active (f (encode x).val) = false)
    (output : ∀ x d, find x = some d →
      f (encode x).val = moveWord (encode d.target).val d.final d.stripH)
    (reversible : SourceMoves.Reverses (fun x =>
      (find x).map (fun d => (d.target, d.final))))
    (replace_encoded : ∀ x p, (encode (replace x p)).val = writeHeadPair o (encode x).val p)
    (fiber : ∀ x d, find x = some d → decodedHadamard find d → ∀ p,
      ∃ d', find (replace x p) = some d' ∧ decodedHadamard find d' ∧
        d'.target = replace d.target p) :
    PackedMatching o f (· < B) := by
  have reads {x : α} {d : DecodedMove α} (found : find x = some d) :
      packedPartner f (encode x).val = (encode d.target).val ∧
      active (f (encode x).val) ∧ finalSide (f (encode x).val) = d.final ∧
      hadamard (f (encode x).val) = d.stripH := by
    unfold packedPartner
    rw [output _ _ found]
    exact moveWord_reads _ _ _
  have readTag {x : α} {d : DecodedMove α} (found : find x = some d) :
      packedHadamard f (encode x).val = decodedHadamard find d := by
    obtain ⟨back, seen, _, _⟩ := reverse_decoded find reversible found
    have a := reads found
    have b := reads seen
    simp only [packedHadamard, a.2.2.1, a.1, decodedHadamard, seen, Option.map_some,
      Option.getD_some]
    cases d.final <;> simp [a, b]
  constructor
  · intro col bound activeCol
    let x := encode.symm ⟨col, bound⟩
    have decode : (encode x).val = col := congrArg Fin.val (encode.apply_symm_apply ⟨col, bound⟩)
    rw [← decode] at activeCol ⊢
    cases check : find x with
    | none => simp [inactive _ check] at activeCol
    | some d =>
      obtain ⟨back, hback, original, side⟩ := reverse_decoded find reversible check
      have a := reads check
      have b := reads hback
      rw [a.1, b.1, original, a.2.2.1, b.2.2.1, side]
      exact ⟨(encode d.target).isLt, b.2.1, rfl, rfl⟩
  · intro col bound activeCol tag p
    let x := encode.symm ⟨col, bound⟩
    have decode : (encode x).val = col := congrArg Fin.val (encode.apply_symm_apply ⟨col, bound⟩)
    rw [← decode] at activeCol tag ⊢
    cases check : find x with
    | none => simp [inactive _ check] at activeCol
    | some d =>
      have a := reads check
      rw [readTag check] at tag
      obtain ⟨d', seen, hasH, sameTarget⟩ := fiber x d check tag p
      have b := reads seen
      dsimp only
      rw [← replace_encoded, b.1, sameTarget, a.1, ← replace_encoded, readTag seen]
      exact ⟨(encode (replace x p)).isLt, b.2.1, hasH, rfl⟩

end ChainGap
