import Mathlib.Basic.Complex.Basic
import Mathlib.Tactic.NormNum
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.Constructions

namespace LocalField

abbrev ChargePair := Bool × Bool

def signScalar (s : Bool) : ℂ := if s then -1 else 1

def pauliEntry (x z i j : Bool) : ℂ :=
  if Bool.xor i j = x then signScalar (z && j) else 0

def conformingBell (sx sz : Bool) (p : ChargePair) : ℂ :=
  if Bool.xor p.1 p.2 = sz then signScalar (sx && p.1) else 0

private def flipRight (p : ChargePair) : ChargePair := (p.1, !p.2)
def flipPair (p : ChargePair) : ChargePair := (!p.1, !p.2)

private theorem signScalar_injective : Function.Injective signScalar := by
  intro a b h
  cases a <;> cases b <;> first | rfl | norm_num [signScalar] at h

private theorem recover_xor (a b c : Bool) : Bool.xor a b = c → a = Bool.xor c b := by
  cases a <;> cases b <;> cases c <;> decide

private theorem xor_eq_of_eq_xor_false (a b : Bool) : Bool.xor a b = false → b = a := by
  cases a <;> cases b <;> decide

/-- The two generator conjugations on the left charge and simultaneous conjugation on
both charges force the cut kernel into the corresponding one-dimensional Pauli line. -/
theorem dCharacter_kernel (x z : Bool) (K : ChargePair → ChargePair → ℂ)
    (leftX : ∀ p q, K (!p.1, p.2) (!q.1, q.2) = signScalar z * K p q)
    (leftZ : ∀ p q, signScalar (Bool.xor p.1 q.1) * K p q = signScalar x * K p q)
    (bothX : ∀ p q, K (flipPair p) (flipPair q) = K p q)
    (bothZ : ∀ p q, signScalar (Bool.xor (Bool.xor p.1 q.1) (Bool.xor p.2 q.2)) * K p q = K p q) :
    ∃ a : ℂ, ∀ p q, K p q = a * pauliEntry x z p.1 q.1 * pauliEntry x z p.2 q.2 := by
  let a := K (x, x) (false, false)
  refine ⟨a, ?_⟩
  have rightX (p q : ChargePair) :
      K (flipRight p) (flipRight q) = signScalar z * K p q := by
    have h := leftX (flipPair p) (flipPair q)
    rw [bothX p q] at h
    simpa [flipPair, flipRight] using h
  have support (p q : ChargePair) (hn : K p q ≠ 0) :
      Bool.xor p.1 q.1 = x ∧ Bool.xor p.2 q.2 = x := by
    have h₁ := signScalar_injective (mul_right_cancel₀ hn (leftZ p q))
    have hb : signScalar (Bool.xor (Bool.xor p.1 q.1) (Bool.xor p.2 q.2)) =
        signScalar false := by
      apply mul_right_cancel₀ hn
      simpa [signScalar] using bothZ p q
    have h₂ := xor_eq_of_eq_xor_false _ _ (signScalar_injective hb)
    exact ⟨h₁, h₂.trans h₁⟩
  have normalize (q : ChargePair) :
      K (Bool.xor x q.1, Bool.xor x q.2) q =
        a * signScalar (z && q.1) * signScalar (z && q.2) := by
    rcases q with ⟨u, v⟩
    cases u <;> cases v
    · simp [a, signScalar]
    · simpa [a, flipRight, signScalar, mul_comm] using rightX (x, x) (false, false)
    · simpa [a, signScalar, mul_comm] using leftX (x, x) (false, false)
    · cases z <;> simpa [a, flipPair, signScalar] using bothX (x, x) (false, false)
  intro p q
  by_cases h₁ : Bool.xor p.1 q.1 = x
  · by_cases h₂ : Bool.xor p.2 q.2 = x
    · have hp : p = (Bool.xor x q.1, Bool.xor x q.2) :=
        Prod.ext (recover_xor _ _ _ h₁) (recover_xor _ _ _ h₂)
      simp only [pauliEntry, ite_eq_left h₁, ite_eq_left h₂]
      exact (congrArg (fun r => K r q) hp).trans (normalize q)
    · have h0 : K p q = 0 := by
        by_contra hn
        exact h₂ (support p q hn).2
      simp [h0, pauliEntry, h₂]
  · have h0 : K p q = 0 := by
      by_contra hn
      exact h₁ (support p q hn).1
    simp [h0, pauliEntry, h₁]

/-- Acting on both charges by the corresponding Pauli gives the Bell-label character. -/
theorem dBell_character (x z sx sz : Bool) (p : ChargePair) :
    signScalar (z && p.1) * signScalar (z && p.2) *
      conformingBell sx sz (Bool.xor p.1 x, Bool.xor p.2 x) =
    signScalar (Bool.xor (x && sx) (z && sz)) * conformingBell sx sz p := by
  rcases p with ⟨u, v⟩
  cases x <;> cases z <;> cases sx <;> cases sz <;> cases u <;> cases v <;>
    norm_num [signScalar, conformingBell, Bool.xor]

abbrev FourCharges := ChargePair × ChargePair

private def parity (p : ChargePair) : Bool := Bool.xor p.1 p.2
private def flipTogether (p : FourCharges) : FourCharges := (flipPair p.1, flipPair p.2)

private abbrev commonAllowed (p : FourCharges) : Prop := parity p.1 = parity p.2

private abbrev independentAllowed (p : FourCharges) : Prop :=
  parity p.1 = false ∧ parity p.2 = false

private def independentMove (p q : FourCharges) : Prop :=
  q = (flipPair p.1, p.2) ∨ q = (p.1, flipPair p.2)

private def invariantSpace {ι : Type} (support : ι → Prop) (move : ι → ι → Prop) :
    Submodule ℂ (ι → ℂ) where
  carrier := {v | (∀ p, ¬ support p → v p = 0) ∧ ∀ p q, move p q → v p = v q}
  zero_mem' := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩
  add_mem' := by
    rintro f g ⟨hf, hf'⟩ ⟨hg, hg'⟩
    exact ⟨fun p h => by simp [hf p h, hg p h], fun p q h => by simp [hf' p q h, hg' p q h]⟩
  smul_mem' := by
    rintro c f ⟨hf, hf'⟩
    exact ⟨fun p h => by simp [hf p h], fun p q h => by simp [hf' p q h]⟩

/-- On the common transported factor, the generators act on both front and rear pairs. -/
def commonFusion : Submodule ℂ (FourCharges → ℂ) :=
  invariantSpace commonAllowed fun p q => q = flipTogether p

/-- On distinct transported factors, the front and rear pairs are invariant independently. -/
def separateFusion : Submodule ℂ (FourCharges → ℂ) :=
  invariantSpace independentAllowed independentMove

private def representative (r : ChargePair) : FourCharges :=
  ((false, r.1), (r.2, Bool.xor r.1 r.2))

private def orbitIndex (p : FourCharges) : ChargePair :=
  (parity p.1, Bool.xor p.1.1 p.2.1)

private theorem representative_valid (r : ChargePair) : commonAllowed (representative r) := by
  rcases r with ⟨u, v⟩
  cases u <;> cases v <;> decide

private theorem representative_index (r : ChargePair) : orbitIndex (representative r) = r := by
  rcases r with ⟨u, v⟩
  cases u <;> cases v <;> rfl

private theorem common_orbit (p : FourCharges) : commonAllowed p →
    representative (orbitIndex p) = p ∨ representative (orbitIndex p) = flipTogether p := by
  rcases p with ⟨⟨a, b⟩, ⟨c, d⟩⟩
  cases a <;> cases b <;> cases c <;> cases d <;> decide

private theorem common_flip (p : FourCharges) :
    (commonAllowed (flipTogether p) ↔ commonAllowed p) ∧
      orbitIndex (flipTogether p) = orbitIndex p := by
  rcases p with ⟨⟨a, b⟩, ⟨c, d⟩⟩
  cases a <;> cases b <;> cases c <;> cases d <;> decide

private noncomputable def commonFusionCoordinates : commonFusion ≃ₗ[ℂ] (ChargePair → ℂ) := by
  classical
  let lift (f : ChargePair → ℂ) : commonFusion :=
    ⟨fun p => if commonAllowed p then f (orbitIndex p) else 0,
      by
        constructor
        · intro p hp
          simp [hp]
        · rintro p q rfl
          simp [(common_flip p).1, (common_flip p).2]⟩
  refine
    { toFun := fun f r => f.val (representative r)
      invFun := lift
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := ?_
      right_inv := ?_ }
  · intro f
    apply Subtype.ext
    funext p
    obtain ⟨vanish, stable⟩ := f.property
    by_cases hp : commonAllowed p
    · change (if commonAllowed p then f.val (representative (orbitIndex p)) else 0) = f.val p
      rw [ite_eq_left hp]
      rcases common_orbit p hp with h | h
      · rw [h]
      · rw [h]; exact (stable p (flipTogether p) rfl).symm
    · change (if commonAllowed p then f.val (representative (orbitIndex p)) else 0) = f.val p
      rw [ite_eq_right hp, vanish p hp]
  · intro f
    funext r
    change (if commonAllowed (representative r) then f (orbitIndex (representative r)) else 0) = f r
    rw [ite_eq_left (representative_valid r), representative_index]

private def zeroCharges : FourCharges := ((false, false), (false, false))

private theorem independent_flip {p q : FourCharges} (h : independentMove p q) :
    independentAllowed q ↔ independentAllowed p := by
  rcases p with ⟨⟨a, b⟩, ⟨c, d⟩⟩
  rcases h with rfl | rfl <;>
    cases a <;> cases b <;> cases c <;> cases d <;> decide

private theorem independent_same (f : separateFusion) (p : FourCharges)
    (h : independentAllowed p) : f.val p = f.val zeroCharges := by
  obtain ⟨_, stable⟩ := f.property
  rcases p with ⟨⟨a, b⟩, ⟨c, d⟩⟩
  obtain ⟨hb, hd⟩ := h
  have hb' := xor_eq_of_eq_xor_false a b hb
  have hd' := xor_eq_of_eq_xor_false c d hd
  subst b
  subst d
  cases a <;> cases c
  · rfl
  · exact stable _ _ (Or.inr rfl)
  · exact stable _ _ (Or.inl rfl)
  · exact (stable _ ((false, false), (true, true)) (Or.inl rfl)).trans
      (stable _ _ (Or.inr rfl))

private noncomputable def separateFusionCoordinate : separateFusion ≃ₗ[ℂ] ℂ := by
  classical
  let lift (c : ℂ) : separateFusion :=
    ⟨fun p => if independentAllowed p then c else 0, by
      constructor
      · intro p hp
        simp [hp]
      · intro p q h
        simp [independent_flip h]⟩
  refine
    { toFun := fun f => f.val zeroCharges
      invFun := lift
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := ?_
      right_inv := ?_ }
  · intro f
    apply Subtype.ext
    funext p
    change (if independentAllowed p then f.val zeroCharges else 0) = f.val p
    by_cases hp : independentAllowed p
    · rw [ite_eq_left hp]; exact (independent_same f p hp).symm
    · obtain ⟨vanish, _⟩ := f.property
      rw [ite_eq_right hp, vanish p hp]
  · intro c
    change (if independentAllowed zeroCharges then c else 0) = c
    exact ite_eq_left (show independentAllowed zeroCharges from ⟨rfl, rfl⟩)

/-- Fusion on the common factor has four dimensions, and on separated factors it has one. -/
theorem dFusion_ranks : Module.finrank ℂ commonFusion = 4 ∧
    Module.finrank ℂ separateFusion = 1 := by
  constructor
  · rw [commonFusionCoordinates.finrank_eq, Module.finrank_fintype_fun_eq_card]
    decide
  · rw [separateFusionCoordinate.finrank_eq]
    exact Module.finrank_self ℂ

end LocalField
