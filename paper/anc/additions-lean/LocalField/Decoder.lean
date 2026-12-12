import LocalField.Readout
import RobustGap.DefsC3b

namespace LocalField

open RobustGap

/-- The blank-input language of the released universal register core. -/
def blankCodeHalts (n : ℕ) : Prop := (univRun n 0).Dom

theorem blankCodeHalts_undecidable : ¬ ComputablePred blankCodeHalts := by
  intro h
  apply ComputablePred.halting_problem 0
  rw [ComputablePred.computable_iff] at h ⊢
  obtain ⟨b, hb, he⟩ := h
  refine ⟨fun c => b (Encodable.encode c), hb.comp Primrec.encode.to_comp, ?_⟩
  funext c
  simpa [blankCodeHalts, univRun, Denumerable.ofNat_encode] using
    congrFun he (Encodable.encode c)

noncomputable def bits (H : ℕ → Prop) (n : ℕ) : Bool := by
  classical
  exact decide (H n)

noncomputable def bitPrefix (H : ℕ → Prop) : ℕ → List Bool
  | 0 => []
  | n+1 => bitPrefix H n ++ [bits H n]

/-- A rational cut for each finite prefix and a computable accuracy at which it separates the
next bit. The inequalities are required only at the actual finite prefixes. -/
structure ReadoutCuts (H : ℕ → Prop) (x : ℝ) where
  cut : List Bool → RatCode
  precision : ℕ → ℕ
  computable_cut : Computable cut
  computable_precision : Computable precision
  zero_separated : ∀ n, ¬ H n → x + 2 / 2 ^ precision n ≤ (cut (bitPrefix H n)).val
  one_separated : ∀ n, H n → (cut (bitPrefix H n)).val + 2 / 2 ^ precision n ≤ x

def decodeStep (a : ℕ → RatCode) (cut : List Bool → RatCode) (p : ℕ → ℕ)
    (n : ℕ) (l : List Bool) : Bool :=
  (cut l).lt (a (p n))

def decodePrefix (a : ℕ → RatCode) (cut : List Bool → RatCode) (p : ℕ → ℕ) :
    ℕ → List Bool
  | 0 => []
  | n+1 => decodePrefix a cut p n ++ [decodeStep a cut p n (decodePrefix a cut p n)]

theorem computable_decodeStep (a : ℕ → RatCode) (cut : List Bool → RatCode) (p : ℕ → ℕ)
    (ha : Computable a) (hc : Computable cut) (hp : Computable p) :
    Computable₂ (decodeStep a cut p) :=
  RatCode.primrec_lt.to_comp.comp (hc.comp Computable.snd) (ha.comp (hp.comp Computable.fst))

theorem computable_decodePrefix (a : ℕ → RatCode) (cut : List Bool → RatCode) (p : ℕ → ℕ)
    (ha : Computable a) (hc : Computable cut) (hp : Computable p) :
    Computable (decodePrefix a cut p) := by
  have h : Computable₂ fun (_ : ℕ) (nl : ℕ × List Bool) =>
      nl.2 ++ [decodeStep a cut p nl.1 nl.2] :=
    Computable.list_append.comp (Computable.snd.comp Computable.snd)
      (Primrec.list_cons.to_comp.comp ((computable_decodeStep a cut p ha hc hp).comp
        (Computable.fst.comp Computable.snd) (Computable.snd.comp Computable.snd))
        (Computable.const []))
  refine (Computable.nat_rec Computable.id (Computable.const []) h).of_eq fun n => ?_
  change (Nat.rec [] (fun j acc => acc ++ [decodeStep a cut p j acc]) n) =
    decodePrefix a cut p n
  induction n with
  | zero => rfl
  | succ n ih => simp only [decodePrefix, ih]

theorem decodeStep_correct (H : ℕ → Prop) (x : ℝ) (C : ReadoutCuts H x)
    (a : ℕ → RatCode) (ha : ∀ k, |(a k).val - x| ≤ 1 / 2 ^ k) (n : ℕ) :
    decodeStep a C.cut C.precision n (bitPrefix H n) = bits H n := by
  classical
  have he := abs_le.mp (ha (C.precision n))
  have hp : (0 : ℝ) < 1 / 2 ^ C.precision n := by positivity
  have h2 : (2 : ℝ) / 2 ^ C.precision n = 2 * (1 / 2 ^ C.precision n) := by ring
  by_cases h : H n
  · have hsep := C.one_separated n h
    rw [h2] at hsep
    have hlt : (C.cut (bitPrefix H n)).val < (a (C.precision n)).val := by linarith
    simpa [decodeStep, bits, h] using (RatCode.lt_true _ _).mpr hlt
  · have hsep := C.zero_separated n h
    rw [h2] at hsep
    have hlt : ¬ (C.cut (bitPrefix H n)).val < (a (C.precision n)).val := by
      intro hh
      linarith
    have hr : (C.cut (bitPrefix H n)).lt (a (C.precision n)) = false := by
      cases e : (C.cut (bitPrefix H n)).lt (a (C.precision n)) with
      | false => rfl
      | true => exact (hlt ((RatCode.lt_true _ _).mp e)).elim
    simpa [decodeStep, bits, h] using hr

theorem decodedBits (H : ℕ → Prop) (x : ℝ) (C : ReadoutCuts H x)
    (hx : ComputableReal x) : ComputablePred H := by
  classical
  obtain ⟨a, ha, herror⟩ := hx
  have hprefix : ∀ n, decodePrefix a C.cut C.precision n = bitPrefix H n := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      simp only [decodePrefix, bitPrefix, ih, decodeStep_correct H x C a herror n]
  rw [ComputablePred.computable_iff]
  refine ⟨fun n => decodeStep a C.cut C.precision n (decodePrefix a C.cut C.precision n), ?_, ?_⟩
  · exact (computable_decodeStep _ _ _ ha C.computable_cut C.computable_precision).comp
      Computable.id (computable_decodePrefix _ _ _ ha C.computable_cut C.computable_precision)
  · funext n
    change H n = (decodeStep a C.cut C.precision n (decodePrefix a C.cut C.precision n) = true)
    rw [hprefix, decodeStep_correct H x C a herror n]
    simp [bits]

theorem cleanValue_noncomputable {x : ℝ} (C : ReadoutCuts blankCodeHalts x) :
    ¬ ComputableReal x :=
  fun hx => blankCodeHalts_undecidable (decodedBits blankCodeHalts x C hx)

end LocalField

