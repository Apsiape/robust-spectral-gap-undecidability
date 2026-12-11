import RobustGap.DefsC3b

/-! The positive-program convention of §12.4.1 and its bounded simulation. -/
namespace ChainGap
open RobustGap

def bits (x offset width : ℕ) : ℕ := x / 2 ^ offset % 2 ^ width

/-- Return the width and the payload after dropping the delimiter. -/
def splitProgram : ℕ → ℕ → ℕ × ℕ
  | 0, x => (1, x / 2)
  | fuel + 1, x =>
    if x % 2 = 0 then (1, x / 2)
    else let (width, payload) := splitProgram fuel (x / 2)
         (width + 1, payload)

def decodeProgram (k : ℕ) : ℕ × ℕ := splitProgram k.size k

def counterInstr (k pc : ℕ) : CMInstr ℕ :=
  let (t, payload) := decodeProgram k
  let offset := pc * (3 + 2 * t)
  let next := bits payload (offset + 3) t
  let zero := bits payload (offset + 3 + t) t
  match bits payload offset 3 with
  | 1 => .incA next
  | 2 => .incB next
  | 3 => .decA next zero
  | 4 => .decB next zero
  | _ => .accept

def blank : ℕ × ℕ × ℕ := (0, 0, 0)

def halts (k : ℕ) : Prop :=
  0 < k ∧ (StateTransition.eval (cmStep (counterInstr k)) blank).Dom

/-- Fuel counts instructions, including the halt instruction. -/
def boundedStop {σ : Type} (step : σ → Option σ) : ℕ → σ → Bool
  | 0, _ => false
  | fuel + 1, x =>
    match step x with
    | none => true
    | some y => boundedStop step fuel y

def boundedHalt (k n : ℕ) : Bool :=
  decide (0 < k) && boundedStop (cmStep (counterInstr k)) n blank

theorem boundedStop_sound {σ : Type} (step : σ → Option σ) :
    ∀ n x, boundedStop step n x = true → (StateTransition.eval step x).Dom := by
  intro n
  induction n with
  | zero => simp [boundedStop]
  | succ n ih =>
    intro x hx
    cases e : step x with
    | none => exact Part.dom_iff_mem.mpr ⟨x, StateTransition.mem_eval.mpr
        ⟨Relation.ReflTransGen.refl, e⟩⟩
    | some y =>
      have h := ih y (by simpa [boundedStop, e] using hx)
      obtain ⟨z, hz⟩ := Part.dom_iff_mem.mp h
      obtain ⟨reach, stop⟩ := StateTransition.mem_eval.mp hz
      exact Part.dom_iff_mem.mpr ⟨z, StateTransition.mem_eval.mpr ⟨reach.head e, stop⟩⟩

theorem boundedStop_complete {σ : Type} (step : σ → Option σ) {x : σ}
    (h : (StateTransition.eval step x).Dom) : ∃ K, ∀ n ≥ K, boundedStop step n x = true := by
  obtain ⟨z, hz⟩ := Part.dom_iff_mem.mp h
  refine StateTransition.evalInduction hz fun y hy ih => ?_
  cases e : step y with
  | none =>
    refine ⟨1, fun n hn => ?_⟩
    cases n with
    | zero => omega
    | succ n => simp [boundedStop, e]
  | some next =>
    obtain ⟨K, hK⟩ := ih next e
    refine ⟨K + 1, fun n hn => ?_⟩
    cases n with
    | zero => omega
    | succ n => simpa [boundedStop, e] using hK n (by omega)

theorem boundedHalt_eventually (k : ℕ) :
    ∃ K, ∀ n ≥ K, boundedHalt k n = true ↔ halts k := by
  classical
  have sound (n : ℕ) (h : boundedHalt k n = true) : halts k := by
    obtain ⟨hp, hs⟩ := Bool.and_eq_true_iff.mp h
    exact ⟨of_decide_eq_true hp, boundedStop_sound _ _ _ hs⟩
  by_cases h : halts k
  · obtain ⟨K, hK⟩ := boundedStop_complete _ h.2
    exact ⟨K, fun n hn => ⟨sound n, fun _ =>
      Bool.and_eq_true_iff.mpr ⟨decide_eq_true h.1, hK n hn⟩⟩⟩
  · exact ⟨0, fun n _ => ⟨sound n, fun H => (h H).elim⟩⟩

end ChainGap
