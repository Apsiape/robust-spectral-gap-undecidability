import RobustGap.Defs

open scoped BigOperators Matrix.Norms.L2Operator

namespace LocalField

open RobustGap

noncomputable section

/-- Lower corners on the anchored infinite lattice, indexed from zero. -/
abbrev LatticeSite := Fin 3 → ℕ

/-- One same-box table at each lower corner. This type has no index or size argument. -/
abbrev Field (d R : ℕ) := LatticeSite → Table d R 3

def HermitianField {d R : ℕ} (V : Field d R) : Prop := ∀ v, (V v).IsHermitian

/-- The strict sup-norm condition, expressed using a uniform bound below the radius.
The bound is shared across all anchors. -/
def InBall {d R : ℕ} (V : Field d R) (r : ℝ) : Prop :=
  ∃ b : ℝ, b < r ∧ ∀ v, ‖V v‖ ≤ b

def constant {d R : ℕ} (h : Table d R 3) : Field d R := fun _ => h

/-- Restrict the same field to the lower corners whose complete stencil fits in the cube. -/
def anchoredVolume (d R L : ℕ) (T : Field d R) : Matrix (Cfg d 3 L) (Cfg d 3 L) ℂ :=
  ∑ v ∈ anchors R 3 L, placed (T fun j => (v j : ℕ)) v

abbrev Volume (d R : ℕ) (ι : ℕ → Type) :=
  ∀ L, Field d R → Matrix (ι L) (ι L) ℂ

def GappedSetVia {d R : ℕ} {ι : ℕ → Type} [∀ L, Fintype (ι L)]
    [∀ L, DecidableEq (ι L)] (vol : Volume d R ι) (h : ℕ → Table d R 3) (V : Field d R) :
    Set ℕ := {n | Gapped (fun L => vol L (constant (h n) + V))}

def GaplessSetVia {d R : ℕ} {ι : ℕ → Type} [∀ L, Fintype (ι L)]
    [∀ L, DecidableEq (ι L)] (vol : Volume d R ι) (h : ℕ → Table d R 3) (V : Field d R) :
    Set ℕ := {n | Gapless (fun L => vol L (constant (h n) + V))}

abbrev GappedSet {d R : ℕ} (h : ℕ → Table d R 3) :=
  GappedSetVia (anchoredVolume d R) h

abbrev GaplessSet {d R : ℕ} (h : ℕ → Table d R 3) :=
  GaplessSetVia (anchoredVolume d R) h

theorem anchoredVolume_constant (d R L : ℕ) (h : Table d R 3) :
    anchoredVolume d R L (constant h) = volumeHam d R 3 L h := rfl

theorem InBall.iff_iSup {d R : ℕ} (V : Field d R) (r : ℝ)
    (hb : BddAbove (Set.range fun v => ‖V v‖)) :
    InBall V r ↔ (⨆ v, ‖V v‖) < r := by
  constructor
  · rintro ⟨b, hr, h⟩
    exact (ciSup_le h).trans_lt hr
  · intro h
    exact ⟨_, h, le_ciSup hb⟩

end

end LocalField

