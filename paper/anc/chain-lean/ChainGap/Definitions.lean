import RobustGap.MemTest

/-! Definitions shared by the reduction and its comparator. -/
namespace ChainGap
open RobustGap
open scoped Matrix.Norms.L2Operator

noncomputable section

abbrev LocalTable (q : ℕ) := Table q 4 1
abbrev Coordinates := ℕ × List (List (ℕ × ℕ))

def radius : ℚ := 1 / 2

def epsilon (precision : ℕ → ℕ) (k : ℕ) : ℝ :=
  1 / (2 : ℝ) ^ (precision k + 4)

def decodeTable {q D : ℕ} (e : BoxCfg q 4 1 ≃ Fin D) (c : Coordinates) : LocalTable q :=
  ratTable e c.1 c.2

/-- A norm-Cauchy presentation of a computable table in the fixed basis. -/
def HasTableName {q D : ℕ} (e : BoxCfg q 4 1 ≃ Fin D) (V : LocalTable q) : Prop :=
  ∃ name : ℕ → Coordinates, Computable name ∧
    ∀ n, 0 < (name n).1 ∧ ‖decodeTable e (name n) - V‖ ≤ 1 / (2 : ℝ) ^ n

def checkedCoordinates (D j : ℕ) : Coordinates :=
  let c := Denumerable.ofNat Coordinates j
  bif decide (0 < c.1) && memTest radius D c.1 c.2 then c else (1, [])

def family {q D : ℕ} (e : BoxCfg q 4 1 ≃ Fin D) (T : ℕ → LocalTable q)
    (n : ℕ) : LocalTable q :=
  T n.unpair.1 - paperList e radius n.unpair.2

def ExactFamily {q D : ℕ} (e : BoxCfg q 4 1 ≃ Fin D) (F : ℕ → LocalTable q) : Prop :=
  ∃ codes : ℕ → Coordinates × Coordinates, Computable codes ∧
    ∀ n, F n = decodeTable e (codes n).1 - decodeTable e (codes n).2

variable {q : ℕ} {ι : ℕ → Type} [∀ L, Fintype (ι L)] [∀ L, DecidableEq (ι L)]

def SeedSpectra (Vol : ∀ L, LocalTable q → Matrix (ι L) (ι L) ℂ)
    (T : ℕ → LocalTable q) (precision : ℕ → ℕ) (halts : ℕ → Prop) : Prop :=
  ∀ k, 0 < k → ∀ W : LocalTable q, W.IsHermitian → ‖W‖ < epsilon precision k →
    (halts k → Gapped (fun L => Vol L (T k + W))) ∧
    (¬ halts k → Gapless (fun L => Vol L (T k + W)))

def IndexReduction (Vol : ∀ L, LocalTable q → Matrix (ι L) (ι L) ℂ)
    (F : ℕ → LocalTable q) (V : LocalTable q) (index : ℕ → ℕ) (halts : ℕ → Prop) : Prop :=
  Computable index ∧ ∀ k, 0 < k →
    (halts k → index k ∈ gappedSetVia Vol F V) ∧
    (¬ halts k → index k ∈ gaplessSetVia Vol F V)

def openChain (q L : ℕ) (h : LocalTable q) : Matrix (Cfg q 1 L) (Cfg q 1 L) ℂ :=
  volumeHam q 4 1 L h

end
end ChainGap
