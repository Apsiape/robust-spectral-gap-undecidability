import RobustGap.Diag
import PlanarGap.Definitions
import PlanarGap.Machine

/-! Register projection, address and selector parameters from §§2.3–3.2. -/

namespace PlanarGap

theorem register_value {K j : ℕ} (hj : j ≤ K) :
    ∀ t ≤ K, register K j t = (if j ≤ K - t then j else 0, terminalAnswer K j) := by
  intro t
  induction t with
  | zero => simp [register, hj]
  | succ t ih =>
    intro ht
    rw [register, ih (by omega)]
    by_cases h : j ≤ K - (t + 1)
    · have h' : j ≤ K - t := by omega
      simp [projectRegister, h, h']
    · by_cases h' : j ≤ K - t <;> simp [projectRegister, h, h']

theorem register_selects {K j p : ℕ} (hj : j ≤ K) (hp : 0 < p) (hK : p ≤ K) :
    (register K j (K - p)).1 = p ↔ j = p := by
  rw [register_value hj (K - p) (by omega), show K - (K - p) = p by omega]
  split_ifs <;> omega

theorem register_answer (K j t : ℕ) : (register K j t).2 = terminalAnswer K j := by
  induction t with
  | zero => rfl
  | succ t ih => exact ih

theorem sizeParam_pos (C₀ p : ℕ) : 0 < sizeParam C₀ p := by
  unfold sizeParam
  omega

theorem threshold_primrec (C₀ : ℕ) : Primrec (threshold C₀) := by
  have pow := RobustGap.primrec_pow
  have lconst : ∀ n : ℕ, Primrec (fun _ : ℕ => n) := Primrec.const
  have az : Primrec (fun k => C₀ + k) := Primrec.nat_add.comp (lconst C₀) Primrec.id
  have zm : Primrec (zoom C₀) :=
    Primrec.nat_mul.comp (lconst boxSide)
      (Primrec.succ.comp (pow.comp (lconst 2) az))
  have per : Primrec (period C₀) := by
    have step : Primrec₂ (fun t x => zoom C₀ t * x) :=
      Primrec.nat_mul.comp (zm.comp Primrec.fst) Primrec.snd
    refine (Primrec.nat_rec₁ 1 step).of_eq fun t => ?_
    induction t with
    | zero => rfl
    | succ t ih => simpa only [period] using congrArg (zoom C₀ t * ·) ih
  have tp (i : ℕ) : Primrec (fun k => tap C₀ k i) := by
    have v : Primrec (vertices C₀) := pow.comp (lconst 2) (Primrec.nat_div.comp az (lconst 4))
    unfold tap
    exact Primrec.nat_add.comp
      (Primrec.nat_mul.comp (lconst boxSide)
        (Primrec.nat_add.comp (lconst 128) (Primrec.nat_mul.comp (lconst 64)
          (Primrec.nat_add.comp (Primrec.nat_mul.comp (lconst 4) v) (lconst i))))) (lconst 140)
  have digit (i : ℕ) := Primrec.nat_mul.comp per (tp i)
  have low : Primrec (lowerAddress C₀) := by
    have step : Primrec₂ (fun t x => x + period C₀ t * tap C₀ t 0) :=
      Primrec.nat_add.comp Primrec.snd ((digit 0).comp Primrec.fst)
    refine (Primrec.nat_rec₁ 0 step).of_eq fun t => ?_
    induction t with
    | zero => rfl
    | succ t ih => simpa only [lowerAddress] using congrArg (· + period C₀ t * tap C₀ t 0) ih
  exact Primrec.succ.comp (Primrec.nat_mul.comp (lconst 2) (Primrec.nat_add.comp (digit 1) low))

theorem selectorGapDen_primrec : Primrec selectorGapDen := by
  exact Primrec.nat_mul.comp
    (Primrec.nat_mul.comp (Primrec.const 4)
      (Primrec.succ.comp (Primrec.nat_mul.comp (Primrec.const 2) Primrec.id)))
    Primrec.succ

theorem sizeParam_primrec (C₀ : ℕ) : Primrec (sizeParam C₀) := by
  have a := threshold_primrec C₀
  exact Primrec.nat_add.comp (Primrec.nat_add.comp (Primrec.const 2) a)
    (selectorGapDen_primrec.comp a)

end PlanarGap
