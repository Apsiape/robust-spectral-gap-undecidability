import PlanarGap.PhysicalSeed
import PlanarGap.Controller

/-! Exact, primitive recursive rational coordinates for the normalized physical tables. -/
namespace PlanarGap
open RobustGap
open scoped Matrix.Norms.L2Operator

private theorem entryDenominator_primrec : Primrec entryDenominator :=
  Primrec.nat_mul.comp (Primrec.const 10000) selectorGapDen_primrec

private theorem seedDenominator_primrec (C₀ scale : ℕ) : Primrec (seedDenominator C₀ scale) :=
  Primrec.nat_mul.comp (Primrec.const _) (entryDenominator_primrec.comp (threshold_primrec C₀))

private theorem positiveNumerator_primrec (c : SeedCounts) : Primrec c.positiveNumerator := by
  unfold SeedCounts.positiveNumerator
  exact Primrec.nat_add.comp
    (Primrec.nat_add.comp (Primrec.nat_mul.comp entryDenominator_primrec (Primrec.const c.fixedCost))
      (Primrec.nat_mul.comp (Primrec.nat_mul.comp (Primrec.const 20000) Primrec.succ)
        (Primrec.const c.selectorSites)))
    (Primrec.const (100 * c.walls))

private theorem negativeNumerator_primrec (c : SeedCounts) : Primrec c.negativeNumerator := by
  unfold SeedCounts.negativeNumerator
  exact Primrec.nat_add.comp
    (Primrec.nat_add.comp (Primrec.nat_mul.comp entryDenominator_primrec (Primrec.const c.fixedGain))
      (Primrec.nat_mul.comp (Primrec.nat_mul.comp (Primrec.const 2500) selectorGapDen_primrec)
        (Primrec.const c.bonusSites)))
    (Primrec.const c.hops)

theorem seedCoordinates_primrec {A C₀ q D : ℕ} (rule : LetterRule (Fin A))
    (alphabet : ProgramSite C₀ (Fin A) ≃ Fin q) (e : BoxCfg q 3 2 ≃ Fin D) (M scale : ℕ) :
    Primrec (seedCoordinates rule alphabet e M scale) := by
  have hd := seedDenominator_primrec C₀ scale
  have ha := threshold_primrec C₀
  refine hd.pair (Primrec.list_ofFn fun i => Primrec.list_ofFn fun j => ?_)
  let c := physicalEntryCounts rule alphabet M (e.symm i) (e.symm j)
  exact (Primrec.nat_sub.comp (Primrec.nat_add.comp hd ((positiveNumerator_primrec c).comp ha))
    ((negativeNumerator_primrec c).comp ha)).pair hd

private theorem entryMass_le_bareSeedBound {A C₀ q : ℕ} (rule : LetterRule (Fin A))
    (alphabet : ProgramSite C₀ (Fin A) ≃ Fin q) (M : ℕ) (x y : BoxCfg q 3 2) :
    (physicalEntryCounts rule alphabet M x y).mass ≤ bareSeedBound rule alphabet M := by
  unfold bareSeedBound
  refine (Finset.single_le_sum (f := fun z => (physicalEntryCounts rule alphabet M x z).mass)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ y)).trans ?_
  exact Finset.single_le_sum (f := fun z => ∑ j, (physicalEntryCounts rule alphabet M z j).mass)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ x)

private theorem seedOffset_eq {A C₀ q : ℕ} (rule : LetterRule (Fin A))
    (alphabet : ProgramSite C₀ (Fin A) ≃ Fin q) (M p : ℕ) (x y : BoxCfg q 3 2) :
    let scale := physicalScale rule alphabet M
    let den := seedDenominator C₀ scale p
    let a := threshold C₀ p
    let c := physicalEntryCounts rule alphabet M x y
    (((den + c.positiveNumerator a - c.negativeNumerator a : ℕ) : ℝ) - den) / den =
      ((c.positiveNumerator a : ℝ) - c.negativeNumerator a) / den := by
  dsimp only
  let a := threshold C₀ p
  let c := physicalEntryCounts rule alphabet M x y
  let scale := physicalScale rule alphabet M
  let den := seedDenominator C₀ scale p
  have hden : entryDenominator a * c.mass ≤ den := by
    have hscale := physicalScale_large rule alphabet M
    have hm : c.mass ≤ 2 ^ scale :=
      (entryMass_le_bareSeedBound rule alphabet M x y).trans
        (le_trans (by omega : bareSeedBound rule alphabet M ≤ 2 * bareSeedBound rule alphabet M) hscale)
    change entryDenominator a * c.mass ≤ 2 ^ scale * entryDenominator a
    exact Nat.mul_le_mul_left _ hm |>.trans_eq (Nat.mul_comm _ _)
  have hsub : c.negativeNumerator a ≤ den + c.positiveNumerator a := by
    have hnum := (seedNumerators_le c a).trans hden
    omega
  change (((den + c.positiveNumerator a - c.negativeNumerator a : ℕ) : ℝ) - den) / den = _
  rw [Nat.cast_sub hsub, Nat.cast_add]
  ring

private theorem scaledSeed_entry {A C₀ q : ℕ} (rule : LetterRule (Fin A))
    (alphabet : ProgramSite C₀ (Fin A) ≃ Fin q) (M scale p : ℕ) (x y : BoxCfg q 3 2) :
    let a := threshold C₀ p
    let c := physicalEntryCounts rule alphabet M x y
    scaledSeed rule alphabet M scale p x y =
      (((c.positiveNumerator a : ℝ) - c.negativeNumerator a) / seedDenominator C₀ scale p : ℝ) := by
  dsimp only
  rw [scaledSeed, Matrix.smul_apply, bareTable_entryValue, seedValue_eq_fraction,
    smul_eq_mul, ← Complex.ofReal_mul, seedDenominator, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  congr 1
  rw [div_eq_mul_inv, one_mul, div_eq_mul_inv, div_eq_mul_inv, mul_inv_rev]
  ring

theorem seedCoordinates_realizes {A C₀ q D : ℕ} (rule : LetterRule (Fin A))
    (alphabet : ProgramSite C₀ (Fin A) ≃ Fin q) (e : BoxCfg q 3 2 ≃ Fin D) (M p : ℕ) :
    decodeTable e (seedCoordinates rule alphabet e M (physicalScale rule alphabet M) p) =
      scaledSeed rule alphabet M (physicalScale rule alphabet M) p := by
  let scale := physicalScale rule alphabet M
  let T := scaledSeed rule alphabet M scale p
  let den := seedDenominator C₀ scale p
  let a := threshold C₀ p
  let rows := (seedCoordinates rule alphabet e M scale p).2
  let c := physicalEntryCounts rule alphabet M
  have read (x y : BoxCfg q 3 2) :
      (rows.getD (e x) []).getD (e y) (den, den) =
        (den + (c x y).positiveNumerator a - (c x y).negativeNumerator a, den) := by
    simp [rows, seedCoordinates, List.getD_eq_getElem?_getD, den, a, c]
  have targetEntry (x y : BoxCfg q 3 2) :
      T x y = (((((c x y).positiveNumerator a : ℝ) - (c x y).negativeNumerator a) / den : ℝ) : ℂ) :=
    scaledSeed_entry rule alphabet M scale p x y
  have realCoord (x y : BoxCfg q 3 2) :
      ((((den + (c x y).positiveNumerator a - (c x y).negativeNumerator a : ℕ) : ℝ) - den) / den : ℝ) =
        (T x y).re := by
    rw [seedOffset_eq rule alphabet M p x y, targetEntry x y, Complex.ofReal_re]
  have wholeCoord (x y : BoxCfg q 3 2) :
      coordVal den (den + (c x y).positiveNumerator a - (c x y).negativeNumerator a, den) =
        T x y := by
    apply Complex.ext
    · exact realCoord x y
    · rw [targetEntry x y]
      simp [coordVal]
  have isReal (x y : BoxCfg q 3 2) : ((T x y).re : ℂ) = T x y := by
    rw [targetEntry x y, Complex.ofReal_re]
  have herm := scaledSeed_hermitian rule alphabet M scale p
  ext x y : 1
  change ratEntry den rows (e x) (e y) = T x y
  unfold ratEntry
  rcases lt_trichotomy (e x) (e y) with h | h | h
  · rw [ite_eq_left h, read, wholeCoord]
  · have hxy := e.injective h
    subst y
    rw [ite_eq_right (lt_irrefl _), ite_eq_left rfl, read, ← isReal x x]
    exact congrArg Complex.ofReal (realCoord x x)
  · rw [ite_eq_right (not_lt_of_gt h), ite_eq_right (ne_of_gt h), read, wholeCoord]
    exact herm.apply x y

/-- One fixed exponent gives Hermitian seeds of norm at most one half with exact effective
rational coordinates at every program, including the inactive sentinel. -/
theorem physicalSeed_verified {A C₀ q D : ℕ} (rule : LetterRule (Fin A))
    (alphabet : ProgramSite C₀ (Fin A) ≃ Fin q) (e : BoxCfg q 3 2 ≃ Fin D) (M : ℕ) :
    ∃ seed : ℕ → Coordinates, Computable seed ∧
      decodeTable e ∘ seed = scaledSeed rule alphabet M (physicalScale rule alphabet M) ∧
      ∀ p, 0 < (seed p).1 ∧ (decodeTable e (seed p)).IsHermitian ∧ ‖decodeTable e (seed p)‖ ≤ 1 / 2 := by
  let scale := physicalScale rule alphabet M
  refine ⟨seedCoordinates rule alphabet e M scale, (seedCoordinates_primrec rule alphabet e M scale).to_comp,
    funext (seedCoordinates_realizes rule alphabet e M), fun p => ?_⟩
  rw [seedCoordinates_realizes rule alphabet e M p]
  exact ⟨seedDenominator_pos C₀ scale p, scaledSeed_hermitian rule alphabet M scale p,
    scaledSeed_norm_bound rule alphabet M p⟩

end PlanarGap
