import Mathlib.NumberTheory.PrimeCounting
import RobustGap.TwoCounter
import RobustGap.Universal
import RobustGap.C3a

/-!
# C3b: the seed, `InterpreterRuns` for the paper's machine, and Theorem A

* `paperSeedPrime_proof`: `p(e,U,v,w,z) = 2^e 3^U 5^v 7^w 11^z` is a prime-exponent seed, and it is
  the Gödel code of the seed registers (`paperSeed_eq_godelCode`).
* `paperCore_spec`: the fixed universal core exists (`RegisterUniversal`, applied to the
  partial recursive function `(e,k,i) ↦ eval e (e,k,i)`), so `paperCore` is one.
* `paperInterpreterRuns_proof : InterpreterRuns paperHalts paperSeed`: the paper's two-counter
  machine started at `(p(e,U,v,w,z), 0)` accepts iff the interpreter halts on the seed registers
  (`TwoCounterSimulates`), iff the core halts on `(e, U²+v, wU+z)` (`PreludeComputesKI`), iff code
  `e` halts on `(e, U²+v, wU+z)`.
* `inseparabilityThmA''_proof`: Theorem A's inseparability step with the paper's list, seed and
  machine pinned, CONDITIONAL only on Theorem 2.1 (`SeedsTheorem`).
* `seedsInterfaceSatisfiable''_proof`: the new hypothesis set is jointly satisfiable.
-/

open scoped Matrix.Norms.L2Operator
open StateTransition

namespace RobustGap

/-! ## Register primes and the seed -/

theorem regPrime_prime (i : ℕ) : (regPrime i).Prime := Nat.prime_nth_prime i

theorem regPrime_strictMono : StrictMono regPrime := Nat.nth_strictMono Nat.infinite_setOfPred_prime

/-- **`PaperSeedPrime`.** The seed is a prime-exponent seed. -/
theorem paperSeedPrime_proof : PaperSeedPrime := by
  refine ⟨1, ![2, 3, 5, 7, 11], one_pos, ?_, ?_, fun e U v w z => ?_⟩
  · intro i; fin_cases i <;> norm_num
  · intro i j h; fin_cases i <;> fin_cases j <;> simp_all
  · simp [paperSeed]

/-- The seed is the Gödel code of the seed registers (clock exponent zero), for any number
`K ≥ 5` of encoded registers. -/
theorem paperSeed_eq_godelCode {K : ℕ} (hK : 5 ≤ K) (e U v w z : ℕ) :
    godelCode regPrime K (seedRegs e U v w z) = paperSeed e U v w z := by
  unfold godelCode
  rw [← Finset.prod_subset (Finset.range_subset_range.2 hK) (fun i _ hi5 => by
    have hi : 5 ≤ i := by simpa using hi5
    simp [seedRegs, show i ≠ 0 by omega, show i ≠ 1 by omega, show i ≠ 2 by omega,
      show i ≠ 3 by omega, show i ≠ 4 by omega])]
  simp [Finset.prod_range_succ, seedRegs, regPrime, Nat.nth_prime_zero_eq_two,
    Nat.nth_prime_one_eq_three, Nat.nth_prime_two_eq_five, Nat.nth_prime_three_eq_seven,
    Nat.nth_prime_four_eq_eleven, paperSeed]

/-! ## The interpreter -/

theorem regBound_append (A B : RegProg) : regBound (A ++ B) = max (regBound A) (regBound B) := by
  induction A with
  | nil => simp [regBound]
  | cons a A ih =>
    simp only [List.cons_append, regBound, List.foldr_cons] at ih ⊢
    rw [ih, max_assoc]

theorem regBound_map_mapLabel (f : ℕ → ℕ) (P : RegProg) :
    regBound (P.map (RegInstr.mapLabel f)) = regBound P := by
  induction P with
  | nil => rfl
  | cons a P ih =>
    simp only [List.map_cons, regBound, List.foldr_cons] at ih ⊢
    rw [ih]
    cases a <;> rfl

theorem regBound_seqP (P Q : RegProg) : regBound (seqP P Q) = max (regBound P) (regBound Q) := by
  rw [seqP, regBound_append, place, place, regBound_map_mapLabel, regBound_map_mapLabel]

theorem regBound_kiPrelude : regBound kiPrelude = 7 := by decide

theorem five_le_regBound_paperInterp : 5 ≤ regBound paperInterp := by
  rw [paperInterp, regBound_seqP, regBound_kiPrelude]
  omega

/-- The function the core must run: code `e` on the triple `(e, k, i)`. -/
theorem univ3_partrec : Nat.Partrec' (fun v : List.Vector ℕ 3 =>
    univRun (v.get 0) (Nat.pair (v.get 0) (Nat.pair (v.get 1) (v.get 2)))) := by
  apply Nat.Partrec'.part_iff.2
  have h0 : Computable fun v : List.Vector ℕ 3 => v.get 0 :=
    Computable.vector_get.comp Computable.id (Computable.const 0)
  have h1 : Computable fun v : List.Vector ℕ 3 => v.get 1 :=
    Computable.vector_get.comp Computable.id (Computable.const 1)
  have h2 : Computable fun v : List.Vector ℕ 3 => v.get 2 :=
    Computable.vector_get.comp Computable.id (Computable.const 2)
  have hp : Computable fun v : List.Vector ℕ 3 => Nat.pair (v.get 0) (Nat.pair (v.get 1) (v.get 2)) :=
    Primrec₂.natPair.to_comp.comp h0 (Primrec₂.natPair.to_comp.comp h1 h2)
  exact Nat.Partrec.Code.eval_part.comp ((Computable.ofNat Nat.Partrec.Code).comp h0) hp

/-- The fixed universal core exists, so `paperCore` (the chosen one) is a universal core. -/
theorem paperCore_spec : IsUniversalCore paperCore := by
  apply Classical.epsilon_spec
  obtain ⟨P, hP⟩ := registerUniversal_proof 3 _ univ3_partrec
  refine ⟨P, fun e k i => ?_⟩
  have h := hP ⟨[e, k, i], rfl⟩
  have hregs : vecRegs (⟨[e, k, i], rfl⟩ : List.Vector ℕ 3) = regs3 e k i := by
    funext j
    rcases j with _ | _ | _ | j
    · rfl
    · rfl
    · rfl
    · simp [vecRegs, regs3]
  rw [hregs] at h
  exact h

/-- The paper's interpreter halts on the seed registers iff code `e` halts on `(e, U²+v, wU+z)`. -/
theorem paperInterp_halts (e U v w z : ℕ) :
    RegHalts paperInterp (seedRegs e U v w z) ↔
      (univRun e (Nat.pair e (Nat.pair (U ^ 2 + v) (w * U + z)))).Dom := by
  rw [regHalts_iff_sem, paperInterp, sem_seqP, sem_kiPrelude, Part.bind_some, ← regHalts_iff_sem]
  exact paperCore_spec e (U ^ 2 + v) (w * U + z)

/-- **`InterpreterRuns` for the paper's machine.** -/
theorem paperInterpreterRuns_proof : PaperInterpreterRuns := by
  refine ⟨univRun, fun f hf => ?_, fun e U v w z _ => ?_⟩
  · obtain ⟨c, hc⟩ := Nat.Partrec.Code.exists_code.mp hf
    refine ⟨Encodable.encode c, fun x => ?_⟩
    simp only [univRun, Denumerable.ofNat_encode, hc]
  · have hsim := twoCounterSimulates_proof paperInterp regPrime paperClock
      (fun i _ => regPrime_prime i) (fun i _ j _ h => regPrime_strictMono.injective h)
      (regPrime_prime _) (fun i hi => regPrime_strictMono hi) (seedRegs e U v w z)
    rw [paperSeed_eq_godelCode five_le_regBound_paperInterp] at hsim
    show CMAccepts (godelProg paperInterp regPrime paperClock) (gotoRole paperInterp 0)
      (paperSeed e U v w z) 0 ↔ _
    rw [← hsim]
    exact paperInterp_halts e U v w z

/-! ## Theorem A with the paper's machine -/

/-- **C3b, headline.** The inseparability step of Theorem A on open three-dimensional cubes, with
the paper's list, seed and machine: CONDITIONAL only on Theorem 2.1. -/
theorem inseparabilityThmA''_proof : InseparabilityThmA'' := by
  intro q R Dm S e hD hseed hhalts hS fam colIdx hcol hfam V hV hVr
  have hI : InterpreterSpec S := by
    unfold InterpreterSpec
    rw [hseed, hhalts]
    exact ⟨paperSeedPrime_proof, paperInterpreterRuns_proof⟩
  exact inseparabilityThmA'_proof q R Dm S e hD hS hI fam colIdx hcol hfam V hV hVr

/-! ## Non-vacuity of the new hypothesis set -/

namespace Witness

noncomputable section

/-- Tables within `δ_p` of a seed table `T_p` whose seed `p` satisfies `H`. -/
def wGoodH (H : ℕ → Prop) (A : WT) : Prop := ∃ p, 1 ≤ p ∧ H p ∧ ‖A - wT p‖ < tol 2 8 p

open Classical in
/-- The witness volume procedure for the halting predicate `H`. -/
def wVolH (H : ℕ → Prop) (L : ℕ) (A : WT) : Matrix (Fin (L + 2)) (Fin (L + 2)) ℂ :=
  if wGoodH H A then gapM L else glessM L

/-- The witness seed data with the paper's list, seed and machine. -/
def wS'' : SeedData 1 1 3 where
  lam := 1
  A := 2
  C := 8
  r := 1 / 16
  T := wT
  D := paperList we (1 / 16)
  seed := paperSeed
  halts := paperHalts

theorem wcol_sub'' (p j : ℕ) (V : WT) : wS''.col p j + V - wT p = V - wS''.D j := by
  simp only [SeedData.col, wS'', Rat.cast_one, one_smul]
  abel

theorem wSeedsTheorem'' : SeedsTheorem (wVolH paperHalts) wS'' := by
  obtain ⟨hmem, hsurj⟩ :=
    paperListClauses_proof 1 1 3 1 we (1 / 16) (by norm_num) (by norm_num)
  unfold SeedsTheorem
  refine ⟨by norm_num [wS''], by norm_num [wS''], by norm_num [wS''],
    ⟨by norm_num [wS''], by norm_num [wS''], 1, 4, by norm_num [wS'']⟩, ?_, hmem, hsurj, ?_⟩
  · intro p hp
    refine ⟨wscal_herm _, ?_⟩
    simp only [wS'', Rat.cast_one, one_smul, wT, norm_wscal]
    have : (1 : ℝ) ≤ p := by exact_mod_cast hp
    rw [abs_of_pos (by positivity), div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  · intro p j V hp _ _ hVD
    have hA : ‖wS''.col p j + V - wT p‖ < tol 2 8 p := by rw [wcol_sub'']; exact hVD
    constructor
    · intro hh
      have hg : wGoodH paperHalts (wS''.col p j + V) := ⟨p, hp, hh, hA⟩
      have : (fun L => wVolH paperHalts L (wS''.col p j + V)) = gapM :=
        funext fun L => by simp [wVolH, hg]
      rw [this]; exact gapM_gapped
    · intro hh
      have hg : ¬ wGoodH paperHalts (wS''.col p j + V) := by
        rintro ⟨p', hp', hh', hA'⟩
        have hne : p ≠ p' := fun h => hh (h ▸ hh')
        have htri : ‖wT p - wT p'‖ < tol 2 8 p + tol 2 8 p' := by
          calc ‖wT p - wT p'‖ = ‖(wS''.col p j + V - wT p') - (wS''.col p j + V - wT p)‖ := by
                congr 1; abel
            _ ≤ ‖wS''.col p j + V - wT p'‖ + ‖wS''.col p j + V - wT p‖ := norm_sub_le _ _
            _ < tol 2 8 p' + tol 2 8 p := add_lt_add hA' hA
            _ = tol 2 8 p + tol 2 8 p' := add_comm _ _
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact absurd (wT_sep hp hlt) (not_le.mpr htri)
        · have h := wT_sep hp' hgt
          rw [norm_sub_rev, add_comm] at h
          exact absurd h (not_le.mpr htri)
      have : (fun L => wVolH paperHalts L (wS''.col p j + V)) = glessM :=
        funext fun L => by simp [wVolH, hg]
      rw [this]; exact glessM_gapless

end

end Witness

open Witness in
/-- **Non-vacuity.** The paper's list, seed and machine, Theorem 2.1 for them (explicit volume
procedure), and the family/pairing hypotheses hold at once. -/
theorem seedsInterfaceSatisfiable''_proof : SeedsInterfaceSatisfiable'' := by
  unfold SeedsInterfaceSatisfiable''
  exact ⟨1, 1, 1, wVolH paperHalts, wS'', we, fun n => wS''.col n.unpair.1 n.unpair.2, Nat.pair,
    rfl, rfl, rfl, wSeedsTheorem'', Primrec₂.natPair.to_comp, fun p j _ => by simp⟩

end RobustGap
