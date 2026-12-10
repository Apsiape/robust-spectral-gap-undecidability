import Mathlib.Data.List.ReduceOption
import RobustGap.Diag

/-!
# C2: the inseparability step of Theorem A (Section 9.2), conditional on Theorem 2.1

`inseparabilityVia_proof` proves `InseparabilityVia`: for any volume procedure, CONDITIONAL on
the three named hypotheses `SeedsTheorem` (Theorem 2.1), `InterpreterSpec` (the fixed interpreter
and its prime-exponent seed) and `EffectiveIndex` (effective strict membership of Section 9.1),
no Hermitian `V` with `‖V‖ < r` admits a decidable separator of `G(V)` and `𝓛(V)`. The real
perturbation `V` is never named by a program: the algorithm searches the covering net and the
contradiction is reached for every real `V` at once.

The argument is the paper's: a separator `S` gives the program `A_S(d, k, i)` which predicts the
vector `(S(p_ℓ, j))_ℓ` at every net point `D_j` of scale `N(d, k)`, takes the first binary string
`b` of length `k` that is not predicted, and halts on input `i` exactly when `b_i = 1`. Running
it on its own code `e` (universality of the interpreter) and the net point `D_{j*}` nearest the
true `V`, Theorem 2.1 forces `S(p_ℓ, j*) = b_ℓ` for every `ℓ`, so `b` is predicted after all.
The counting `#net ≤ α β^U < 2^{U²} = 2^k` (`growth`) guarantees that a string is missing.

`inseparabilityThmA_proof` instantiates the volume procedure at the paper's open-cube volume map
(equation (2.1)).
-/

open scoped Matrix.Norms.L2Operator

namespace RobustGap

section Program

variable (seed : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) (idx : ℕ → List (List (ℕ × ℕ)) → Option ℕ)
  (Sep : ℕ → Bool) (colIdx : ℕ → ℕ → ℕ) (K C A Dm : ℕ)

/-- The total test of the diagonal program on the input `⟨d, ⟨k, i⟩⟩`. -/
def diagTest (x : ℕ) : Bool :=
  diagBit seed idx Sep colIdx K C A Dm x.unpair.1 x.unpair.2.unpair.1 x.unpair.2.unpair.2

/-- The diagonal program: halts (with output `0`) exactly when the test bit is one. -/
def diagProg : ℕ →. ℕ := fun x =>
  Nat.rfind (fun _ => Part.some (diagTest seed idx Sep colIdx K C A Dm x) : ℕ →. Bool)

theorem diagTest_pair (d k i : ℕ) :
    diagTest seed idx Sep colIdx K C A Dm (Nat.pair d (Nat.pair k i)) =
      diagBit seed idx Sep colIdx K C A Dm d k i := by
  simp [diagTest, Nat.unpair_pair]

theorem rfind_const_dom (b : Bool) :
    (Nat.rfind (fun _ => Part.some b : ℕ →. Bool)).Dom ↔ b = true := by
  refine Nat.rfind_dom.trans ⟨?_, ?_⟩
  · rintro ⟨n, hn, -⟩
    exact (Part.mem_some_iff.mp hn).symm
  · intro h
    exact ⟨0, by rw [h]; exact Part.mem_some true, fun hm => absurd hm (Nat.not_lt_zero _)⟩

theorem diagProg_dom (x : ℕ) :
    (diagProg seed idx Sep colIdx K C A Dm x).Dom ↔ diagTest seed idx Sep colIdx K C A Dm x = true :=
  rfind_const_dom _

theorem diagProg_partrec
    (hseed : Primrec fun t : ℕ × ℕ × ℕ × ℕ × ℕ => seed t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2)
    (hidx : Computable₂ idx) (hSep : Computable Sep) (hcol : Computable₂ colIdx) :
    Nat.Partrec (diagProg seed idx Sep colIdx K C A Dm) := by
  have hdec : Computable fun x : ℕ => (x.unpair.1, x.unpair.2.unpair.1, x.unpair.2.unpair.2) :=
    ((Primrec.fst.comp Primrec.unpair).pair
      ((Primrec.fst.comp (Primrec.unpair.comp (Primrec.snd.comp Primrec.unpair))).pair
        (Primrec.snd.comp (Primrec.unpair.comp (Primrec.snd.comp Primrec.unpair))))).to_comp
  have htest : Computable (diagTest seed idx Sep colIdx K C A Dm) :=
    ((computable_diagBit seed idx Sep colIdx K C A Dm hseed hidx hSep hcol).comp hdec).of_eq
      fun _ => rfl
  have h1 : Computable₂ fun (x : ℕ) (_ : ℕ) => diagTest seed idx Sep colIdx K C A Dm x :=
    htest.comp Computable.fst
  have h2 : Partrec (diagProg seed idx Sep colIdx K C A Dm) :=
    (Partrec.rfind h1.partrec₂).of_eq fun _ => rfl
  exact Partrec.nat_iff.mp h2

end Program

section Seeds

/-- The prime-exponent seed is primitive recursive. -/
theorem primrec_seed_of_form (seed : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) (c : ℕ) (P : Fin 5 → ℕ)
    (hform : ∀ e U v w z, seed e U v w z = c * P 0 ^ e * P 1 ^ U * P 2 ^ v * P 3 ^ w * P 4 ^ z) :
    Primrec fun t : ℕ × ℕ × ℕ × ℕ × ℕ => seed t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2 := by
  have hp : ∀ (i : Fin 5) {f : ℕ × ℕ × ℕ × ℕ × ℕ → ℕ}, Primrec f → Primrec fun t => P i ^ f t :=
    fun i _ hf => primrec_pow.comp (Primrec.const (P i)) hf
  have h := Primrec.nat_mul.comp (Primrec.nat_mul.comp (Primrec.nat_mul.comp (Primrec.nat_mul.comp
    (Primrec.nat_mul.comp (Primrec.const c) (hp 0 Primrec.fst))
    (hp 1 (Primrec.fst.comp Primrec.snd)))
    (hp 2 (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))))
    (hp 3 (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))))
    (hp 4 (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))))
  exact h.of_eq fun t => (hform _ _ _ _ _).symm

/-- The seeds used at stage `k = U²` grow at most like `G H^U`. -/
theorem seed_bound (c : ℕ) (P : Fin 5 → ℕ) (hP : ∀ i, 0 < P i) (e U w z : ℕ) (hw : w ≤ U)
    (hz : z ≤ U) :
    c * P 0 ^ e * P 1 ^ U * P 2 ^ 0 * P 3 ^ w * P 4 ^ z ≤ (c * P 0 ^ e) * (P 1 * P 3 * P 4) ^ U := by
  have h3 : P 3 ^ w ≤ P 3 ^ U := Nat.pow_le_pow_right (hP 3) hw
  have h4 : P 4 ^ z ≤ P 4 ^ U := Nat.pow_le_pow_right (hP 4) hz
  rw [pow_zero, mul_one]
  calc c * P 0 ^ e * P 1 ^ U * P 3 ^ w * P 4 ^ z
      ≤ c * P 0 ^ e * P 1 ^ U * P 3 ^ U * P 4 ^ U :=
        Nat.mul_le_mul (Nat.mul_le_mul le_rfl h3) h4
    _ = (c * P 0 ^ e) * (P 1 * P 3 * P 4) ^ U := by ring

end Seeds

/-- **C2.** The inseparability step of Theorem A for any volume procedure, CONDITIONAL on
Theorem 2.1 (`SeedsTheorem`), `InterpreterSpec` and `EffectiveIndex`. -/
theorem inseparabilityVia_proof : InseparabilityVia := by
  intro q R d Dm ι _ _ Vol S e hS hI hE fam colIdx hcol hfam V hV hVr
  rintro ⟨Sep, hSepC, hSepG, hSepL⟩
  obtain ⟨-, -, hC, ⟨hr0, hr8, -⟩, -, -, -, hdich⟩ := hS
  obtain ⟨⟨c, P, hc, hPp, -, hform⟩, run, huniv, hrun⟩ := hI
  obtain ⟨idx, hidxC, hidx⟩ := hE
  have hPpos : ∀ i, 0 < P i := fun i => (hPp i).pos
  have hseed := primrec_seed_of_form S.seed c P hform
  have hr0' : (0 : ℝ) < S.r := by exact_mod_cast hr0
  have hr8' : (S.r : ℝ) < 1 / 8 := by
    have h := (Rat.cast_lt (K := ℝ)).mpr hr8
    push_cast at h
    linarith
  have hV1 : ‖V‖ < 1 := by linarith
  -- the scale constant `K`: mesh below every tolerance, and net points stay in the `2r` ball
  obtain ⟨K, hKdef⟩ : ∃ K : ℕ, K = ⌈(2 * Dm * Dm : ℝ) / S.r⌉₊ + 2 * Dm * Dm + 1 := ⟨_, rfl⟩
  have hK : 2 * Dm * Dm < K := by omega
  have hKr : (2 * Dm * Dm : ℝ) ≤ S.r * K := by
    have h1 : (2 * Dm * Dm : ℝ) / S.r ≤ K := by
      calc (2 * Dm * Dm : ℝ) / S.r ≤ ⌈(2 * Dm * Dm : ℝ) / S.r⌉₊ := Nat.le_ceil _
        _ ≤ K := by
          have : (0 : ℝ) ≤ 2 * Dm * Dm := by positivity
          rw [hKdef]; push_cast; linarith
    rw [div_le_iff₀ hr0'] at h1
    linarith
  -- the diagonal program and its code `e₀` (universality of the interpreter)
  obtain ⟨e₀, he₀⟩ := huniv _ (diagProg_partrec S.seed idx Sep colIdx K S.C S.A Dm hseed hidxC hSepC hcol)
  -- growth constants
  obtain ⟨G, hG⟩ : ∃ G, G = c * P 0 ^ e₀ := ⟨_, rfl⟩
  obtain ⟨H, hH⟩ : ∃ H, H = P 1 * P 3 * P 4 := ⟨_, rfl⟩
  have hGpos : 0 < G := by rw [hG]; exact Nat.mul_pos hc (pow_pos (hPpos 0) _)
  have hHpos : 0 < H := by rw [hH]; exact Nat.mul_pos (Nat.mul_pos (hPpos 1) (hPpos 3)) (hPpos 4)
  obtain ⟨X, hX⟩ : ∃ X, X = K * S.C * (2 * G) ^ S.A := ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y, Y = H ^ S.A := ⟨_, rfl⟩
  obtain ⟨α, hα⟩ : ∃ α, α = (3 * X) ^ (2 * Dm * Dm) := ⟨_, rfl⟩
  obtain ⟨β, hβ⟩ : ∃ β, β = Y ^ (2 * Dm * Dm) := ⟨_, rfl⟩
  obtain ⟨U, hU⟩ : ∃ U, U = α + β + 1 := ⟨_, rfl⟩
  obtain ⟨k, hk⟩ : ∃ k, k = U * U := ⟨_, rfl⟩
  have hU1 : 1 ≤ U := by omega
  have hsqrt : Nat.sqrt k = U := by rw [hk]; exact Nat.sqrt_eq U
  have hk2 : U ^ 2 + 0 = k := by rw [hk]; ring
  -- the seeds `p_ℓ = p(e₀, U, 0, ⌊ℓ/U⌋, ℓ mod U)`, `ℓ = 1, …, k`
  obtain ⟨ps, hps⟩ : ∃ ps, ps = seedList S.seed e₀ k := ⟨_, rfl⟩
  have hpslen : ps.length = k := by rw [hps, seedList, List.length_map, List.length_range]
  have hps_bound : ∀ p ∈ ps, 1 ≤ p ∧ p ≤ G * H ^ U := by
    intro p hp
    rw [hps, seedList, List.mem_map] at hp
    obtain ⟨ℓ, hℓ, rfl⟩ := hp
    rw [List.mem_range] at hℓ
    rw [hsqrt]
    have hsub : k - U * U = 0 := by rw [hk, Nat.sub_self]
    rw [hsub, hform]
    have hw : (ℓ + 1) / U ≤ U := Nat.div_le_of_le_mul (by rw [← hk]; omega)
    have hz : (ℓ + 1) % U ≤ U := (Nat.mod_lt _ hU1).le
    refine ⟨?_, ?_⟩
    · exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hc (pow_pos (hPpos 0) _))
        (pow_pos (hPpos 1) _)) (pow_pos (hPpos 2) _)) (pow_pos (hPpos 3) _)) (pow_pos (hPpos 4) _)
    · rw [hG, hH]; exact seed_bound c P hPpos e₀ U _ _ hw hz
  -- the net scale `N`
  obtain ⟨N, hNdef⟩ : ∃ N, N = meshScale K S.C S.A ps := ⟨_, rfl⟩
  have hM : listMax ps ≤ G * H ^ U := listMax_le fun p hp => (hps_bound p hp).2
  have hN1 : 1 ≤ N := by
    rw [hNdef, meshScale]
    exact Nat.mul_pos (Nat.mul_pos (by omega) hC) (pow_pos (by omega) _)
  have hKN : K ≤ N := by
    rw [hNdef, meshScale, mul_assoc]
    exact Nat.le_mul_of_pos_right K (Nat.mul_pos hC (pow_pos (by omega) _))
  have hNX : N ≤ X * Y ^ U := by
    rw [hNdef, meshScale, hX, hY]
    have h1 : 1 + listMax ps ≤ 2 * (G * H ^ U) := by
      have : 1 ≤ G * H ^ U := Nat.mul_pos hGpos (pow_pos hHpos _)
      omega
    calc K * S.C * (1 + listMax ps) ^ S.A ≤ K * S.C * (2 * (G * H ^ U)) ^ S.A :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h1 _)
      _ = K * S.C * (2 * G) ^ S.A * (H ^ S.A) ^ U := by ring
  -- the net count
  have hgrid : (gridRows Dm N).length ≤ α * β ^ U := by
    have hlen : (gridRows Dm N).length = (2 * N + 1) ^ (2 * Dm * Dm) := by
      rw [gridRows, length_allLists, length_allLists, length_pairsUpTo, pow_mul, pow_mul]
    rw [hlen, hα, hβ]
    have ht : 2 * N + 1 ≤ 3 * (X * Y ^ U) := by omega
    calc (2 * N + 1) ^ (2 * Dm * Dm) ≤ (3 * (X * Y ^ U)) ^ (2 * Dm * Dm) :=
          Nat.pow_le_pow_left ht _
      _ = (3 * X) ^ (2 * Dm * Dm) * (Y ^ (2 * Dm * Dm)) ^ U := by ring
  obtain ⟨J, hJ⟩ : ∃ J, J = netIdx idx Dm N := ⟨_, rfl⟩
  obtain ⟨vecs, hvecs⟩ : ∃ vecs, vecs = predicted Sep colIdx ps J := ⟨_, rfl⟩
  have hvlen : vecs.length < 2 ^ k := by
    have h1 : vecs.length ≤ (gridRows Dm N).length := by
      rw [hvecs, predicted, List.length_map, hJ, netIdx]
      exact (List.reduceOption_length_le _).trans (by simp)
    have h2 := growth α β
    rw [← hU] at h2
    rw [hk]
    exact lt_of_le_of_lt (h1.trans hgrid) h2
  -- the net point `D_{j*}` nearest the real perturbation `V`
  have hNpos : 0 < N := hN1
  have hNr : (0 : ℝ) < N := by exact_mod_cast hNpos
  obtain ⟨rows₀, hrows⟩ : ∃ rows, rows = netRows e V N := ⟨_, rfl⟩
  have hmesh : ‖ratTable e N rows₀ - V‖ ≤ (Dm : ℝ) * Dm * (2 / N) := by
    rw [hrows]; exact netRows_norm e V hV hV1 N hNpos
  have hmesh_r : (Dm : ℝ) * Dm * (2 / N) ≤ S.r := by
    have hKN' : (K : ℝ) ≤ N := by exact_mod_cast hKN
    rw [show (Dm : ℝ) * Dm * (2 / N) = 2 * Dm * Dm / N by ring, div_le_iff₀ hNr]
    have := mul_le_mul_of_nonneg_left hKN' hr0'.le
    linarith
  have hsmall : ‖ratTable e N rows₀‖ < 2 * (S.r : ℝ) := by
    calc ‖ratTable e N rows₀‖ = ‖(ratTable e N rows₀ - V) + V‖ := by rw [sub_add_cancel]
      _ ≤ ‖ratTable e N rows₀ - V‖ + ‖V‖ := norm_add_le _ _
      _ < 2 * S.r := by linarith
  obtain ⟨jstar, hjstar⟩ := (hidx N rows₀ hNpos).2 hsmall
  have hDj : S.D jstar = ratTable e N rows₀ := (hidx N rows₀ hNpos).1 jstar hjstar
  have hjJ : jstar ∈ J := by
    rw [hJ, netIdx, List.reduceOption_mem_iff, List.mem_map]
    exact ⟨rows₀, by rw [hrows, gridRows]; exact netRows_mem e V hV1 N hNpos, hjstar⟩
  have htol : ∀ p ∈ ps, ‖V - S.D jstar‖ < tol S.A S.C p := by
    intro p hp
    rw [norm_sub_rev, hDj]
    refine lt_of_le_of_lt hmesh ?_
    have hpM : p ≤ listMax ps := le_listMax hp
    have hCp : 0 < S.C * (1 + p) ^ S.A := Nat.mul_pos hC (pow_pos (by omega) _)
    have hnat : 2 * Dm * Dm * (S.C * (1 + p) ^ S.A) < N := by
      calc 2 * Dm * Dm * (S.C * (1 + p) ^ S.A) < K * (S.C * (1 + p) ^ S.A) :=
            Nat.mul_lt_mul_of_pos_right hK hCp
        _ ≤ K * (S.C * (1 + listMax ps) ^ S.A) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
        _ = N := by rw [hNdef, meshScale, mul_assoc]
    have hreal : (2 * Dm * Dm * (S.C * (1 + p) ^ S.A) : ℝ) < N := by exact_mod_cast hnat
    have hCp' : (0 : ℝ) < (S.C : ℝ) * (1 + (p : ℝ)) ^ S.A := by
      have : (0 : ℝ) < S.C := by exact_mod_cast hC
      exact mul_pos this (by positivity)
    unfold tol
    rw [show (Dm : ℝ) * Dm * (2 / N) = 2 * Dm * Dm / N by ring, div_lt_div_iff₀ hNr hCp']
    linarith
  -- the missing string `b`
  obtain ⟨b, hb, hblen, hbnot⟩ := missing_isSome k vecs hvlen
  have htestval : ∀ ℓ0 : ℕ, diagTest S.seed idx Sep colIdx K S.C S.A Dm
      (Nat.pair e₀ (Nat.pair k (ℓ0 + 1))) = b.getD ℓ0 false := by
    intro ℓ0
    rw [diagTest_pair, diagBit, ← hps, ← hNdef, ← hJ, ← hvecs, hb]
    simp
  -- Theorem 2.1 at `(p_ℓ, j*)` forces the predicted bit to equal `b_ℓ`
  have hbit : ∀ (ℓ0 : ℕ) (hℓ : ℓ0 < ps.length), Sep (colIdx ps[ℓ0] jstar) = b.getD ℓ0 false := by
    intro ℓ0 hℓ
    have hpmem : ps[ℓ0] ∈ ps := List.getElem_mem hℓ
    have hpe : ps[ℓ0] = S.seed e₀ U 0 ((ℓ0 + 1) / U) ((ℓ0 + 1) % U) := by
      subst hps
      simp only [seedList, List.getElem_map, List.getElem_range, hsqrt]
      rw [hk, Nat.sub_self]
    obtain ⟨p, hpdef⟩ : ∃ p, ps[ℓ0] = p := ⟨_, rfl⟩
    rw [hpdef] at hpmem hpe ⊢
    have hp1 : 1 ≤ p := (hps_bound p hpmem).1
    have hd := hdich p jstar V hp1 hV hVr (htol p hpmem)
    have hsep : Sep (colIdx p jstar) = true ↔ S.halts p := by
      constructor
      · intro hSt
        by_contra hn
        have hgl : colIdx p jstar ∈ gaplessSetVia Vol fam V := by
          show Gapless (fun L => Vol L (fam (colIdx p jstar) + V))
          rw [hfam p jstar hp1]; exact hd.2 hn
        exact Bool.false_ne_true ((hSepL _ hgl).symm.trans hSt)
      · intro hh
        apply hSepG
        show Gapped (fun L => Vol L (fam (colIdx p jstar) + V))
        rw [hfam p jstar hp1]; exact hd.1 hh
    have hhalt : S.halts p ↔ (run e₀ (Nat.pair e₀ (Nat.pair k (ℓ0 + 1)))).Dom := by
      rw [hpe, hrun e₀ U 0 _ _ hU1, Nat.div_add_mod', hk2]
    have hdom := (he₀ (Nat.pair e₀ (Nat.pair k (ℓ0 + 1)))).trans
      (diagProg_dom S.seed idx Sep colIdx K S.C S.A Dm _)
    rw [htestval ℓ0] at hdom
    exact Bool.eq_iff_iff.mpr (hsep.trans (hhalt.trans hdom))
  have hbeq : (ps.map fun p => Sep (colIdx p jstar)) = b := by
    apply List.ext_getElem
    · rw [List.length_map, hpslen, hblen]
    · intro ℓ0 h1 h2
      have hℓ : ℓ0 < ps.length := by simpa using h1
      rw [List.getElem_map]
      refine (hbit ℓ0 hℓ).trans ?_
      simp [List.getElem?_eq_getElem h2]
  have hrowmem : (ps.map fun p => Sep (colIdx p jstar)) ∈ vecs := by
    rw [hvecs, predicted]
    exact List.mem_map_of_mem hjJ
  rw [hbeq] at hrowmem
  exact hbnot hrowmem

/-- **C2, headline.** The inseparability step of Theorem A on open three-dimensional cubes (the
volume map of equation (2.1)), CONDITIONAL on Theorem 2.1, `InterpreterSpec` and
`EffectiveIndex`. -/
theorem inseparabilityThmA_proof : InseparabilityThmA := by
  intro q R Dm S e hS hI hE fam colIdx hcol hfam V hV hVr
  exact inseparabilityVia_proof q R 3 Dm (fun L => Cfg q 3 L) (fun L h => volumeHam q R 3 L h) S e
    hS hI hE fam colIdx hcol hfam V hV hVr

end RobustGap
