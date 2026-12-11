import LocalField.StationPrinter
import LocalField.StationResidues

namespace LocalField

private theorem quotient_batch {a d n : ℕ} (hd : 0 < d) :
    (a * d ^ (n + 1)) / d = a * d ^ n := by
  rw [pow_succ, ← Nat.mul_assoc, Nat.mul_div_cancel _ hd]

private theorem exchange_bound {a d e n : ℕ} :
    a * e * d ^ n ≤ max (a * d ^ (n + 1)) (a * e ^ (n + 1)) := by
  rcases le_total e d with h | h
  · apply le_trans _ (le_max_left _ _)
    calc
      a * e * d ^ n = a * d ^ n * e := by ac_rfl
      _ ≤ a * d ^ n * d := Nat.mul_le_mul_left _ h
      _ = a * d ^ (n + 1) := by rw [pow_succ, Nat.mul_assoc]
  · apply le_trans _ (le_max_right _ _)
    calc
      a * e * d ^ n ≤ a * e * e ^ n :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h _)
      _ = a * e ^ (n + 1) := by rw [pow_succ]; ac_rfl

/-- A DIV loop whose positive branch returns to its own entry strips exactly the given
prime power. The remaining factor and all intermediate values fit whenever the input fits. -/
private theorem strip_walk {σ : Type} {step : σ → Option σ} (M d : ℕ)
    (entry finish : ℕ → σ) (hd : 0 < d)
    (positive : ∀ x, 0 < x → x ≤ M → d ∣ x → UnitReaches step (entry x) (entry (x / d)))
    (negative : ∀ x, 0 < x → x ≤ M → ¬ d ∣ x → UnitReaches step (entry x) (finish x))
    (u n : ℕ) (hu : 0 < u) (hnd : ¬ d ∣ u) (hM : u * d ^ n ≤ M) :
    UnitReaches step (entry (u * d ^ n)) (finish u) := by
  induction n with
  | zero => simpa using negative u hu (by simpa using hM) hnd
  | succ n ih =>
    have hh : 0 < u * d ^ (n + 1) := Nat.mul_pos hu (pow_pos hd _)
    have hv : d ∣ u * d ^ (n + 1) := ⟨u * d ^ n, by rw [pow_succ]; ac_rfl⟩
    have hw := positive _ hh hM hv
    rw [quotient_batch hd] at hw
    have hle := Nat.div_le_self (u * d ^ (n + 1)) d
    rw [quotient_batch hd] at hle
    exact hw.trans (ih (hle.trans hM))

/-- One prime exchange has an endpoint bound. Each returning cycle removes one old factor
and inserts a factor coprime to the old prime. -/
private theorem exchange_walk {σ : Type} {step : σ → Option σ} (M d e : ℕ)
    (entry multiply finish : ℕ → σ) (hd : d.Prime) (he : 0 < e) (hde : ¬ d ∣ e)
    (positive : ∀ x, 0 < x → x ≤ M → d ∣ x → UnitReaches step (entry x) (multiply (x / d)))
    (negative : ∀ x, 0 < x → x ≤ M → ¬ d ∣ x → UnitReaches step (entry x) (finish x))
    (scale : ∀ x, 0 < x → x ≤ M → x * e ≤ M → UnitReaches step (multiply x) (entry (x * e)))
    (u n : ℕ) (hu : 0 < u) (hnd : ¬ d ∣ u)
    (hA : u * d ^ n ≤ M) (hB : u * e ^ n ≤ M) :
    UnitReaches step (entry (u * d ^ n)) (finish (u * e ^ n)) := by
  induction n generalizing u with
  | zero => simpa using negative u hu (by simpa using hA) hnd
  | succ n ih =>
    have hh : 0 < u * d ^ (n + 1) := Nat.mul_pos hu (pow_pos hd.pos _)
    have hv : d ∣ u * d ^ (n + 1) := ⟨u * d ^ n, by rw [pow_succ]; ac_rfl⟩
    have hw := positive _ hh hA hv
    rw [quotient_batch hd.pos] at hw
    have hle := Nat.div_le_self (u * d ^ (n + 1)) d
    rw [quotient_batch hd.pos] at hle
    have hi : u * e * d ^ n ≤ M := exchange_bound.trans (max_le hA hB)
    have hs := scale (u * d ^ n) (Nat.mul_pos hu (pow_pos hd.pos _)) (hle.trans hA)
      (by simpa [Nat.mul_right_comm] using hi)
    have hnd' : ¬ d ∣ u * e := fun h => (hd.dvd_mul.mp h).elim hnd hde
    have hj : u * e * e ^ n ≤ M := by
      rw [Nat.mul_right_comm, Nat.mul_assoc, ← pow_succ]
      exact hB
    have hr := ih (u * e) (Nat.mul_pos hu he) hnd' hi hj
    rw [Nat.mul_right_comm u e (d ^ n), Nat.mul_right_comm u e (e ^ n),
      Nat.mul_assoc u (e ^ n) e, ← pow_succ] at hr
    exact hw.trans (hs.trans hr)

end LocalField
namespace LocalField


def cleanupProduct (primes : List ℕ) (exponents : ℕ → ℕ) : ℕ :=
  (primes.map fun p => p ^ exponents p).prod

def stripRows : ℕ → List ℕ → List JobMacro
  | _, [] => []
  | address, p :: primes => .div p address (address + 1) :: stripRows (address + 1) primes

def exchangeRows (address d e finish : ℕ) : List JobMacro :=
  [.div d (address + 1) finish, .mul e address]

def postRows (address : ℕ) (variant : Fin 3) : List JobMacro :=
  match variant.val with
  | 0 => [.id (address + 1)]
  | 1 => [.down (address + 1)] ++ exchangeRows (address + 1) 5 7 (address + 3) ++
      exchangeRows (address + 3) 7 10 (address + 5)
  | _ => [.down (address + 1), .down (address + 2)] ++
      exchangeRows (address + 2) 7 5 (address + 4) ++
      exchangeRows (address + 4) 5 14 (address + 6)

/-- The final address just beyond the program stands for the physical Y drain at b=0. -/
def jobCleanup (address : ℕ) (variant : Fin 3) : List JobMacro :=
  let scale := address + cleanupPrimes.length
  let factor := if variant.val = 0 then 2 else 1
  stripRows address cleanupPrimes ++ exchangeRows scale 19 factor (scale + 2) ++
    postRows (scale + 2) variant

def fullStationJob (variant : Fin 3) : List JobMacro :=
  let interp := jobPrefix printerROM.toList
  interp ++ jobCleanup interp.length variant

theorem stripRows_length (address : ℕ) (ps : List ℕ) :
    (stripRows address ps).length = ps.length := by
  induction ps generalizing address with
  | nil => rfl
  | cons p ps ih => simp [stripRows, ih]

theorem stripRows_get (address : ℕ) {ps : List ℕ} {i p : ℕ} (h : ps[i]? = some p) :
    (stripRows address ps)[i]? = some (.div p (address + i) (address + i + 1)) := by
  induction ps generalizing address i with
  | nil => simp at h
  | cons q qs ih =>
    cases i with
    | zero => simp_all [stripRows]
    | succ i =>
      simp only [List.getElem?_cons_succ] at h
      simpa only [stripRows, List.getElem?_cons_succ, Nat.add_right_comm address 1 i,
        ← Nat.add_assoc] using ih (address + 1) h

theorem concat_get {interp block suffix : List JobMacro} {i : ℕ} {row : JobMacro}
    (h : block[i]? = some row) : (interp ++ block ++ suffix)[interp.length + i]? = some row := by
  have hi := (List.getElem?_eq_some_iff.mp h).1
  rw [List.getElem?_append_left (by simpa using hi), List.getElem?_append_right (by omega)]
  simpa using h

private theorem jobDown_walk {code : List JobMacro} {pc next M a : ℕ}
    (h : code[pc]? = some (.down next)) (ha : 0 < a) :
    UnitReaches (jobUnitStep code M) (jobUnitEntry pc a) (jobUnitEntry next (a - 1)) :=
  .single (by simp [jobUnitStep, jobUnitEntry, h, Nat.ne_of_gt ha])

private theorem jobId_walk {code : List JobMacro} {pc next M a : ℕ}
    (h : code[pc]? = some (.id next)) :
    UnitReaches (jobUnitStep code M) (jobUnitEntry pc a) (jobUnitEntry next a) :=
  .single (by simp [jobUnitStep, jobUnitEntry, h])

private theorem cleanup_exchange {code : List JobMacro} {M pc d e finish u n : ℕ}
    (hDiv : code[pc]? = some (.div d (pc + 1) finish))
    (hMul : code[pc + 1]? = some (.mul e pc)) (hd : d.Prime) (he : 0 < e) (hde : ¬ d ∣ e)
    (hu : 0 < u) (hnd : ¬ d ∣ u) (hA : u * d ^ n ≤ M) (hB : u * e ^ n ≤ M) :
    UnitReaches (jobUnitStep code M) (jobUnitEntry pc (u * d ^ n))
      (jobUnitEntry finish (u * e ^ n)) := by
  apply exchange_walk M d e (jobUnitEntry pc) (jobUnitEntry (pc + 1)) (jobUnitEntry finish)
    hd he hde _ _ _ u n hu hnd hA hB
  · intro x hx hM h
    simpa only [ite_eq_left h] using jobDiv_walk hDiv hd.pos hx hM
  · intro x hx hM h
    simpa only [ite_eq_right h] using jobDiv_walk hDiv hd.pos hx hM
  · intro x hx hM h
    simpa only [ite_eq_left h] using jobMul_walk hMul he hx hM

private theorem cleanupProduct_pos {ps : List ℕ} {e : ℕ → ℕ}
    (h : ∀ p ∈ ps, 0 < p) : 0 < cleanupProduct ps e := by
  induction ps with
  | nil => exact Nat.one_pos
  | cons p ps ih =>
    exact Nat.mul_pos (pow_pos (h p (by simp)) _)
      (ih fun q hq => h q (List.mem_cons_of_mem _ hq))

private theorem prime_not_dvd_cleanupProduct {p : ℕ} {ps : List ℕ} {e : ℕ → ℕ}
    (hp : p.Prime) (primes : ∀ q ∈ ps, q.Prime) (hn : p ∉ ps) :
    ¬ p ∣ cleanupProduct ps e := by
  induction ps with
  | nil => exact hp.not_dvd_one
  | cons q qs ih =>
    intro h
    change p ∣ q ^ e q * cleanupProduct qs e at h
    rcases hp.dvd_mul.mp h with h | h
    · have hpq : p = q := (Nat.prime_dvd_prime_iff_eq hp (primes q (by simp))).mp
        (hp.dvd_of_dvd_pow h)
      exact hn (List.mem_cons.mpr (Or.inl hpq))
    · exact ih (fun r hr => primes r (List.mem_cons_of_mem _ hr))
        (fun h => hn (List.mem_cons_of_mem _ h)) h

private theorem stripAll_walk {code : List JobMacro} {M : ℕ} (ps : List ℕ) (pc u : ℕ)
    (e : ℕ → ℕ) (hp : ps.Nodup) (hprime : ∀ p ∈ ps, p.Prime)
    (lookup : ∀ i p, ps[i]? = some p → code[pc + i]? = some (.div p (pc + i) (pc + i + 1)))
    (hu : 0 < u) (hcop : ∀ p ∈ ps, ¬ p ∣ u) (hM : u * cleanupProduct ps e ≤ M) :
    UnitReaches (jobUnitStep code M) (jobUnitEntry pc (u * cleanupProduct ps e))
      (jobUnitEntry (pc + ps.length) u) := by
  induction ps generalizing pc with
  | nil => simp [cleanupProduct]; exact .refl
  | cons p ps ih =>
    have hp' : p.Prime := hprime p (by simp)
    have hs : ∀ q ∈ ps, q.Prime := fun q h => hprime q (List.mem_cons_of_mem _ h)
    obtain ⟨hn, hp⟩ := List.nodup_cons.mp hp
    have hDiv : code[pc]? = some (.div p pc (pc+1)) := by
      simpa using lookup 0 p rfl
    let v := u * cleanupProduct ps e
    have hv : 0 < v := Nat.mul_pos hu (cleanupProduct_pos fun q hq => (hs q hq).pos)
    have hvnd : ¬ p ∣ v := fun h => (hp'.dvd_mul.mp h).elim (hcop p (by simp))
      (prime_not_dvd_cleanupProduct hp' hs hn)
    have he : u * cleanupProduct (p :: ps) e = v * p ^ e p := by
      change u * (p ^ e p * cleanupProduct ps e) = _
      dsimp only [v]
      ac_rfl
    rw [he] at hM ⊢
    have hstrip := strip_walk M p (jobUnitEntry pc) (jobUnitEntry (pc + 1)) hp'.pos
      (fun x hx hm hh => by simpa only [ite_eq_left hh] using jobDiv_walk hDiv hp'.pos hx hm)
      (fun x hx hm hh => by simpa only [ite_eq_right hh] using jobDiv_walk hDiv hp'.pos hx hm)
      v (e p) hv hvnd hM
    refine hstrip.trans ?_
    have hvM := (Nat.le_mul_of_pos_right v (pow_pos hp'.pos (e p))).trans hM
    have hend : pc + (p :: ps).length = pc + 1 + ps.length := by simp; omega
    rw [hend]
    apply ih (pc + 1) hp hs _ (fun q hq => hcop q (List.mem_cons_of_mem _ hq)) hvM
    intro i q hq
    simpa [Nat.add_assoc, Nat.add_comm i 1] using lookup (i + 1) q hq

set_option maxRecDepth 5000 in
theorem cleanupPrimes_prime : ∀ p ∈ cleanupPrimes, p.Prime := by
  have h : cleanupPrimes.all (fun p => decide p.Prime) = true := by decide
  exact fun p hp => of_decide_eq_true (List.all_eq_true.mp h p hp)

private theorem cleanupPrimes_distinct : cleanupPrimes.Nodup := by decide

private theorem cleanupPrimes_keep : ∀ p ∈ cleanupPrimes, p ≠ 2 ∧ p ≠ 19 := by
  have h : cleanupPrimes.all (fun p => decide (p ≠ 2 ∧ p ≠ 19)) = true := by decide
  exact fun p hp => of_decide_eq_true (List.all_eq_true.mp h p hp)

private theorem stripWork_walk (interp : List JobMacro) (variant : Fin 3) (M T ell : ℕ)
    (e : ℕ → ℕ) (hM : (2^T * 19^ell) * cleanupProduct cleanupPrimes e ≤ M) :
    UnitReaches (jobUnitStep (interp ++ jobCleanup interp.length variant) M)
      (jobUnitEntry interp.length ((2^T * 19^ell) * cleanupProduct cleanupPrimes e))
      (jobUnitEntry (interp.length + cleanupPrimes.length) (2^T * 19^ell)) := by
  apply stripAll_walk cleanupPrimes interp.length (2^T * 19^ell) e cleanupPrimes_distinct
    cleanupPrimes_prime _ (by positivity) _ hM
  · intro i p hp
    have h := concat_get (interp := interp) (suffix := exchangeRows
      (interp.length + cleanupPrimes.length) 19 (if variant.val = 0 then 2 else 1)
      (interp.length + cleanupPrimes.length + 2) ++
        postRows (interp.length + cleanupPrimes.length + 2) variant)
      (stripRows_get interp.length hp)
    simpa [jobCleanup, List.append_assoc] using h
  · intro p hp h
    have hp' := cleanupPrimes_prime p hp
    have hk := cleanupPrimes_keep p hp
    rcases hp'.dvd_mul.mp h with h | h
    · exact hk.1 ((Nat.prime_dvd_prime_iff_eq hp' Nat.prime_two).mp (hp'.dvd_of_dvd_pow h))
    · exact hk.2 ((Nat.prime_dvd_prime_iff_eq hp' (by decide : Nat.Prime 19)).mp (hp'.dvd_of_dvd_pow h))

private def projectionBase (variant : Fin 3) : ℕ :=
  if variant.val = 1 then 5 else 7

private def projectionSpare (variant : Fin 3) : ℕ :=
  if variant.val = 1 then 7 else 5

/-- The arithmetic input to the projected tail. For the shifted jobs the two conditions
describe the exact old valuation and absence of the spare factor in the paper's projection. -/
def ProjectionReady (variant : Fin 3) (T ell : ℕ) : Prop :=
  variant.val = 0 ∨ ∃ u, 0 < u ∧
    2 ^ T - variant.val = u * projectionBase variant ^ ell ∧
    ¬ projectionBase variant ∣ u ∧ ¬ projectionSpare variant ∣ u

def cleanupAddress (interp : List JobMacro) : ℕ :=
  interp.length + cleanupPrimes.length

def exitFactor (variant : Fin 3) : ℕ := if variant.val = 0 then 2 else 1

theorem afterStrip_get (interp : List JobMacro) (variant : Fin 3)
    {i : ℕ} {row : JobMacro}
    (h : (exchangeRows (cleanupAddress interp) 19 (exitFactor variant) (cleanupAddress interp + 2) ++
      postRows (cleanupAddress interp + 2) variant)[i]? = some row) :
    (interp ++ jobCleanup interp.length variant)[cleanupAddress interp + i]? = some row := by
  have hget := concat_get (interp := interp ++ stripRows interp.length cleanupPrimes)
    (suffix := []) h
  simpa [jobCleanup, cleanupAddress, exitFactor, List.append_assoc, stripRows_length] using hget

theorem afterScale_get (interp : List JobMacro) (variant : Fin 3)
    {i : ℕ} {row : JobMacro}
    (h : (postRows (cleanupAddress interp + 2) variant)[i]? = some row) :
    (interp ++ jobCleanup interp.length variant)[cleanupAddress interp + 2 + i]? = some row := by
  rw [Nat.add_assoc]
  apply afterStrip_get (i := 2 + i) interp variant
  rw [List.getElem?_append_right (by simp [exchangeRows])]
  simpa [exchangeRows] using h

theorem jobFinalAddress (interp : List JobMacro) (variant : Fin 3) :
    (interp ++ jobCleanup interp.length variant).length =
      cleanupAddress interp + 2 + (postRows (cleanupAddress interp + 2) variant).length := by
  simp [jobCleanup, cleanupAddress, exchangeRows, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm,
    stripRows_length] <;> omega

private theorem cleanup_scale (interp : List JobMacro) (variant : Fin 3) (M T ell : ℕ)
    (hM : 2 ^ T * 19 ^ ell ≤ M) :
    UnitReaches (jobUnitStep (interp ++ jobCleanup interp.length variant) M)
      (jobUnitEntry (cleanupAddress interp) (2 ^ T * 19 ^ ell))
      (jobUnitEntry (cleanupAddress interp + 2) (2 ^ T * exitFactor variant ^ ell)) := by
  have hf : 0 < exitFactor variant := by unfold exitFactor; split <;> decide
  have hle : exitFactor variant ≤ 19 := by unfold exitFactor; split <;> decide
  have hnd : ¬19 ∣ exitFactor variant := by unfold exitFactor; split <;> decide
  have hnd' : ¬19 ∣ (2 : ℕ) ^ T := by
    intro hd
    have hp : Nat.Prime 19 := by decide
    exact (by decide : ¬19 ∣ (2 : ℕ)) (hp.dvd_of_dvd_pow hd)
  refine cleanup_exchange (M := M) (d := 19) (e := exitFactor variant)
    ?_ ?_ (by decide) hf hnd (by positivity) hnd' hM ?_
  · simpa using afterStrip_get interp variant (i := 0) (by rfl)
  · exact afterStrip_get interp variant (i := 1) (by rfl)
  · exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hle _)).trans hM

private theorem cleanup_project_shift {code : List JobMacro} {M addr finish T ell j d p u : ℕ}
    (hnow : 2 ^ T - j = u * d ^ ell)
    (hu : 0 < u) (hd : d.Prime) (hp : p.Prime)
    (oldGone : ¬ d ∣ u) (spareFree : ¬ p ∣ u)
    (other : ¬ d ∣ p) (back : ¬ p ∣ 2 * d)
    (ordered : p ≤ 2 * d) (cut : 2 ^ T * 19 ^ ell ≤ M)
    (h0 : code[addr]? = some (.div d (addr + 1) (addr + 2)))
    (h1 : code[addr + 1]? = some (.mul p addr))
    (h2 : code[addr + 2]? = some (.div p (addr + 2 + 1) finish))
    (h3 : code[addr + 2 + 1]? = some (.mul (2 * d) (addr + 2))) :
    UnitReaches (jobUnitStep code M) (jobUnitEntry addr (2 ^ T - j))
      (jobUnitEntry finish ((2 ^ T - j) * 2 ^ ell)) := by
  have sourceFit : u * d ^ ell ≤ M :=
    (le_of_eq hnow.symm).trans <| (Nat.sub_le _ _).trans <|
      (Nat.le_mul_of_pos_right _ (by positivity)).trans cut
  have target : u * (2 * d) ^ ell = (2 ^ T - j) * 2 ^ ell := by
    rw [hnow, Nat.mul_pow]
    ac_rfl
  have targetFit : u * (2 * d) ^ ell ≤ M := by
    rw [target]
    exact (Nat.mul_le_mul (Nat.sub_le _ _) (Nat.pow_le_pow_left (by decide : 2 ≤ 19) _)).trans cut
  have intermediate : u * p ^ ell ≤ M :=
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ordered _)).trans targetFit
  have x := cleanup_exchange h0 h1 hd hp.pos other hu oldGone sourceFit intermediate
  have y := cleanup_exchange h2 h3 hp (Nat.mul_pos (by decide) hd.pos)
    back hu spareFree intermediate targetFit
  rw [← hnow] at x
  rw [target] at y
  exact x.trans y

/-- After a successful common preflight, the output-specific unit rows strip the work
primes and reach the exact projected column under the paper's valuation condition. -/
theorem jobCleanup_realizes (interp : List JobMacro) (variant : Fin 3) (M T ell : ℕ)
    (e : ℕ → ℕ) (hT : 2 ≤ T) (ready : ProjectionReady variant T ell)
    (hM : (2 ^ T * 19 ^ ell) * cleanupProduct cleanupPrimes e ≤ M) :
    let code := interp ++ jobCleanup interp.length variant
    UnitReaches (jobUnitStep code M)
      (jobUnitEntry interp.length ((2 ^ T * 19 ^ ell) * cleanupProduct cleanupPrimes e))
      (jobUnitEntry code.length ((2 ^ T - variant.val) * 2 ^ ell)) := by
  have cut : 2 ^ T * 19 ^ ell ≤ M :=
    (Nat.le_mul_of_pos_right _ (cleanupProduct_pos fun p hp => (cleanupPrimes_prime p hp).pos)).trans hM
  have power : 2 < (2 : ℕ)^T :=
    (by decide : 2 < (2 : ℕ)^2).trans_le (Nat.pow_le_pow_right (by decide) hT)
  refine (stripWork_walk interp variant M T ell e hM).trans
    ((cleanup_scale interp variant M T ell cut).trans ?_)
  rw [jobFinalAddress]
  fin_cases variant
  · simp only [exitFactor, ite_true, Nat.sub_zero, postRows, List.length_cons,
      List.length_nil, Nat.zero_add]
    apply jobId_walk
    simpa using afterScale_get interp 0 (i := 0) (by rfl)
  · have h0 := afterScale_get interp 1 (i := 0) (by rfl)
    have h1 := afterScale_get interp 1 (i := 1) (by rfl)
    have h2 := afterScale_get interp 1 (i := 2) (by rfl)
    have h3 := afterScale_get interp 1 (i := 3) (by rfl)
    have h4 := afterScale_get interp 1 (i := 4) (by rfl)
    simp [ProjectionReady, projectionBase, projectionSpare] at ready
    obtain ⟨u, hu, hnow, hd, hp⟩ := ready
    simp only [exitFactor, reduceCtorEq, ite_false, one_pow,
      Nat.mul_one, postRows, exchangeRows, List.length_cons, List.length_nil, List.length_append]
    refine (jobDown_walk h0 (by omega)).trans ?_
    apply cleanup_project_shift hnow hu (d := 5) (p := 7) (by decide) (by decide)
      hd hp (by decide) (by decide) (by decide) cut
    · simpa [Nat.add_assoc] using h1
    · simpa [Nat.add_assoc] using h2
    · simpa [Nat.add_assoc] using h3
    · simpa [Nat.add_assoc] using h4
  · have h0 := afterScale_get interp 2 (i := 0) (by rfl)
    have h1 := afterScale_get interp 2 (i := 1) (by rfl)
    have h2 := afterScale_get interp 2 (i := 2) (by rfl)
    have h3 := afterScale_get interp 2 (i := 3) (by rfl)
    have h4 := afterScale_get interp 2 (i := 4) (by rfl)
    have h5 := afterScale_get interp 2 (i := 5) (by rfl)
    simp [ProjectionReady, projectionBase, projectionSpare] at ready
    obtain ⟨u, hu, hnow, hd, hp⟩ := ready
    simp only [exitFactor, reduceCtorEq, ite_false, one_pow,
      Nat.mul_one, postRows, exchangeRows, List.length_cons, List.length_nil, List.length_append]
    refine (jobDown_walk h0 (by omega)).trans ((jobDown_walk h1 (by omega)).trans ?_)
    rw [Nat.sub_sub]
    apply cleanup_project_shift hnow hu (d := 7) (p := 5) (by decide) (by decide)
      hd hp (by decide) (by decide) (by decide) cut
    · simpa [Nat.add_assoc] using h2
    · simpa [Nat.add_assoc] using h3
    · simpa [Nat.add_assoc] using h4
    · simpa [Nat.add_assoc] using h5

end LocalField
namespace LocalField

private theorem jobStep_append {code suffix : List JobMacro} {M : ℕ} {s t : JobUnitState}
    (h : jobUnitStep code M s = some t) : jobUnitStep (code ++ suffix) M s = some t := by
  cases hr : s.role with
  | drainN => simpa [jobUnitStep, hr] using h
  | row pc r =>
    cases hp : code[pc]? with
    | none => simp [jobUnitStep, hr, hp] at h
    | some op =>
      have hlen := (List.getElem?_eq_some_iff.mp hp).1
      simpa [jobUnitStep, hr, List.getElem?_append_left hlen, hp] using h

theorem jobWalk_append {code suffix : List JobMacro} {M : ℕ} {s t : JobUnitState}
    (h : UnitReaches (jobUnitStep code M) s t) : UnitReaches (jobUnitStep (code ++ suffix) M) s t := by
  induction h with
  | refl => exact .refl
  | tail _ h ih => exact .tail ih (jobStep_append h)

/-- All three full job programs reach their designated Y columns after a bounded ROM halt
with the prescribed retained exponents. -/
theorem stationJob_realizes (M l T ell : ℕ) (variant : Fin 3) (e : ℕ → ℕ)
    (hM : (stationSeed l).counter ≤ M) (hT : 2 ≤ T) (ready : ProjectionReady variant T ell)
    (halt : ∃ t, UnitReaches (boundedNext printerROM M) (stationSeed l) t ∧
      printerROM[t.pc]? = some .halt ∧
      t.counter = (2 ^ T * 19 ^ ell) * cleanupProduct cleanupPrimes e)
    (fit : (2 ^ T * 19 ^ ell) * cleanupProduct cleanupPrimes e ≤ M) :
    UnitReaches (jobUnitStep (fullStationJob variant) M)
      (jobUnitEntry 0 (stationSeed l).counter)
      (jobUnitEntry (fullStationJob variant).length ((2 ^ T - variant.val) * 2 ^ ell)) := by
  let code := jobPrefix printerROM.toList
  have addr : jobAddress printerROM.toList printerROM.size = code.length := by
    simpa only [Array.length_toList] using (jobPrefix_length printerROM.toList).symm
  have hw := (printerPrefix_realizes M l _ hM).mpr halt
  rw [addr] at hw
  exact (jobWalk_append hw).trans (jobCleanup_realizes code variant M T ell e hT ready fit)

private theorem jobEnd_stop (code : List JobMacro) (M a : ℕ) :
    jobUnitStep code M (jobUnitEntry code.length a) = none := by
  simp [jobUnitStep, jobUnitEntry]

/-- An admitted seed cannot reach the Y stop of any of the three jobs without a bounded
ROM halt, regardless of the output or of any projection assumptions. -/
theorem stationJob_sound (M l a : ℕ) (variant : Fin 3) (hM : (stationSeed l).counter ≤ M)
    (h : UnitReaches (jobUnitStep (fullStationJob variant) M)
      (jobUnitEntry 0 (stationSeed l).counter) (jobUnitEntry (fullStationJob variant).length a)) :
    romAccepts printerROM (some M) (stationSeed l) := by
  by_contra hn
  obtain ⟨b, hb⟩ := printerPrefix_fault M l hM hn
  let code := fullStationJob variant
  have hb' : UnitReaches (jobUnitStep code M) (jobUnitEntry 0 (stationSeed l).counter)
      ⟨.drainN, b, 0⟩ := jobWalk_append hb
  have hstopN : jobUnitStep code M ⟨.drainN, b, 0⟩ = none := rfl
  have hstopY := jobEnd_stop code M a
  have stopsDistinct : (⟨.drainN, b, 0⟩ : JobUnitState) ≠ jobUnitEntry code.length a := by
    intro he
    cases congrArg JobUnitState.role he
  rcases StateTransition.reaches_total hb' h with hh | hh
  · exact stopsDistinct (unitWalk_from_stop hstopN hh)
  · exact stopsDistinct (unitWalk_from_stop hstopY hh).symm

end LocalField
namespace LocalField

private theorem stationFactor_prime {p : ℕ} (hp : p ∈ stationFactors) : p.Prime := by
  simp only [stationFactors, List.mem_cons] at hp
  rcases hp with rfl | rfl | hp
  · exact Nat.prime_two
  · decide
  · exact cleanupPrimes_prime p hp

private theorem operand_in_factors {pc : ℕ} {op : RomOp} {p : ℕ}
    (h : printerROM[pc]? = some op) (hp : op.operand = some p) : p ∈ stationFactors :=
  printerROM_operand (List.mem_of_getElem? (Array.getElem?_toList.trans h)) hp

private def UsesStationPrimes (a : ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → p ∣ a → p ∈ stationFactors

private theorem supports_mul {a b : ℕ} (ha : UsesStationPrimes a) (hb : b ∈ stationFactors) :
    UsesStationPrimes (a * b) := by
  intro p hp h
  rcases hp.dvd_mul.mp h with h | h
  · exact ha p hp h
  · rwa [← (Nat.prime_dvd_prime_iff_eq hp (stationFactor_prime hb)).mp h] at hb

private theorem rom_support_step {rom : Array RomOp} {s t : RomState}
    (admitted : ∀ {pc : ℕ} {op : RomOp} {p : ℕ}, rom[pc]? = some op → op.operand = some p → p ∈ stationFactors)
    (hs : UsesStationPrimes s.counter) (h : romNext rom s = some t) :
    UsesStationPrimes t.counter := by
  have clock : 251 ∈ stationFactors := by decide
  unfold romNext at h
  split at h
  · rename_i p q hrow
    cases h
    exact supports_mul (supports_mul hs (admitted hrow rfl)) clock
  · split at h
    · rename_i divides
      cases h
      apply supports_mul _ clock
      exact fun p hp h => hs p hp (h.trans ⟨_, (Nat.div_mul_cancel divides).symm⟩)
    · cases h
      exact supports_mul hs clock
  · cases h
    exact supports_mul hs clock
  · contradiction

private theorem stationRun_factors {l M : ℕ} {t : RomState}
    (h : UnitReaches (boundedNext printerROM M) (stationSeed l) t) :
    UsesStationPrimes t.counter ∧ 0 < t.counter := by
  induction h with
  | refl =>
    refine ⟨?_, by simp [stationSeed]⟩
    intro p hp h
    have h7 := hp.dvd_of_dvd_pow h
    have he : p = 7 := (Nat.prime_dvd_prime_iff_eq hp (by decide)).mp h7
    subst p
    decide
  | tail _ he ih =>
    have hnext := (boundedNext_exact.mp he).1
    exact ⟨rom_support_step operand_in_factors ih.1 hnext, ih.2.trans (romStep_grows ih.2 hnext)⟩

private theorem cleanupProduct_eq_prod {ps : List ℕ} (h : ps.Nodup) (e : ℕ → ℕ) :
    cleanupProduct ps e = ∏ p ∈ ps.toFinset, p ^ e p := by
  classical
  induction ps with
  | nil => simp [cleanupProduct]
  | cons p ps ih =>
    obtain ⟨h₀, h₁⟩ := List.nodup_cons.mp h
    change p ^ e p * cleanupProduct ps e = _
    rw [ih h₁, List.toFinset_cons, Finset.prod_insert]
    simpa using h₀

private theorem printerCounter_factorization {l M : ℕ} {t : RomState}
    (h : UnitReaches (boundedNext printerROM M) (stationSeed l) t) :
    t.counter = (2 ^ t.counter.factorization 2 * 19 ^ t.counter.factorization 19) *
      cleanupProduct cleanupPrimes t.counter.factorization := by
  classical
  obtain ⟨hprime, hpos⟩ := stationRun_factors h
  let n := t.counter
  let e := n.factorization
  have contained : e.support ⊆ stationFactors.toFinset := by
    intro p hp
    have hp' : e p ≠ 0 := Finsupp.mem_support_iff.mp hp
    exact List.mem_toFinset.mpr (hprime p (Nat.prime_of_mem_primeFactors hp)
      (Nat.dvd_of_factorization_pos hp'))
  have he : n = ∏ p ∈ stationFactors.toFinset, p ^ e p := by
    calc
      n = e.prod (fun p v => p ^ v) := (Nat.prod_factorization_pow_eq_self hpos.ne').symm
      _ = _ := Finset.prod_subset contained fun p _ hp => by
        have h0 : e p = 0 := not_not.mp (fun h0 => hp (Finsupp.mem_support_iff.mpr h0))
        simp only [h0, pow_zero]
  have h2 : 2 ∉ cleanupPrimes := fun hp => (cleanupPrimes_keep 2 hp).1 rfl
  have h19 : 19 ∉ cleanupPrimes := fun hp => (cleanupPrimes_keep 19 hp).2 rfl
  calc
    n = ∏ p ∈ stationFactors.toFinset, p ^ e p := he
    _ = (2 ^ e 2 * 19 ^ e 19) * cleanupProduct cleanupPrimes e := by
      have h2' : (2 : ℕ) ∉ insert 19 cleanupPrimes.toFinset := by
        intro h
        exact (Finset.mem_insert.mp h).elim (by decide)
          (fun hp => h2 (List.mem_toFinset.mp hp))
      have h19' : (19 : ℕ) ∉ cleanupPrimes.toFinset := fun h => h19 (List.mem_toFinset.mp h)
      rw [stationFactors, List.toFinset_cons, List.toFinset_cons,
        Finset.prod_insert h2', Finset.prod_insert h19', cleanupProduct_eq_prod cleanupPrimes_distinct]
      exact (Nat.mul_assoc _ _ _).symm

/-- The unshifted Y column fits whenever the common bounded ROM preflight
has reached its halt, since the retained prime 19 dominates the final 2. -/
theorem station_preflight_bound {M l : ℕ} {t : RomState}
    (hM : (stationSeed l).counter ≤ M)
    (run : UnitReaches (boundedNext printerROM M) (stationSeed l) t) :
    2 ^ t.counter.factorization 2 * 2 ^ t.counter.factorization 19 ≤ M := by
  have cap : t.counter ≤ M := by
    induction run with
    | refl => exact hM
    | tail _ step _ => exact (boundedNext_exact.mp step).2
  have pos := cleanupProduct_pos (ps := cleanupPrimes) (e := t.counter.factorization) (fun p hp =>
    (cleanupPrimes_prime p hp).pos)
  calc
    _ ≤ 2 ^ t.counter.factorization 2 * 19 ^ t.counter.factorization 19 :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) _)
    _ ≤ t.counter := by
      conv_rhs => rw [printerCounter_factorization run]
      exact Nat.le_mul_of_pos_right _ pos
    _ ≤ M := cap

/-- A bounded halt at actual ROM valuations T and ell delivers the three paper projections
as soon as those valuations satisfy the paper's two residue conditions. -/
theorem stationJob_at_halt (M l : ℕ) (variant : Fin 3) (t : RomState)
    (hM : (stationSeed l).counter ≤ M)
    (run : UnitReaches (boundedNext printerROM M) (stationSeed l) t)
    (halt : printerROM[t.pc]? = some .halt) {T ell : ℕ}
    (outT : t.counter.factorization 2 = T) (outEll : t.counter.factorization 19 = ell)
    (hT : 2 ≤ T) (he : 0 < ell)
    (h5 : T % (4 * 5 ^ ell) = 4 * 5 ^ (ell - 1))
    (h7 : T % (3 * 7 ^ ell) = 1 + 3 * 7 ^ (ell - 1)) :
    UnitReaches (jobUnitStep (fullStationJob variant) M)
      (jobUnitEntry 0 (stationSeed l).counter)
      (jobUnitEntry (fullStationJob variant).length ((2 ^ T - variant.val) * 2 ^ ell)) := by
  have hd := printerCounter_factorization run
  rw [outT, outEll] at hd
  have hfit : t.counter ≤ M := by
    induction run with
    | refl => exact hM
    | tail _ h _ => exact (boundedNext_exact.mp h).2
  have ready : ProjectionReady variant T ell := by
    obtain ⟨h1, h2⟩ := stationProjection_residues T ell he hT h5 h7
    fin_cases variant
    · exact Or.inl rfl
    · exact Or.inr h1
    · exact Or.inr h2
  exact stationJob_realizes M l T ell variant t.counter.factorization hM hT ready
    ⟨t, run, halt, hd⟩ (hd ▸ hfit)

private theorem traceFits {rom : Array RomOp} {s t : RomState}
    (h : UnitReaches (romNext rom) s t) :
    ∃ M₀, s.counter ≤ M₀ ∧ ∀ M ≥ M₀, UnitReaches (boundedNext rom M) s t := by
  induction h with
  | refl => exact ⟨s.counter, le_rfl, fun _ _ => .refl⟩
  | @tail u v _ hstep ih =>
    obtain ⟨M₀, hstart, hrun⟩ := ih
    refine ⟨max M₀ v.counter, hstart.trans (le_max_left _ _), fun M hM => ?_⟩
    exact (hrun M ((le_max_left _ _).trans hM)).tail
      (boundedNext_exact.mpr ⟨hstep, (le_max_right _ _).trans hM⟩)

/-- One capacity threshold admits all three printer outputs for a fixed successful
unbounded ROM run satisfying the paper's projection congruences. -/
theorem stationJob_eventually (l : ℕ) (t : RomState)
    (run : UnitReaches (romNext printerROM) (stationSeed l) t)
    (halt : printerROM[t.pc]? = some .halt) {T ell : ℕ}
    (outT : t.counter.factorization 2 = T) (outEll : t.counter.factorization 19 = ell)
    (hT : 2 ≤ T) (he : 0 < ell)
    (h5 : T % (4 * 5 ^ ell) = 4 * 5 ^ (ell - 1))
    (h7 : T % (3 * 7 ^ ell) = 1 + 3 * 7 ^ (ell - 1)) :
    ∃ M₀, ∀ M ≥ M₀, ∀ variant : Fin 3,
      UnitReaches (jobUnitStep (fullStationJob variant) M)
        (jobUnitEntry 0 (stationSeed l).counter)
        (jobUnitEntry (fullStationJob variant).length ((2 ^ T - variant.val) * 2 ^ ell)) := by
  obtain ⟨M₀, hseed, hrun⟩ := traceFits run
  exact ⟨M₀, fun M hh variant =>
    stationJob_at_halt M l variant t (hseed.trans hh) (hrun M hh) halt outT outEll hT he h5 h7⟩

end LocalField
