import Additions.PriceOrder

open RobustGap LocalField Classical

namespace Additions
noncomputable section
set_option exponentiation.threshold 1024

/-- A hit means E_i belongs to the requested pair 2N, 2N+1. -/
def hit (N i : ℕ) : Prop := 2^(2*N) ≤ 3^i ∧ 3^i < 2^(2*N+2)

def firstHit (N : ℕ) := Nat.log 3 (2^(2*N)-1) + 1

def replicas (N : ℕ) :=
  if 3^(firstHit N + 1) < 2^(2*N+2) then 2 else 1

theorem hit_iff (N i : ℕ) (hN : 0 < N) :
    hit N i ↔ firstHit N ≤ i ∧ i < firstHit N + replicas N := by
  let T := 2^(2*N)
  have hT : 1 < T := one_lt_pow₀ (by decide) (by omega)
  have h0 : T-1 ≠ 0 := by omega
  have hmin : T ≤ 3^(firstHit N) := by
    have hh := Nat.lt_pow_succ_log_self (by decide : 1 < 3) (T-1)
    change T ≤ 3^(Nat.log 3 (T-1)+1)
    omega
  have hupper : 3^(firstHit N) < 4*T := by
    change 3^(Nat.log 3 (T-1)+1) < _
    rw [pow_succ]
    have := Nat.pow_log_le_self 3 h0
    omega
  have hiff : T ≤ 3^i ↔ firstHit N ≤ i := by
    change T ≤ 3^i ↔ Nat.log 3 (T-1)+1 ≤ i
    rw [Nat.succ_le_iff, Nat.log_lt_iff_lt_pow (by decide : 1 < 3) h0]
    omega
  have hlast : 4*T ≤ 3^(firstHit N+2) := by rw [pow_add]; omega
  have hpow : 2^(2*N+2) = 4*T := by rw [pow_add]; unfold T; ring
  rw [hit, hpow, hiff, replicas]
  split
  · rename_i h
    rw [hpow] at h
    constructor
    · rintro ⟨h1,h2⟩
      exact ⟨h1, lt_of_not_ge (fun h3 =>
        h2.not_ge (hlast.trans (Nat.pow_le_pow_right (by decide) h3)))⟩
    · rintro ⟨h1,h2⟩
      exact ⟨h1,(Nat.pow_le_pow_right (by decide) (show i ≤ firstHit N+1 by omega)).trans_lt h⟩
  · rename_i h
    rw [hpow, not_lt] at h
    constructor
    · rintro ⟨h1,h2⟩
      exact ⟨h1, lt_of_not_ge (fun h3 =>
        h2.not_ge (h.trans (Nat.pow_le_pow_right (by decide) h3)))⟩
    · rintro ⟨h1,h2⟩
      rwa [show i = firstHit N by omega, and_iff_right le_rfl]

theorem replicas_range (N : ℕ) : 1 ≤ replicas N ∧ replicas N ≤ 2 := by
  unfold replicas
  split <;> omega

theorem primrec_replicas : Primrec replicas := by
  have hl : Primrec (Nat.log 3) := by
    have hp : PrimrecRel fun x k : ℕ => 3^k ≤ x :=
      Primrec.nat_le.comp (primrec_pow.comp (Primrec.const 3) Primrec.snd) Primrec.fst
    refine (Primrec.nat_findGreatest Primrec.id hp).of_eq fun x => ?_
    rw [Nat.findGreatest_eq_iff]
    refine ⟨Nat.log_le_self _ _, ?_, ?_⟩
    · intro hx
      exact Nat.pow_log_le_self 3 (fun h => hx (by simp [h]))
    · intro k hk _ h
      exact (Nat.lt_pow_of_log_lt (by decide : 1 < 3) hk).not_ge h
  have hd := Primrec.nat_mul.comp (Primrec.const 2) Primrec.id
  have hf : Primrec firstHit := Primrec.succ.comp (hl.comp (Primrec.nat_sub.comp
    (primrec_denominator.comp hd) (Primrec.const 1)))
  exact Primrec.ite (Primrec.nat_lt.comp
    (primrec_pow.comp (Primrec.const 3) (Primrec.succ.comp hf))
    (primrec_denominator.comp (Primrec.nat_add.comp hd (Primrec.const 2))))
    (Primrec.const 2) (Primrec.const 1)

def lengths (K : ℕ) := ∃ h < K+1, 2^512 ≤ K / 2^h ∧ K / 2^h < 2*2^512 ∧
  K / 2^h * 2^h = K

theorem lengths_exact (K : ℕ) :
    lengths K ↔ ∃ a h : ℕ, 2^512 ≤ a ∧ a < 2*2^512 ∧ K = a*2^h := by
  constructor
  · rintro ⟨h,_,ha,hb,he⟩
    exact ⟨_, h, ha,hb,he.symm⟩
  · rintro ⟨a,h,ha,hb,rfl⟩
    have hl : 2^h ≤ a*2^h := Nat.le_mul_of_pos_left _ (by omega)
    refine ⟨h,by have := Nat.lt_two_pow_self (n := h); omega,?_⟩
    rw [Nat.mul_div_cancel _ (by positivity : 0 < 2^h)]
    exact ⟨ha,hb,rfl⟩

theorem lengths_primrec : PrimrecPred lengths := by
  have h : PrimrecRel fun h K : ℕ => 2^512 ≤ K / 2^h ∧ K / 2^h < 2*2^512 ∧
      K / 2^h * 2^h = K := by
    have hd := primrec_denominator.comp (Primrec.fst : Primrec (Prod.fst : ℕ × ℕ → ℕ))
    have ha := Primrec.nat_div.comp Primrec.snd hd
    exact PrimrecPred.and (Primrec.nat_le.comp (Primrec.const _) ha)
      (PrimrecPred.and (Primrec.nat_lt.comp ha (Primrec.const _))
        (Primrec.eq.comp (Primrec.nat_mul.comp ha hd) Primrec.snd))
  exact h.exists_lt.comp Primrec.succ Primrec.id

def octave (K : ℕ) := 2^(K/3)
def ordinaryN (B c K i : ℕ) := B^(2*(3*(octave K + i) + K%3)+c)

def countAt (B c K : ℕ) :=
  if lengths K then ∑ i ∈ Finset.range (octave K), replicas (ordinaryN B c K i) else 0

theorem octave_exact (K i : ℕ) (hi : i < octave K) :
    3*Nat.log 2 (octave K + i) + K%3 = K := by
  have h : Nat.log 2 (octave K+i) = K/3 := Nat.log_eq_of_pow_le_of_lt_pow
    (by unfold octave; omega) (by rw [pow_succ]; unfold octave at *; omega)
  rw [h]
  omega

theorem count_range (B c K : ℕ) : countAt B c K ≤ 2 * 2^(K/3) ∧
    (lengths K → 2^(K/3) ≤ countAt B c K) := by
  unfold countAt
  split
  · have hu := Finset.sum_le_sum (s := Finset.range (octave K))
      (fun i _ => (replicas_range (ordinaryN B c K i)).2)
    have hl := Finset.sum_le_sum (s := Finset.range (octave K))
      (fun i _ => (replicas_range (ordinaryN B c K i)).1)
    have hr : (∑ _i ∈ Finset.range (octave K), 2 : ℕ) = 2*2^(K/3) := by simp [octave,mul_comm]
    exact ⟨hu.trans_eq hr, fun _ => by simpa [octave] using hl⟩
  · rename_i h
    simp [h]

theorem computable_countAt (B c : ℕ) : Computable (countAt B c) := by
  have ho : Primrec octave := primrec_denominator.comp
    (Primrec.nat_div.comp Primrec.id (Primrec.const 3))
  have hi : Primrec₂ (ordinaryN B c) :=
    primrec_pow.comp (Primrec.const B)
      (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2)
        (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 3)
          (Primrec.nat_add.comp (ho.comp Primrec.fst) Primrec.snd))
          (Primrec.nat_mod.comp Primrec.fst (Primrec.const 3)))) (Primrec.const c))
  have hstep : Primrec₂ fun K (p : ℕ × ℕ) => p.2 + replicas (ordinaryN B c K p.1) :=
    Primrec.nat_add.comp (Primrec.snd.comp Primrec.snd)
      (primrec_replicas.comp (hi.comp Primrec.fst (Primrec.fst.comp Primrec.snd)))
  have hs : Primrec (fun K => ∑ i ∈ Finset.range (octave K), replicas (ordinaryN B c K i)) := by
    refine (Primrec.nat_rec' ho (Primrec.const 0) hstep).of_eq fun K => ?_
    generalize octave K = n
    induction n with
    | zero => simp
    | succ n ih => simp only [Finset.sum_range_succ, ih]
  exact (Primrec.ite lengths_primrec hs (Primrec.const 0)).to_comp

end
end Additions
