import LocalField.EffectiveTable
import RobustGap.C3a

open LocalField RobustGap
open scoped Matrix.Norms.L2Operator
namespace Additions

noncomputable section

abbrev Rows := List (List (ℕ × ℕ))
abbrev DataCode := ℕ × Rows
abbrev Samples (D : ℕ) := Fin D → Fin D → ℤ × ℤ

/-- All translates, using the modular shift in placed, including those wrapping past L-1. -/
def ringVolume (q R L : ℕ) (h : Table q R 1) : Matrix (Cfg q 1 L) (Cfg q 1 L) ℂ :=
  ∑ z : Site 1 L, placed h z

def unitList {q R D : ℕ} (e : BoxCfg q R 1 ≃ Fin D) := paperList e (1/2)

theorem unitList_spec {q R D : ℕ} (e : BoxCfg q R 1 ≃ Fin D) (X : Table q R 1) :
    (∃ j, unitList e j = X) ↔ X.IsHermitian ∧ IsRationalTable X ∧ ‖X‖ < 1 := by
  constructor
  · rintro ⟨j, rfl⟩
    have h := paperList_mem e (r := 1/2) (by norm_num) j
    norm_num at h
    exact h
  · rintro ⟨hh, hr, hn⟩
    exact paperList_surj e (r := 1/2) (by norm_num) X hh hr (by norm_num; exact hn)

theorem unitList_index {q R D : ℕ} (e : BoxCfg q R 1 ≃ Fin D) (N : ℕ) (r : Rows)
    (hN : 0 < N) (hn : ‖ratTable e N r‖ < 1) :
    unitList e (Encodable.encode (N,r)) = ratTable e N r := by
  rw [unitList, paperList_encode, ite_eq_left]
  norm_num
  exact ⟨hN,hn⟩

def listed (D i j : ℕ) (x : DataCode) : RatCode × RatCode :=
  let a := xent x.1 x.2 i j
  bif decide (0 < x.1) && memTest (1/2) D x.1 x.2 then
    (((a.1,a.2.1), x.1-1), ((a.2.2.1,a.2.2.2), x.1-1))
  else (RatCode.nat 0, RatCode.nat 0)

theorem primrec_listed (D i j : ℕ) : Primrec (listed D i j) := by
  have ht : Primrec fun x : DataCode => decide (0 < x.1) :=
    (primrecRel_iff_primrec_decide.mp Primrec.nat_lt).comp (Primrec.const 0) Primrec.fst
  have hx : Primrec fun x : DataCode => xent x.1 x.2 i j :=
    primrec_xent.comp (Primrec.id.pair (Primrec.const (i,j)))
  have hd : Primrec fun x : DataCode => x.1-1 := Primrec.nat_sub.comp Primrec.fst (Primrec.const 1)
  exact Primrec.cond (Primrec.and.comp ht (memTest_primrec (1/2) D))
    ((((primrec_gz0.comp hx).pair (primrec_gz1.comp hx)).pair hd).pair
      (((primrec_gz2.comp hx).pair (primrec_gz3.comp hx)).pair hd)) (Primrec.const _)

theorem listed_exact {q R D : ℕ} (e : BoxCfg q R 1 ≃ Fin D) (i j : Fin D) (x : DataCode) :
    unitList e (Encodable.encode x) (e.symm i) (e.symm j) =
      ⟨(listed D i j x).1.val, (listed D i j x).2.val⟩ := by
  rcases x with ⟨N,r⟩
  rw [unitList, paperList_encode]
  by_cases h : 0 < N
  · have hm := memTest_correct e (r := 1/2) (by norm_num) h r
    have hd : ((N-1 : ℕ) : ℝ) + 1 = N := by exact_mod_cast Nat.sub_add_cancel h
    have hn : (0 : ℝ) < N := by positivity
    simp only [listed, h, decide_true, Bool.true_and]
    cases ht : memTest (1/2) D N r
    · rw [ite_eq_right (fun hh => Bool.false_ne_true (ht.symm.trans (hm.mpr hh.2)))]
      apply Complex.ext <;> simp
    · rw [ite_eq_left ⟨trivial,hm.mp ht⟩]
      have he := gval_xent h r i j
      have hr := congrArg Complex.re he
      have hi := congrArg Complex.im he
      simp [gval] at hr hi
      apply Complex.ext <;> simp [ratTable, RatCode.val, hd, hr, hi] <;> field_simp
  · apply Complex.ext <;> simp [listed, h]

theorem unitList_computable {q R D : ℕ} (e : BoxCfg q R 1 ≃ Fin D) :
    ComputableFamily e (unitList e) := by
  let c (n : ℕ) (i j : Fin D) := listed D i j (Denumerable.ofNat DataCode n)
  let a (n k : ℕ) (i j : Fin D) := (rounded (c n i j).1 k, rounded (c n i j).2 k)
  refine ⟨a, Primrec₂.to_comp ?_, ?_⟩
  · have h (i j : Fin D) : Primrec fun nk : ℕ × ℕ => a nk.1 nk.2 i j := by
      have hc := (primrec_listed D i j).comp ((Primrec.ofNat DataCode).comp
        (Primrec.fst : Primrec (Prod.fst : ℕ × ℕ → ℕ)))
      exact (primrec_rounded.comp (Primrec.fst.comp hc) Primrec.snd).pair
        (primrec_rounded.comp (Primrec.snd.comp hc) Primrec.snd)
    have hi (i : Fin D) : Primrec fun nk : ℕ × ℕ => a nk.1 nk.2 i :=
      Primrec.fin_curry.mpr (Primrec₂.swap (Primrec.fin_curry₁.mpr (h i)))
    exact Primrec.fin_curry.mpr (Primrec₂.swap (Primrec.fin_curry₁.mpr hi))
  · intro n k i j
    have he := listed_exact e i j (Denumerable.ofNat DataCode n)
    rw [Denumerable.encode_ofNat] at he
    rw [he]
    exact ⟨rounded_error _ _, rounded_error _ _⟩

/-- The closed 1/8-ball is covered, with the candidates filtered at the strict 1/4 cut. -/
def net (D N : ℕ) := netIdx (paperIdx (1/8) D) D N

theorem net_computable (D : ℕ) : Computable (net D) :=
  computable_netIdx _ _ (paperIdx_primrec (1/8) D).to_comp

theorem net_card (D N : ℕ) : (net D N).length ≤ (2*N+1)^(2*D*D) := by
  have h : (gridRows D N).length = (2*N+1)^(2*D*D) := by
    rw [gridRows, length_allLists, length_allLists, length_pairsUpTo, pow_mul, pow_mul]
  rw [← h, net, netIdx]
  exact (List.reduceOption_length_le _).trans (by simp)

theorem net_small {q R D : ℕ} (e : BoxCfg q R 1 ≃ Fin D) (N m : ℕ)
    (hN : 0 < N) (hm : m ∈ net D N) :
    ∃ r : Rows, m = Encodable.encode (N,r) ∧ ‖ratTable e N r‖ < 1/4 := by
  rw [net, netIdx, List.reduceOption_mem_iff, List.mem_map] at hm
  obtain ⟨r,_,hr⟩ := hm
  cases ht : memTest (1/8) D N r
  · rw [paperIdx, ht] at hr; contradiction
  · have hn := (memTest_correct e (r := 1/8) (by norm_num) hN r).mp ht
    simp only [paperIdx,ht,Bool.cond_true,Option.some.injEq] at hr
    refine ⟨r,hr.symm,?_⟩
    norm_num at hn
    exact hn

theorem net_cover {q R D : ℕ} (e : BoxCfg q R 1 ≃ Fin D) (V : Table q R 1)
    (hv : V.IsHermitian) (hr : ‖V‖ ≤ 1/8) (N : ℕ) (hN : 0 < N)
    (hmesh : (D : ℝ)*D*(2/N) < 1/16) :
    ∃ m ∈ net D N, ‖unitList e m - V‖ ≤ (D : ℝ)*D*(2/N) := by
  have h1 : ‖V‖ < 1 := by linarith
  let r := netRows e V N
  have hc : ‖ratTable e N r - V‖ ≤ (D : ℝ)*D*(2/N) := netRows_norm e V hv h1 N hN
  have hs : ‖ratTable e N r‖ < 1/4 := by linarith [norm_sub_norm_le (ratTable e N r) V]
  have ht := (memTest_correct e (r := 1/8) (by norm_num) hN r).mpr (by norm_num; exact hs)
  refine ⟨Encodable.encode (N,r), ?_, ?_⟩
  · rw [net, netIdx, List.reduceOption_mem_iff, List.mem_map]
    exact ⟨r, netRows_mem e V h1 N hN, by rw [paperIdx, ht]; rfl⟩
  · rwa [unitList_index e N r hN (by linarith)]

end
end Additions
