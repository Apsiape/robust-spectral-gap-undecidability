import Additions.Tables

open RobustGap LocalField
open scoped Matrix.Norms.L2Operator
namespace Additions
noncomputable section

/-- At the common scale N the offset coordinate of the difference is a+2N-r. -/
def difference (N : ℕ) (a : ℤ) (r : ℕ) := (a + 2*(N : ℤ) - r).toNat

theorem primrec_difference :
    Primrec fun x : ℕ × ℤ × ℕ => difference x.1 x.2.1 x.2.2 := by
  have hz : Primrec fun x : ℕ × ℤ × ℕ => Encodable.encode x.2.1 :=
    Primrec.encode.comp (Primrec.fst.comp Primrec.snd)
  have hd := Primrec.nat_div.comp hz (Primrec.const 2)
  have he := (primrecRel_iff_primrec_decide.mp (Primrec.eq :
    PrimrecRel ((· = ·) : ℕ → ℕ → Prop))).comp (Primrec.nat_mod.comp hz (Primrec.const 2))
      (Primrec.const 0)
  have hn : Primrec fun x : ℕ × ℤ × ℕ => 2*x.1 :=
    Primrec.nat_mul.comp (Primrec.const 2) Primrec.fst
  refine (Primrec.nat_sub.comp
    (Primrec.cond he (Primrec.nat_add.comp hn hd)
      (Primrec.nat_sub.comp hn (Primrec.succ.comp hd))) (Primrec.snd.comp Primrec.snd)).of_eq ?_
  rintro ⟨n,a,r⟩
  cases a with
  | ofNat a =>
    change ((bif decide ((2*a)%2 = 0) then 2*n+(2*a)/2 else 2*n-((2*a)/2+1))-r) = _
    rw [Bool.cond_decide, ite_eq_left (by omega)]
    simp only [difference, Int.ofNat_eq_natCast]
    omega
  | negSucc a =>
    change ((bif decide ((2*a+1)%2 = 0) then 2*n+(2*a+1)/2 else 2*n-((2*a+1)/2+1))-r) = _
    rw [Bool.cond_decide, ite_eq_right (by omega)]
    simp only [difference]
    omega

def queryRows {D : ℕ} (x : DataCode) (a : Samples D) : Rows :=
  List.ofFn fun i : Fin D => List.ofFn fun j : Fin D =>
    let u := coordAt x.1 x.2 i j
    (difference x.1 (a i j).1 u.1, difference x.1 (a i j).2 u.2)

theorem primrec_queryRows (D : ℕ) : Primrec₂ (queryRows (D := D)) := by
  apply Primrec.list_ofFn
  intro i
  apply Primrec.list_ofFn
  intro j
  have h : Primrec (fun x : DataCode × Samples D => coordAt x.1.1 x.1.2 i j) :=
    primrec_coordAt.comp (Primrec.fst.pair (Primrec.const (i.val, j.val)))
  have ha : Primrec (fun x : DataCode × Samples D => x.2 i j) :=
    Primrec.fin_app.comp (Primrec.fin_app.comp Primrec.snd (Primrec.const i)) (Primrec.const j)
  have hN : Primrec (fun x : DataCode × Samples D => x.1.1) := Primrec.fst.comp Primrec.fst
  exact (primrec_difference.comp (hN.pair ((Primrec.fst.comp ha).pair (Primrec.fst.comp h)))).pair
    (primrec_difference.comp (hN.pair ((Primrec.snd.comp ha).pair (Primrec.snd.comp h))))

theorem queryRows_get {D : ℕ} (N : ℕ) (r : Rows) (a : Samples D) (i j : Fin D) :
    ((queryRows (N,r) a).getD i []).getD j (N,N) =
    (difference N (a i j).1 (coordAt N r i j).1, difference N (a i j).2 (coordAt N r i j).2) := by
  simp [queryRows, List.getD_eq_getElem?_getD]

theorem difference_error (N r : ℕ) (a : ℤ) (t : ℝ) (hN : 4 ≤ N)
    (ht : |t| ≤ 1/4) (hr : |((r : ℝ)-N)/N| ≤ 1/4)
    (ha : |t - (a : ℝ)/N| ≤ 1/N) :
    |((difference N a r : ℝ)-N)/N - (t-((r : ℝ)-N)/N)| ≤ 1/N := by
  have hp : (0 : ℝ) < N := by positivity
  have hn : (4 : ℝ) ≤ N := by exact_mod_cast hN
  have hr' := (div_le_iff₀ hp).mp (abs_le.mp hr).2
  have hh : t - 1/(N : ℝ) ≤ (a : ℝ)/N := by linarith [(abs_le.mp ha).2]
  rw [le_div_iff₀ hp, sub_mul, div_mul_cancel₀ _ hp.ne'] at hh
  have hs : 0 ≤ (a : ℝ) + 2*N - r := by
    nlinarith [mul_le_mul_of_nonneg_right (abs_le.mp ht).1 hp.le]
  have hi : 0 ≤ a + 2*(N : ℤ) - r := by exact_mod_cast hs
  have he : (difference N a r : ℝ) = (a : ℝ) + 2*N - r := by
    simp only [difference]
    exact_mod_cast Int.toNat_of_nonneg hi
  rw [he, show ((a : ℝ)+2*N-r-N)/N - (t-(r-N)/N) = a/(N : ℝ)-t by
    field_simp; ring, abs_sub_comm]
  exact ha

def Accurate {q R D : ℕ} (e : BoxCfg q R 1 ≃ Fin D) (A : Table q R 1)
    (N : ℕ) (a : Samples D) : Prop :=
  ∀ i j, |(A (e.symm i) (e.symm j)).re - ((a i j).1 : ℝ)/N| ≤ 1/N ∧
    |(A (e.symm i) (e.symm j)).im - ((a i j).2 : ℝ)/N| ≤ 1/N

theorem query_error {q R D : ℕ} (e : BoxCfg q R 1 ≃ Fin D) (A : Table q R 1)
    (N : ℕ) (r : Rows) (a : Samples D) (hN : 4 ≤ N) (hA : A.IsHermitian)
    (hb : ‖A‖ ≤ 1/4) (hr : ‖ratTable e N r‖ < 1/4) (ha : Accurate e A N a) :
    ‖ratTable e N (queryRows (N,r) a) - (A - ratTable e N r)‖ ≤ (D : ℝ)*D*(2/N) := by
  let B := ratTable e N r
  let Y := ratTable e N (queryRows (N,r) a)
  have hsub := (ratTable_isHermitian e N (queryRows (N,r) a)).sub
    (hA.sub (ratTable_isHermitian e N r))
  have upper (i j : Fin D) (hij : i ≤ j) :
      ‖(Y - (A-B)) (e.symm i) (e.symm j)‖ ≤ 2/N := by
    let x := e.symm i
    let y := e.symm j
    have har := (Complex.abs_re_le_norm _).trans ((entry_norm_le A x y).trans hb)
    have hai := (Complex.abs_im_le_norm _).trans ((entry_norm_le A x y).trans hb)
    have hbr := (Complex.abs_re_le_norm _).trans ((entry_norm_le B x y).trans hr.le)
    have hbi := (Complex.abs_im_le_norm _).trans ((entry_norm_le B x y).trans hr.le)
    apply (Complex.norm_le_abs_re_add_abs_im _).trans
    rw [show (2 : ℝ)/N = 1/N+1/N by ring]
    rcases hij.eq_or_lt with he | hl
    · subst j
      have him : (A x x).im = 0 := by rw [← Complex.conj_eq_iff_im]; exact hA.apply _ _
      simp only [B, x, y, ratTable, Matrix.of_apply, e.apply_symm_apply, ratEntry, lt_irrefl,
        ↓reduceIte, Complex.ofReal_re] at hbr
      simp only [Y, B, Matrix.sub_apply, Complex.sub_re, Complex.sub_im, ratTable, Matrix.of_apply,
        e.apply_symm_apply, ratEntry, lt_irrefl, ↓reduceIte, Complex.ofReal_re, Complex.ofReal_im,
        queryRows_get]
      refine add_le_add (difference_error N _ _ _ hN har hbr (ha i i).1) ?_
      change |0 - ((A x x).im - 0)| ≤ _
      rw [him]
      simp
    · simp only [B, x, y, ratTable, Matrix.of_apply, e.apply_symm_apply, ratEntry, hl,
        ↓reduceIte, coordVal] at hbr hbi
      simp only [Y, B, Matrix.sub_apply, Complex.sub_re, Complex.sub_im, ratTable, Matrix.of_apply,
        e.apply_symm_apply, ratEntry, hl, ↓reduceIte, coordVal, queryRows_get]
      exact add_le_add (difference_error N _ _ _ hN har hbr (ha i j).1)
        (difference_error N _ _ _ hN hai hbi (ha i j).2)
  have hdim : Fintype.card (BoxCfg q R 1) = D := by simpa using Fintype.card_congr e
  have h := norm_le_of_entries (Y - (A-B)) (2/N) (by
    intro x y
    rcases le_total (e x) (e y) with hl | hl
    · simpa using upper (e x) (e y) hl
    · rw [← hsub.apply, norm_star]
      simpa using upper (e y) (e x) hl)
  rwa [hdim] at h

def shiftedIndex {D : ℕ} (a : Samples D) (m : ℕ) :=
  let x := Denumerable.ofNat DataCode m
  Encodable.encode (x.1, queryRows x a)

theorem primrec_shiftedIndex (D : ℕ) : Primrec₂ (shiftedIndex (D := D)) := by
  have hx : Primrec fun x : Samples D × ℕ => Denumerable.ofNat DataCode x.2 :=
    (Primrec.ofNat _).comp Primrec.snd
  exact Primrec.encode.comp ((Primrec.fst.comp hx).pair ((primrec_queryRows D).comp hx Primrec.fst))

theorem shifted_close {q R D : ℕ} (e : BoxCfg q R 1 ≃ Fin D) (A : Table q R 1)
    (N m : ℕ) (a : Samples D) (hN : 4 ≤ N) (hA : A.IsHermitian)
    (hb : ‖A‖ ≤ 1/4) (hm : m ∈ net D N) (ha : Accurate e A N a)
    (hmesh : (D : ℝ)*D*(2/N) < 1/16) :
    ‖unitList e (shiftedIndex a m) - (A - unitList e m)‖ ≤ (D : ℝ)*D*(2/N) := by
  obtain ⟨r,rfl,hr⟩ := net_small e N m (by omega) hm
  have h := query_error e A N r a hN hA hb hr ha
  have hy : ‖ratTable e N (queryRows (N,r) a)‖ < 1 := by
    linarith [norm_sub_norm_le (ratTable e N (queryRows (N,r) a)) (A - ratTable e N r),
      norm_sub_le A (ratTable e N r)]
  simp only [shiftedIndex, Denumerable.ofNat_encode, unitList_index _ _ _ (by omega : 0 < N) hy,
    unitList_index e N r (by omega) (by linarith)]
  exact h

end
end Additions
