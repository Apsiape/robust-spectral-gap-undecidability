import Additions.PriceOrder
import Additions.Tables

open LocalField RobustGap Classical
open scoped Matrix.Norms.L2Operator

namespace Additions
noncomputable section

theorem finite_tests {α β : Type} [Primcodable α] [Fintype β] (p : α → β → Prop)
    (hp : ∀ i, PrimrecPred fun x => p x i) : PrimrecPred fun x => ∀ i, p x i := by
  have all (s : Finset β) : PrimrecPred fun x => ∀ i ∈ s, p x i := by
    induction s using Finset.induction_on with
    | empty =>
      exact (Primrec.eq.comp (Primrec.const (0:ℕ)) (Primrec.const 0) :
        PrimrecPred fun _ : α => (0:ℕ) = 0).of_eq (by simp)
    | @insert i s _ ih =>
      exact ((hp i).and ih).of_eq (fun _ => by simp)
  exact (all Finset.univ).of_eq (fun _ => by simp)

def entryCode (D : ℕ) (i j : Fin D) (n : ℕ) :=
  listed D i j (Denumerable.ofNat DataCode n)

theorem primrec_entryCode (D : ℕ) (i j : Fin D) : Primrec (entryCode D i j) :=
  (primrec_listed D i j).comp (Primrec.ofNat _)

theorem entry_exact {q R D : ℕ} (e : BoxCfg q R 1 ≃ Fin D) (i j : Fin D) (n : ℕ) :
    unitList e n (e.symm i) (e.symm j) =
      ⟨(entryCode D i j n).1.val, (entryCode D i j n).2.val⟩ := by
  simpa only [entryCode, Denumerable.encode_ofNat] using
    listed_exact e i j (Denumerable.ofNat DataCode n)

theorem unitList_eq {q R D : ℕ} (e : BoxCfg q R 1 ≃ Fin D) :
    PrimrecRel fun i j => unitList e i = unitList e j := by
  have hp (i j : Fin D) : PrimrecRel fun m n =>
      unitList e m (e.symm i) (e.symm j) = unitList e n (e.symm i) (e.symm j) := by
    have h := primrec_entryCode D i j
    refine (PrimrecPred.and (val_eq_primrec _ (Primrec.fst.comp h))
      (val_eq_primrec _ (Primrec.snd.comp h))).of_eq ?_
    rintro ⟨m,n⟩
    simp only [entry_exact, Complex.mk.injEq]
  have hall := finite_tests (fun x : ℕ × ℕ => fun i : Fin D =>
      ∀ j : Fin D, unitList e x.1 (e.symm i) (e.symm j) = unitList e x.2 (e.symm i) (e.symm j))
    (fun i => finite_tests _ (hp i))
  refine hall.of_eq ?_
  rintro ⟨m,n⟩
  constructor
  · intro h
    apply Matrix.ext
    intro i j
    simpa only [e.symm_apply_apply] using h (e i) (e j)
  · intro h i j
    rw [h]

/-- On the strict unit ball each absolute numerator is smaller than its denominator.
Testing the existence of a denominator ≤ h is thus the reduced height test. -/
def short (x : ℝ) (h : ℕ) := ∃ d : ℕ, 0 < d ∧ d ≤ h ∧ ∃ z : ℤ, d*x = z

def heightAtMost {q R : ℕ} (X : Table q R 1) (h : ℕ) :=
  ∀ i j, short (X i j).re h ∧ short (X i j).im h

theorem short_primrec : PrimrecRel fun c : RatCode => short c.val := by
  have hp : PrimrecRel fun k (c : RatCode) =>
      (k+1)*c.1.2 % (c.2+1) = (k+1)*c.1.1 % (c.2+1) :=
    Primrec.eq.comp
      (Primrec.nat_mod.comp
        (Primrec.nat_mul.comp (Primrec.succ.comp Primrec.fst)
          (Primrec.snd.comp (Primrec.fst.comp Primrec.snd)))
        (Primrec.succ.comp (Primrec.snd.comp Primrec.snd)))
      (Primrec.nat_mod.comp
        (Primrec.nat_mul.comp (Primrec.succ.comp Primrec.fst)
          (Primrec.fst.comp (Primrec.fst.comp Primrec.snd)))
        (Primrec.succ.comp (Primrec.snd.comp Primrec.snd)))
  have test (k : ℕ) (c : RatCode) :
      ((k+1)*c.1.2 % (c.2+1) = (k+1)*c.1.1 % (c.2+1)) ↔
      ∃ z : ℤ, ((k+1 : ℕ):ℝ)*c.val = z := by
    rw [show ((k+1)*c.1.2 % (c.2+1) = (k+1)*c.1.1 % (c.2+1)) ↔
        Nat.ModEq (c.2+1) ((k+1)*c.1.2) ((k+1)*c.1.1) from Iff.rfl, Nat.modEq_iff_dvd]
    unfold Dvd.dvd
    apply exists_congr
    intro z
    rw [RatCode.val, ← mul_div_assoc, div_eq_iff (by positivity), mul_sub, mul_comm (z:ℝ)]
    exact_mod_cast Iff.rfl
  refine (hp.exists_mem_list.comp (Primrec.list_range.comp Primrec.snd) Primrec.fst :
    PrimrecPred fun x : RatCode × ℕ => ∃ k ∈ List.range x.2,
      (k+1)*x.1.1.2 % (x.1.2+1) = (k+1)*x.1.1.1 % (x.1.2+1)).of_eq ?_
  rintro ⟨c,h⟩
  simp only [List.mem_range, test, short]
  constructor
  · rintro ⟨k,hk,hz⟩
    exact ⟨k+1,by omega,hk,hz⟩
  · rintro ⟨_ | k,hk,hh,hz⟩
    · omega
    exact ⟨k,hh,hz⟩

def smallEntries (D m h : ℕ) := ∀ i j : Fin D,
  short (entryCode D i j m).1.val h ∧ short (entryCode D i j m).2.val h

theorem primrec_smallEntries (D : ℕ) : PrimrecRel (smallEntries D) := by
  apply finite_tests
  intro i
  apply finite_tests
  intro j
  have he := (primrec_entryCode D i j).comp (Primrec.fst : Primrec (Prod.fst : ℕ × ℕ → ℕ))
  exact PrimrecPred.and (short_primrec.comp (Primrec.fst.comp he) Primrec.snd)
    (short_primrec.comp (Primrec.snd.comp he) Primrec.snd)

theorem height_iff {q R D : ℕ} (e : BoxCfg q R 1 ≃ Fin D) (m h : ℕ) :
    smallEntries D m h ↔ heightAtMost (unitList e m) h := by
  constructor
  · intro hs i j
    have hi := hs (e i) (e j)
    have he := entry_exact e (e i) (e j) m
    simp only [e.symm_apply_apply] at he
    rw [he]
    exact hi
  · intro hs i j
    simpa only [entry_exact] using hs (e.symm i) (e.symm j)

theorem short_factorial (x : ℝ) (h : ℕ) (hx : short x h) :
    ∃ z : ℤ, (h.factorial:ℝ)*x = z := by
  obtain ⟨d,hd,hdh,z,hz⟩ := hx
  obtain ⟨k,hk⟩ := Nat.dvd_factorial hd hdh
  refine ⟨k*z, ?_⟩
  rw [hk]
  push_cast
  rw [← hz]
  ring

theorem primrec_factorial : Primrec Nat.factorial := by
  have h : Primrec₂ (fun n x : ℕ => (n+1)*x) :=
    Primrec.nat_mul.comp (Primrec.succ.comp Primrec.fst) Primrec.snd
  refine (Primrec.nat_rec₁ 1 h).of_eq ?_
  intro n
  induction n with
  | zero => rfl
  | succ n ih => simp only [Nat.factorial_succ, ih]

def accepts (D : ℕ) (r : Rows) (h : ℕ) : Prop :=
  memTest (1/2) D h.factorial r = true ∧
    smallEntries D (Encodable.encode (h.factorial,r)) h

/-- Factorial common grid, row-major in increasing real then imaginary coordinates.
Only the upper triangle contributes. The first representative survives the global fold. -/
def heightStage (D h : ℕ) : List ℕ :=
  ((gridRows D h.factorial).filter (fun r => decide (accepts D r h))).map
    (fun r => Encodable.encode (h.factorial,r))

theorem primrec_heightStage (D : ℕ) : Primrec (heightStage D) := by
  have hf : Primrec fun x : Rows × ℕ => x.2.factorial := primrec_factorial.comp Primrec.snd
  have hp : PrimrecRel (accepts D) :=
    PrimrecPred.and
      (Primrec.eq.comp ((memTest_primrec (1/2) D).comp hf Primrec.fst) (Primrec.const true))
      ((primrec_smallEntries D).comp (Primrec.encode.comp (hf.pair Primrec.fst)) Primrec.snd)
  have hi : Primrec₂ fun (h : ℕ) (r : Rows) => Encodable.encode (h.factorial,r) :=
    Primrec.encode.comp ((primrec_factorial.comp Primrec.fst).pair Primrec.snd)
  exact Primrec.list_map (hp.listFilter.comp
    ((primrec_gridRows D).comp primrec_factorial) Primrec.id) hi

theorem heightStage_exact {q R D : ℕ} (e : BoxCfg q R 1 ≃ Fin D) (X : Table q R 1) (h : ℕ) :
    X ∈ (heightStage D h).map (unitList e) ↔
      X.IsHermitian ∧ IsRationalTable X ∧ ‖X‖ < 1 ∧ heightAtMost X h := by
  constructor
  · intro hm
    obtain ⟨m,hmem,rfl⟩ := List.mem_map.mp hm
    obtain ⟨hh,hr,hn⟩ := (unitList_spec e _).mp ⟨m,rfl⟩
    unfold heightStage at hmem
    obtain ⟨r,hr',he⟩ := List.mem_map.mp hmem
    have ha : accepts D r h := of_decide_eq_true (List.mem_filter.mp hr').2
    exact ⟨hh,hr,hn,(height_iff e m h).mp (he ▸ ha.2)⟩
  · rintro ⟨hh,_,hn,hs⟩
    let r := netRows e X h.factorial
    have hN := Nat.factorial_pos h
    have he : ratTable e h.factorial r = X := netRows_exact e X hh hn hN
      (fun i j => ⟨short_factorial _ _ (hs i j).1, short_factorial _ _ (hs i j).2⟩)
    have hu := (unitList_index e _ r hN (by rwa [he])).trans he
    refine List.mem_map.mpr ⟨_,List.mem_map.mpr ⟨r, List.mem_filter.mpr
      ⟨netRows_mem e X hn _ hN, decide_eq_true ?_⟩,rfl⟩,hu⟩
    refine ⟨(memTest_correct e (r := 1/2) (by norm_num) hN _).mpr ?_,
      (height_iff e _ _).mpr (by rwa [hu])⟩
    rw [he]
    norm_num
    exact hn

end
end Additions
