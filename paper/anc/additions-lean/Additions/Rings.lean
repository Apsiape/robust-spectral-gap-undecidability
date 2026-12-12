import Additions.Programs
import Additions.Shift

open LocalField RobustGap
open scoped Matrix.Norms.L2Operator
namespace Additions
noncomputable section

def column {D : ℕ} (P : Powers) (c : ℕ) (a : ℕ → ℕ → Samples D) (p m : ℕ) :=
  shiftedIndex (a p (c + cost P p.unpair.1)) m

theorem computable_column {D : ℕ} (P : Powers) (c : ℕ) (a : ℕ → ℕ → Samples D)
    (ha : Computable₂ a) : Computable₂ (column P c a) := by
  have hj : Computable (fun pm : ℕ × ℕ => pm.1.unpair.1) :=
    (Primrec.fst.comp (Primrec.unpair.comp Primrec.fst)).to_comp
  exact (primrec_shiftedIndex D).to_comp.comp
    (ha.comp Computable.fst (Primrec.nat_add.to_comp.comp (Computable.const c)
      ((primrec_cost P).to_comp.comp hj))) Computable.snd

def rows {D : ℕ} (P : Powers) (c : ℕ) (a : ℕ → ℕ → Samples D) (S : ℕ → Bool) (d j : ℕ) :=
  predicted S (column P c a) (inputs d j) (net D (mesh P c j))

theorem computable_rows {D : ℕ} (P : Powers) (c : ℕ) (a : ℕ → ℕ → Samples D)
    (S : ℕ → Bool) (ha : Computable₂ a) (hs : Computable S) : Computable₂ (rows P c a S) :=
  (computable_predicted S _ hs (computable_column P c a ha)).comp primrec_inputs.to_comp
    ((net_computable D).comp ((primrec_mesh P c).to_comp.comp Computable.snd))

def test {D : ℕ} (P : Powers) (c : ℕ) (a : ℕ → ℕ → Samples D) (S : ℕ → Bool) (x : ℕ) : Bool :=
  let j := x.unpair.2.unpair.1
  let i := x.unpair.2.unpair.2
  ((missing (width j) (rows P c a S x.unpair.1 j)).map fun b => b.getD (i-1) false).getD false

theorem computable_test {D : ℕ} (P : Powers) (c : ℕ) (a : ℕ → ℕ → Samples D)
    (S : ℕ → Bool) (ha : Computable₂ a) (hs : Computable S) : Computable (test P c a S) := by
  have hu := Primrec.unpair.comp (Primrec.snd.comp Primrec.unpair)
  have hj := (Primrec.fst.comp hu).to_comp
  have hr := (computable_rows P c a S ha hs).comp (Primrec.fst.comp Primrec.unpair).to_comp hj
  have hm := primrec_missing.to_comp.comp (primrec_width.to_comp.comp hj) hr
  have hg : Computable₂ fun (x : ℕ) (b : List Bool) => b.getD (x.unpair.2.unpair.2-1) false :=
    (Primrec.list_getD false).to_comp.comp Computable.snd
      ((Primrec.nat_sub.comp ((Primrec.snd.comp hu).comp Primrec.fst) (Primrec.const 1)).to_comp)
  exact Computable.option_getD (Computable.option_map hm hg) (Computable.const false)

/-- The diagonal program is total until its final branch. Its code may depend on S. -/
theorem halting_code (f : ℕ → Bool) (hf : Computable f) :
    ∃ d, ∀ x, (univRun d x).Dom ↔ f x = true := by
  let prog : ℕ →. ℕ := fun x => Nat.rfind (fun _ => Part.some (f x) : ℕ →. Bool)
  have h1 : Computable₂ fun (x : ℕ) (_ : ℕ) => f x := hf.comp Computable.fst
  have h2 : Partrec prog := (Partrec.rfind h1.partrec₂).of_eq fun _ => rfl
  obtain ⟨d, hd⟩ := Nat.Partrec.Code.exists_code.mp (Partrec.nat_iff.mp h2)
  refine ⟨Encodable.encode d, fun x => ?_⟩
  simp only [univRun, Denumerable.ofNat_encode, hd]
  exact rfind_const_dom _

/-- §F after positive rescaling. A is the already scaled center λ T.
The comparison supplying this premise requires the repaired global paths of review §1. -/
structure ToleranceBalls {q R D : ℕ} (e : BoxCfg q R 1 ≃ Fin D) (P : Powers)
    (I : Delayed) (lam : ℚ) (A : ℕ → Table q R 1) : Prop where
  positive : 0 < lam
  effective : ComputableFamily e A
  center : ∀ j (k : List Bool), k.length = j^4 →
    (A (Encodable.encode (j,k))).IsHermitian ∧ ‖A (Encodable.encode (j,k))‖ ≤ 1/4
  dichotomy : ∃ j₀, ∀ j ≥ j₀, ∀ k : List Bool, k.length = j^4 → ¬ I.stopped j k →
    ∀ Y : Table q R 1, Y.IsHermitian →
    ‖Y - A (Encodable.encode (j,k))‖ < tolerance P lam j →
      ((∃ t, I.stopped t k) → Gapped (fun L => ringVolume q R L Y)) ∧
      ((¬ ∃ t, I.stopped t k) → Gapless (fun L => ringVolume q R L Y))

theorem common_match {q R D : ℕ} (e : BoxCfg q R 1 ≃ Fin D) (P : Powers)
    (I : Delayed) (lam : ℚ) (A : ℕ → Table q R 1) (T : ToleranceBalls e P I lam A)
    (V : Table q R 1) (hv : V.IsHermitian) (hr : ‖V‖ < 1/8) (c j : ℕ)
    (h4 : 4 ≤ mesh P c j) (hmesh : (D : ℝ)*D*(2/mesh P c j) < 1/16)
    (ht : (D : ℝ)*D*(2/mesh P c j) < tolerance P lam j / 4)
    (a : ℕ → ℕ → Samples D)
    (ha : ∀ p, Accurate e (A p) (mesh P c j) (a p (c+cost P j))) :
    ∃ m ∈ net D (mesh P c j), ∀ k : List Bool, k.length = j^4 →
      ‖unitList e (column P c a (Encodable.encode (j,k)) m) + V -
        A (Encodable.encode (j,k))‖ < tolerance P lam j := by
  obtain ⟨m,hm,hv'⟩ := net_cover e V hv hr.le _ (by omega : 0 < mesh P c j) hmesh
  refine ⟨m,hm,fun k hk => ?_⟩
  let p := Encodable.encode (j,k)
  have hj : p.unpair.1 = j := by
    change (Nat.pair j (Encodable.encode k)).unpair.1 = j
    rw [Nat.unpair_pair]
  obtain ⟨hh,hb⟩ := T.center j k hk
  have h := shifted_close e (A p) _ m _ h4 hh hb hm (ha p) hmesh
  let Y := unitList e (shiftedIndex (a p (c+cost P j)) m)
  change ‖unitList e (column P c a p m) + V - A p‖ < _
  rw [column, hj]
  change ‖Y + V - A p‖ < _
  rw [show Y + V - A p = (Y - (A p - unitList e m)) - (unitList e m - V) by abel]
  refine (norm_sub_le _ _).trans_lt ((add_le_add h hv').trans_lt ?_)
  have h0 : 0 ≤ (D : ℝ)*D*(2/mesh P c j) := by positivity
  linarith

theorem rings_no_separator {q R D : ℕ} (e : BoxCfg q R 1 ≃ Fin D) (P : Powers)
    (I : Delayed) (lam : ℚ) (A : ℕ → Table q R 1) (T : ToleranceBalls e P I lam A)
    (V : Table q R 1) (hv : V.IsHermitian) (hr : ‖V‖ < 1/8) :
    ¬ HasDecidableSeparator (gappedSetVia (ringVolume q R) (unitList e) V)
      (gaplessSetVia (ringVolume q R) (unitList e) V) := by
  rintro ⟨S,hs,hG,hL⟩
  obtain ⟨a,ha,hacc⟩ := T.effective
  obtain ⟨j₀,balls⟩ := T.dichotomy
  obtain ⟨c,hc⟩ := mesh_exists P D lam T.positive
  obtain ⟨d,hd⟩ := halting_code _ (computable_test P c a S ha hs)
  let j := j₀ + d + 4 + P.n₀ + quadratic P + (c+3)*(2*D*D)
  have hj : 4 ≤ j := by dsimp [j]; omega
  have hdj : d ≤ j := by dsimp [j]; omega
  have hstart : j₀ ≤ j := by dsimp [j]; omega
  have hlen : (rows P c a S d j).length < 2^width j := by
    rw [rows, predicted, List.length_map]
    exact net_fits P D c j (by dsimp [j]; omega) (by dsimp [j]; omega)
  obtain ⟨b,hb,hbl,hmiss⟩ := missing_isSome _ _ hlen
  obtain ⟨h4,hsmall,ht⟩ := hc j
  have hacc' (p : ℕ) : Accurate e (A p) (mesh P c j) (a p (c+cost P j)) := by
    intro i u
    simpa only [mesh, Nat.cast_pow, Nat.cast_ofNat] using hacc p (c+cost P j) i u
  obtain ⟨m,hm,matchAll⟩ := common_match e P I lam A T V hv hr c j h4 hsmall ht a hacc'
  have bit (l : ℕ) (hl : l < width j) :
      S (column P c a (inputIndex d j l) m) = b.getD l false := by
    let k := packet d j l
    have hk : k.length = j^4 := packet_size d j l hdj hj
    obtain ⟨waited,run⟩ := I.correct d j l hl (body_fits d j l hdj hj)
    have halts : (∃ t, I.stopped t k) ↔ b.getD l false = true := by
      rw [show k = packet d j l from rfl, run, hd]
      simp only [test, Nat.unpair_pair, hb, Option.map_some, Option.getD_some, Nat.add_sub_cancel]
    let n := column P c a (inputIndex d j l) m
    have hh := ((unitList_spec e _).mp ⟨n,rfl⟩).1
    have dich := balls j hstart k hk waited _ (hh.add hv) (matchAll k hk)
    apply Bool.eq_iff_iff.mpr
    rw [← halts]
    constructor
    · intro h
      by_contra hno
      exact Bool.false_ne_true ((hL n (dich.2 hno)).symm.trans h)
    · intro hyes
      exact hG n (dich.1 hyes)
  have heq : ((inputs d j).map fun p => S (column P c a p m)) = b := by
    apply List.ext_getElem
    · simp [inputs, hbl]
    · intro l h1 h2
      have hl : l < width j := by simpa [inputs] using h1
      simp only [inputs, List.getElem_map, List.getElem_range]
      exact (bit l hl).trans (by simp [List.getElem?_eq_getElem h2])
  apply hmiss
  rw [rows, predicted, List.mem_map]
  exact ⟨m,hm,heq⟩

theorem periodic_family {q R D : ℕ} (e : BoxCfg q R 1 ≃ Fin D) (P : Powers)
    (I : Delayed) (lam : ℚ) (A : ℕ → Table q R 1) (T : ToleranceBalls e P I lam A) :
    ComputableFamily e (unitList e) ∧
    (∀ n, (unitList e n).IsHermitian ∧ IsRationalTable (unitList e n) ∧ ‖unitList e n‖ < 1) ∧
    ∀ V : Table q R 1, V.IsHermitian → ‖V‖ < 1/8 →
      ¬ HasDecidableSeparator (gappedSetVia (ringVolume q R) (unitList e) V)
        (gaplessSetVia (ringVolume q R) (unitList e) V) :=
  ⟨unitList_computable e, fun n => (unitList_spec e _).mp ⟨n,rfl⟩,
    rings_no_separator e P I lam A T⟩

end
end Additions
