import Additions.Order
import Additions.Radius

open LocalField RobustGap
open scoped Matrix.Norms.L2Operator

namespace Additions
noncomputable section

theorem val_eq_primrec (c : ℕ → RatCode) (hc : Primrec c) :
    PrimrecRel fun i j => (c i).val = (c j).val := by
  have hl : PrimrecRel fun i j => (c i).val < (c j).val := by
    have h : PrimrecRel fun i j => (c i).lt (c j) = true :=
      Primrec.eq.comp (RatCode.primrec_lt.comp (hc.comp Primrec.fst) (hc.comp Primrec.snd))
        (Primrec.const true)
    exact h.of_eq (fun i j => RatCode.lt_true _ _)
  have hh : PrimrecRel fun i j => ¬ (c i).val < (c j).val ∧ ¬ (c j).val < (c i).val :=
    PrimrecPred.and (PrimrecPred.not hl) (PrimrecPred.not (hl.comp Primrec.snd Primrec.fst))
  exact hh.of_eq (fun i j => by simp [le_antisymm_iff, and_comm])

def prices (n : ℕ) : ℝ × ℝ :=
  (scaleAt n.unpair.1,priceAt cap.val n.unpair.2)

theorem prices_eq : PrimrecRel fun i j => prices i = prices j := by
  have hs := val_eq_primrec _ (primrec_scaleCode.comp (Primrec.fst.comp Primrec.unpair))
  have hp := val_eq_primrec _ ((primrec_priceCode cap).comp (Primrec.snd.comp Primrec.unpair))
  exact (PrimrecPred.and hs hp).of_eq (by rintro ⟨i,j⟩; simp [prices])

/-- Stage d-1. The two numerators are d+a and b-d, in that order. -/
def admissible (x : ℕ × ℕ) (d : ℕ) : Prop :=
  100*x.1 ≤ d ∧ 8192*d ≤ 8192*x.2+d ∧ 8192*x.2 ≤ 8193*d

instance (x : ℕ × ℕ) (d : ℕ) : Decidable (admissible x d) := by unfold admissible; infer_instance

def gridCode (d : ℕ) (x : ℕ × ℕ) : ℕ :=
  queryIndex (Nat.pair (100*x.1) (d-1)) (Nat.pair (8192*x.2+d-8192*d) (2*d-1))

def priceStage (n : ℕ) : List ℕ :=
  let d := n+1
  ((pairsUpTo (2*d)).filter (fun x => decide (admissible x d))).map (gridCode d)

theorem primrec_priceStage : Primrec priceStage := by
  have a : Primrec (fun x : (ℕ × ℕ) × ℕ => 100*x.1.1) :=
    Primrec.nat_mul.comp (Primrec.const 100) (Primrec.fst.comp Primrec.fst)
  have b : Primrec (fun x : (ℕ × ℕ) × ℕ => 8192*x.1.2) :=
    Primrec.nat_mul.comp (Primrec.const 8192) (Primrec.snd.comp Primrec.fst)
  have h : PrimrecRel admissible :=
    PrimrecPred.and (Primrec.nat_le.comp a Primrec.snd)
      (PrimrecPred.and
        (Primrec.nat_le.comp (Primrec.nat_mul.comp (Primrec.const 8192) Primrec.snd)
          (Primrec.nat_add.comp b Primrec.snd))
        (Primrec.nat_le.comp b (Primrec.nat_mul.comp (Primrec.const 8193) Primrec.snd)))
  have hd : Primrec (fun x : ℕ × (ℕ × ℕ) => x.1+1) := Primrec.succ.comp Primrec.fst
  have hc : Primrec₂ fun n x => gridCode (n+1) x :=
    primrec_queryIndex.comp
      (Primrec₂.natPair.comp (a.comp (Primrec.snd.pair hd))
        (Primrec.nat_sub.comp hd (Primrec.const 1)))
      (Primrec₂.natPair.comp (Primrec.nat_sub.comp
        (Primrec.nat_add.comp (b.comp (Primrec.snd.pair hd)) hd)
        (Primrec.nat_mul.comp (Primrec.const 8192) hd))
        (Primrec.nat_sub.comp (Primrec.nat_mul.comp (Primrec.const 2) hd) (Primrec.const 1)))
  exact Primrec.list_map (h.listFilter.comp
    (primrec_pairsUpTo.comp (Primrec.nat_mul.comp (Primrec.const 2) Primrec.succ)) Primrec.succ) hc

theorem priceStage_exact (d a b : ℕ) (hd : 0 < d) (h : admissible (a,b) d) :
    prices (gridCode d (a,b)) = (1 + (a : ℝ)/d, ((b:ℝ)-d)/d) := by
  change 100*a ≤ d ∧ 8192*d ≤ 8192*b+d ∧ 8192*b ≤ 8193*d at h
  simp only [prices, gridCode, unpair_queryIndex, scaleAt, priceAt, cap_exact]
  rw [unitFrac_pair _ _ (by omega), unitFrac_pair _ _ (by omega)]
  rw [show ((d-1 : ℕ) : ℝ)+1 = d by exact_mod_cast (show d-1+1=d by omega),
    show ((2*d-1 : ℕ) : ℝ)+1 = 2*d by exact_mod_cast (show 2*d-1+1=2*d by omega)]
  rw [Nat.cast_sub h.2.1]
  push_cast
  congr 1 <;> field_simp; ring

theorem prices_cover (n : ℕ) : ∃ h, prices n ∈ (priceStage h).map prices := by
  let u := n.unpair.1
  let t := n.unpair.2
  let m := u.unpair.2+1
  let k := t.unpair.2+1
  let i := min u.unpair.1 m
  let j := min t.unpair.1 k
  let d := 819200*m*k
  let a := 8192*i*k
  let b := 819100*m*k + 200*j*m
  have hm : 0 < m := Nat.succ_pos _
  have hk : 0 < k := Nat.succ_pos _
  have hi := Nat.mul_le_mul_right k (show i ≤ m from min_le_right _ _)
  have hj := Nat.mul_le_mul_right m (show j ≤ k from min_le_right _ _)
  have hd : 0 < d := by unfold d; positivity
  have hab : admissible (a,b) d := by
    simp only [admissible,a,b,d]
    refine ⟨?_, ?_, ?_⟩ <;> nlinarith
  have hr : a ≤ 2*d ∧ b ≤ 2*d := by
    simp only [admissible] at hab
    omega
  refine ⟨d-1, List.mem_map.mpr ⟨gridCode d (a,b),?_,?_⟩⟩
  · simp only [priceStage, Nat.sub_add_cancel hd, List.mem_map]
    exact ⟨(a,b), List.mem_filter.mpr ⟨mem_pairsUpTo.mpr hr, decide_eq_true hab⟩,rfl⟩
  · rw [priceStage_exact d a b hd hab]
    have hu : unitFrac u = (i:ℝ)/m := by simp [i,m,unitFrac]
    have ht : unitFrac t = (j:ℝ)/k := by simp [j,k,unitFrac]
    change _ = (1 + unitFrac u / 100, cap.val * (2 * unitFrac t - 1))
    rw [hu, ht, cap_exact]
    unfold a b d
    push_cast
    congr 1 <;> field_simp <;> ring

theorem prices_infinite : (Set.range prices).Infinite := by
  let f (n : ℕ) := (1+1/((n:ℝ)+1)/100, -cap.val)
  have hf : Function.Injective f := by
    intro i j h
    have h' := congrArg Prod.fst h
    simp [f] at h'
    exact h'
  apply (Set.infinite_range_of_injective hf).mono
  rintro _ ⟨i,rfl⟩
  refine ⟨queryIndex (Nat.pair 1 i) (Nat.pair 0 0), ?_⟩
  simp [prices,scaleAt,priceAt,unitFrac_pair _ _ (by omega : 1 ≤ i+1),unitFrac_pair 0 0 (by decide),f]

def priceOrder : Listing prices :=
  ⟨priceStage, primrec_priceStage, prices_eq, prices_cover, prices_infinite⟩

theorem family_reindex {ι : Type} {D : ℕ} (e : ι ≃ Fin D) (H : ℕ → Matrix ι ι ℂ)
    (h : ComputableFamily e H) (f : ℕ → ℕ) (hf : Computable f) :
    ComputableFamily e (fun i => H (f i)) := by
  obtain ⟨a,ha,he⟩ := h
  exact ⟨fun i => a (f i), ha.comp (hf.comp Computable.fst) Computable.snd,
    fun i => he (f i)⟩

def orderedCube {d : ℕ} (A F : Table d 3 3) (i : ℕ) := (cube A F).family (priceOrder.code i)

theorem ordered_field {d : ℕ} (A F : Table d 3 3) (P : Stencil A F) (x : ℝ) (C : CleanSeries x)
    (root : ∀ V : Field d 3, HermitianField V → InBall V radius →
      ∃ Q, PriceRoot A F V Q ∧ (Q 0).re = x) :
    ComputableFamily P.basis (orderedCube A F) ∧
    (∀ n, (orderedCube A F n).IsHermitian) ∧
    (⨆ n, ‖orderedCube A F n‖) ≤ 452000 ∧
    ∀ V : Field d 3, HermitianField V → InBall V (452000/2^64) →
      ¬ HasDecidableSeparator (GappedSet (orderedCube A F) V) (GaplessSet (orderedCube A F) V) := by
  obtain ⟨hc,hh,_,hn⟩ := every_field A F P x C root
  refine ⟨family_reindex _ _ hc _ priceOrder.computable_code, fun i => hh _,
    ciSup_le (fun i => (cube_bound A F P _).2), ?_⟩
  rintro V hv hr ⟨S,hs,hg,hl⟩
  obtain ⟨f,hf,he⟩ := priceOrder.translation
  have heq (i : ℕ) : orderedCube A F (f i) = (cube A F).family i := by
    obtain ⟨h1,h2⟩ := Prod.mk.inj (he i)
    unfold orderedCube Material.family
    change (cube A F).table _ (priceAt cap.val _) = (cube A F).table _ (priceAt cap.val _)
    rw [h1,h2]
  apply hn V hv hr
  refine ⟨S ∘ f, hs.comp hf, fun i hi => hg (f i) ?_, fun i hi => hl (f i) ?_⟩
  · change Gapped (fun L => anchoredVolume d 3 L (constant (orderedCube A F (f i)) + V))
    rw [heq]
    exact hi
  · change Gapless (fun L => anchoredVolume d 3 L (constant (orderedCube A F (f i)) + V))
    rw [heq]
    exact hi

end
end Additions
