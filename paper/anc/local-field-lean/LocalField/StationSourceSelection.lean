import LocalField.StationSelection
import LocalField.StationSourceExec

namespace LocalField
namespace StationSource

open Lowering
open Lowering.Registers (one two three four five seven eleven hundred thousand)
open StationSelection

set_option maxRecDepth 3000
set_option maxHeartbeats 1500000

private structure Constants (s : UserFile) : Prop where
  one_eq : s one = 1
  two_eq : s two = 2
  three_eq : s three = 3
  four_eq : s four = 4
  five_eq : s five = 5
  seven_eq : s seven = 7
  eleven_eq : s eleven = 11
  hundred_eq : s hundred = 100
  thousand_eq : s thousand = 1000

private theorem setup (s : UserFile) :
    ∃ t, Run (0, s) (Labels.find, t) ∧
      Constants t ∧ t Registers.i = 0 ∧ t Registers.power = 1 ∧
      t Registers.target = 7 ^ s Registers.input := by
  refine ⟨?_, ?path, ?out⟩
  case path =>
    source_step 0
    source_step 1
    source_step 2
    source_step 3
    source_step 4
    source_step 5
    source_step 6
    source_step 7
    source_step 8
    source_step 9
    source_step 10
    source_step 11
    exact .refl
  case out =>
    constructor
    · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · exact ⟨rfl, rfl, rfl⟩

private theorem findIndex (i j : ℕ) (hj : j < i) (s : UserFile)
    (constants : Constants s) (index : s Registers.i = j)
    (power : s Registers.power = 11 ^ j)
    (target : s Registers.target = 7 ^ seedExponent i) :
    ∃ t, Run (Labels.find, s) (Labels.found, t) ∧ Constants t ∧ t Registers.i = i := by
  have bounds := seedExponent_brackets i (by omega)
  have shift : (11 : ℕ)^j * 11 = 11 ^ (j + 1) := (pow_succ _ _).symm
  by_cases last : j + 1 = i
  · have h : 7 ^ seedExponent i - 11 ^ (j + 1) = 0 := by
      rw [last]
      exact Nat.sub_eq_zero_of_le bounds.2
    refine ⟨?_, ?path, ?fixed, ?idx⟩
    case path =>
      source_step 12 [power, constants.eleven_eq, shift]
      source_step 13 [index, constants.one_eq]
      source_step 14 [target]
      source_step 15 [h]
      exact .refl
    case fixed => exact ⟨constants.one_eq, constants.two_eq, constants.three_eq,
      constants.four_eq, constants.five_eq, constants.seven_eq, constants.eleven_eq,
      constants.hundred_eq, constants.thousand_eq⟩
    case idx => exact last
  · have hji : j + 1 ≤ i - 1 := by omega
    have hlt := (Nat.pow_le_pow_right (by decide : 0 < (11 : ℕ)) hji).trans_lt bounds.1
    have h : 7 ^ seedExponent i - 11 ^ (j + 1) ≠ 0 := by omega
    have pass : ∃ t, Run (Labels.find, s) (Labels.find, t) ∧ Constants t ∧
        t Registers.i = j + 1 ∧ t Registers.power = 11 ^ (j + 1) ∧
        t Registers.target = 7 ^ seedExponent i := by
      refine ⟨?_, ?path, ?fixed, ?idx, ?pwr, ?trg⟩
      case path =>
        source_step 12 [power, constants.eleven_eq, shift]
        source_step 13 [index, constants.one_eq]
        source_step 14 [target]
        source_step 15 [h]
        source_step 16
        exact .refl
      case fixed => exact ⟨constants.one_eq, constants.two_eq, constants.three_eq,
        constants.four_eq, constants.five_eq, constants.seven_eq, constants.eleven_eq,
        constants.hundred_eq, constants.thousand_eq⟩
      case idx => rfl
      case pwr => rfl
      case trg => exact target
    obtain ⟨t, run, builtins, idx, pwr, trg⟩ := pass
    obtain ⟨u, run', result⟩ := findIndex i (j + 1) (by omega) t builtins idx pwr trg
    exact ⟨u, run.trans run', result⟩
termination_by i - j
decreasing_by omega

private structure Header (s : UserFile) (n index previous : ℕ) : Prop extends Constants s where
  exponent_eq : s Registers.exponent = largeExponent
  ell_eq : s Registers.ell = ell n
  index_eq : s Registers.i = index
  previous_eq : s Registers.prev = previous

private structure TierReady (s : UserFile) (n index previous remaining : ℕ)
    : Prop extends Header s n index previous where
  length_eq : s Registers.k = stationLength n
  remain_eq : s Registers.remain = remaining
  modulus5_eq : s Registers.mod5 = modulus5 n
  modulus7_eq : s Registers.mod7 = modulus7 n
  residue5_eq : s Registers.r5 = residue5 n
  residue7_eq : s Registers.r7 = residue7 n

private theorem refoldExponent : sourcePower 2 (sourcePower 2 64) = largeExponent :=
  largeExponent.eq_def.symm

private theorem foundInnerPower (s : UserFile) (i : ℕ) (constants : Constants s)
    (index : s Registers.i = i) :
    ∃ t, Run (Labels.found, s) (19, t) ∧ Constants t ∧ t Registers.i = i ∧
      t Registers.j = sourcePower 2 64 := by
  refine ⟨?_, ?path, ?fixed, ?idx, ?power⟩
  case path =>
    source_step 17
    source_step 18 [constants.two_eq]
    exact .refl
  case fixed => exact ⟨constants.one_eq, constants.two_eq, constants.three_eq,
    constants.four_eq, constants.five_eq, constants.seven_eq, constants.eleven_eq,
    constants.hundred_eq, constants.thousand_eq⟩
  case idx => exact index
  case power => rfl

private theorem foundOuterPower (s : UserFile) (i e : ℕ) (constants : Constants s)
    (index : s Registers.i = i) (base : s Registers.j = e) :
    ∃ t, Run (19, s) (Labels.newlength, t) ∧ Constants t ∧
      t Registers.exponent = sourcePower 2 e ∧ t Registers.ell = ell 0 ∧
      t Registers.i = i ∧ t Registers.prev = 0 := by
  refine ⟨?_, ?path, ?fixed, ?power, ?len, ?idx, ?prev⟩
  case path =>
    source_step 19 [constants.two_eq, base]
    source_step 20
    source_step 21
    exact .refl
  case fixed => exact ⟨constants.one_eq, constants.two_eq, constants.three_eq,
    constants.four_eq, constants.five_eq, constants.seven_eq, constants.eleven_eq,
    constants.hundred_eq, constants.thousand_eq⟩
  case power => rfl
  case len => rfl
  case idx => exact index
  case prev => rfl

private theorem findSetup (s : UserFile) (i : ℕ) (constants : Constants s)
    (index : s Registers.i = i) :
    ∃ t, Run (Labels.found, s) (Labels.newlength, t) ∧ Header t 0 i 0 := by
  obtain ⟨u, pre, uc, ui, uj⟩ := foundInnerPower s i constants index
  obtain ⟨t, path, tc, power, len, idx, prev⟩ :=
    foundOuterPower u i (sourcePower 2 64) uc ui uj
  exact ⟨t, pre.trans path, ⟨tc, power.trans refoldExponent, len, idx, prev⟩⟩

private theorem initializeTier (s : UserFile) (n index previous : ℕ)
    (header : Header s n index previous) :
    ∃ t, Run (Labels.newlength, s) (Labels.nextstation, t) ∧
      TierReady t n index previous (tierSize n) := by
  have total : sourcePower 2 ((largeExponent * 3 / 4) * stationLength n) = ordinaryCount n :=
    (ordinaryCount_exact n).symm
  have len : sourcePower 2 (ell n) = stationLength n := rfl
  have m5 : sourcePower 5 (ell n) * 4 = modulus5 n := Nat.mul_comm _ _
  have m7 : sourcePower 7 (ell n) * 3 = modulus7 n := Nat.mul_comm _ _
  have r5 : modulus5 n / 5 = residue5 n := by
    rw [modulus5_scale, Nat.mul_div_cancel _ (by decide : 0 < 5)]
  have r7 : modulus7 n / 7 + 1 = residue7 n := by
    rw [modulus7_scale, Nat.mul_div_cancel _ (by decide : 0 < 7)]
    have h := residue7_lt n
    have base : 0 < 3 * (7 : ℕ) ^ (ell n - 1) := by positivity
    unfold residue7
    omega
  refine ⟨?_, ?path, ?ready⟩
  case path =>
    source_step 22 [header.two_eq, header.ell_eq, len]
    source_step 23 [header.exponent_eq, header.three_eq]
    source_step 24 [header.four_eq, show 0 < (4 : ℕ) by decide]
    source_step 25
    source_step 26 [header.two_eq, total]
    source_step 27 [header.one_eq]
    source_step 28
    source_step 29 [header.five_eq, header.ell_eq]
    source_step 30 [header.four_eq, m5]
    source_step 31 [header.five_eq, show 0 < (5 : ℕ) by decide, r5]
    source_step 32 [header.seven_eq, header.ell_eq]
    source_step 33 [header.three_eq, m7]
    source_step 34 [header.seven_eq, show 0 < (7 : ℕ) by decide]
    source_step 35 [header.one_eq, r7]
    exact .refl
  case ready => exact ⟨⟨⟨header.one_eq, header.two_eq, header.three_eq,
      header.four_eq, header.five_eq, header.seven_eq, header.eleven_eq,
      header.hundred_eq, header.thousand_eq⟩,
    header.exponent_eq, header.ell_eq, header.index_eq, header.previous_eq⟩,
    rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem prepareCRT (s : UserFile) (c : Cursor) (index : ℕ)
    (ready : TierReady s c.tier index c.previous c.remaining) :
    ∃ t, Run (Labels.nextstation, s) (Labels.increase, t) ∧
      TierReady t c.tier index c.previous c.remaining ∧
      t Registers.lower = c.bound ∧ t Registers.output = residue5 c.tier := by
  have maxEq (x y : ℕ) : x + (y - x) = max x y := by omega
  refine ⟨?_, ?path, ?ready, ?lower, ?out⟩
  case path =>
    source_step 36 [ready.thousand_eq, ready.length_eq]
    source_step 37 [ready.previous_eq, ready.hundred_eq]
    source_step 38
    source_step 39 [maxEq]
    source_step 40 [ready.residue5_eq]
    exact .refl
  case ready => exact ⟨⟨⟨ready.one_eq, ready.two_eq, ready.three_eq,
      ready.four_eq, ready.five_eq, ready.seven_eq, ready.eleven_eq,
      ready.hundred_eq, ready.thousand_eq⟩,
    ready.exponent_eq, ready.ell_eq, ready.index_eq, ready.previous_eq⟩,
    ready.length_eq, ready.remain_eq, ready.modulus5_eq, ready.modulus7_eq,
    ready.residue5_eq, ready.residue7_eq⟩
  case lower => rfl
  case out => rfl

private theorem crt_lower_test (n lower T : ℕ) (hlt : T < leastExponent n lower)
    (h5 : T % modulus5 n = residue5 n) (above : lower < T) :
    T % modulus7 n ≠ residue7 n :=
  fun h7 => (not_le_of_gt hlt) (leastExponent_le ⟨above, h5, h7⟩)

private def SameCRTFrame (s t : UserFile) : Prop :=
  ∀ p, p ≠ Registers.output → p ≠ Registers.tmp → p ≠ Registers.tmp2 → p ≠ Registers.tmp3 →
    t p = s p

private theorem crtSearch (s : UserFile) (n lower T : ℕ)
    (lo : s Registers.lower = lower) (out : s Registers.output = T)
    (m5 : s Registers.mod5 = modulus5 n) (m7 : s Registers.mod7 = modulus7 n)
    (r7 : s Registers.r7 = residue7 n)
    (residue : T % modulus5 n = residue5 n) (atMost : T ≤ leastExponent n lower) :
    ∃ t, Run (Labels.increase, s) (Labels.accepted, t) ∧ SameCRTFrame s t ∧
      t Registers.output = leastExponent n lower := by
  have diff (a b : ℕ) : a - b + (b - a) = 0 ↔ a = b := by omega
  by_cases eq : T = leastExponent n lower
  · have spec := leastExponent_spec n lower
    have specLower := spec.1
    have positive : T - lower ≠ 0 := by omega
    have good : T % modulus7 n = residue7 n := by rw [eq]; exact spec.2.2
    refine ⟨?_, ?path, ?same, ?out⟩
    case path =>
      source_step 41 [lo, out]
      source_step 42 [positive]
      source_step 43 [out, m7, modulus7_pos n, good]
      source_step 44 [r7, Nat.sub_self]
      source_step 45 [r7, Nat.sub_self]
      source_step 46
      source_step 47 [show (0 : ℕ) = 0 from rfl]
      exact .refl
    case same =>
      intro p hp h1 h2 h3
      simp (disch := assumption) only [Function.update_of_ne]
    case out => exact out.trans eq
  · have less : T < leastExponent n lower := by omega
    have nextLe : T + modulus5 n ≤ leastExponent n lower := by
      apply Nat.ModEq.add_le_of_lt _ less
      exact residue.trans (leastExponent_spec n lower).2.1.symm
    have nextResidue : (T + modulus5 n) % modulus5 n = residue5 n := by
      simpa only [Nat.add_mod_right] using residue
    have pass : ∃ t, Run (Labels.increase, s) (Labels.increase, t) ∧ SameCRTFrame s t ∧
        t Registers.output = T + modulus5 n := by
      by_cases above : lower < T
      · have positive : T - lower ≠ 0 := by omega
        have wrong := crt_lower_test n lower T less residue above
        have notZero : T % modulus7 n - residue7 n + (residue7 n - T % modulus7 n) ≠ 0 :=
          (diff _ _).not.mpr wrong
        refine ⟨?_, ?path, ?same, ?out⟩
        case path =>
          source_step 41 [lo, out]
          source_step 42 [positive]
          source_step 43 [out, m7, modulus7_pos n]
          source_step 44 [r7]
          source_step 45 [r7]
          source_step 46
          source_step 47 [notZero]
          source_step 48 [out, m5]
          source_step 49
          exact .refl
        case same =>
          intro p hp h1 h2 h3
          simp (disch := assumption) only [Function.update_of_ne]
        case out => rfl
      · have zero : T - lower = 0 := by omega
        refine ⟨?_, ?path, ?same, ?out⟩
        case path =>
          source_step 41 [lo, out]
          source_step 42 [zero]
          source_step 48 [out, m5]
          source_step 49
          exact .refl
        case same =>
          intro p hp h1 h2 h3
          simp (disch := assumption) only [Function.update_of_ne]
        case out => rfl
    obtain ⟨t, path, same, nextOut⟩ := pass
    have preserve (p : User) (h₁ : p ≠ Registers.output) (h₂ : p ≠ Registers.tmp)
        (h₃ : p ≠ Registers.tmp2) (h₄ : p ≠ Registers.tmp3) :
        t p = s p := same p h₁ h₂ h₃ h₄
    obtain ⟨v, path', same', vOut⟩ := crtSearch t n lower (T + modulus5 n)
      ((preserve Registers.lower (by decide) (by decide) (by decide) (by decide)).trans lo)
      nextOut
      ((preserve Registers.mod5 (by decide) (by decide) (by decide) (by decide)).trans m5)
      ((preserve Registers.mod7 (by decide) (by decide) (by decide) (by decide)).trans m7)
      ((preserve Registers.r7 (by decide) (by decide) (by decide) (by decide)).trans r7)
      nextResidue nextLe
    exact ⟨v, path.trans path', fun p a b c d => (same' p a b c d).trans (same p a b c d), vOut⟩
termination_by leastExponent n lower - T
decreasing_by have := modulus5_pos n; omega


private theorem TierReady.transportCRT {s t : UserFile} {n index previous remaining : ℕ}
    (h : TierReady s n index previous remaining) (frame : SameCRTFrame s t) :
    TierReady t n index previous remaining := by
  have transfer (p : User) (v : ℕ)
      (hne : p ≠ Registers.output ∧ p ≠ Registers.tmp ∧ p ≠ Registers.tmp2 ∧ p ≠ Registers.tmp3)
      (value : s p = v) : t p = v :=
    (frame p hne.1 hne.2.1 hne.2.2.1 hne.2.2.2).trans value
  exact ⟨⟨⟨transfer _ _ (by decide) h.one_eq, transfer _ _ (by decide) h.two_eq,
      transfer _ _ (by decide) h.three_eq, transfer _ _ (by decide) h.four_eq,
      transfer _ _ (by decide) h.five_eq, transfer _ _ (by decide) h.seven_eq,
      transfer _ _ (by decide) h.eleven_eq, transfer _ _ (by decide) h.hundred_eq,
      transfer _ _ (by decide) h.thousand_eq⟩,
    transfer _ _ (by decide) h.exponent_eq, transfer _ _ (by decide) h.ell_eq,
    transfer _ _ (by decide) h.index_eq, transfer _ _ (by decide) h.previous_eq⟩,
    transfer _ _ (by decide) h.length_eq, transfer _ _ (by decide) h.remain_eq,
    transfer _ _ (by decide) h.modulus5_eq, transfer _ _ (by decide) h.modulus7_eq,
    transfer _ _ (by decide) h.residue5_eq, transfer _ _ (by decide) h.residue7_eq⟩

private theorem processStation (s : UserFile) (c : Cursor) (index : ℕ)
    (ready : TierReady s c.tier (index + 1) c.previous c.remaining) :
    ∃ t, Run (Labels.nextstation, s) (53, t) ∧
      TierReady t c.tier index c.output (c.remaining - 1) ∧ t Registers.output = c.output := by
  obtain ⟨u, prep, uReady, lower, candidate⟩ := prepareCRT s c (index + 1) ready
  have firstResid := firstResidue_iff c.tier (residue5 c.tier)
  have residue := firstResid.mpr ⟨0, by simp⟩
  have existsStride := firstResidue_iff c.tier c.output
  obtain ⟨stride, step⟩ := existsStride.mp (leastExponent_spec c.tier c.bound).2.1
  have bound : residue5 c.tier ≤ c.output := by omega
  obtain ⟨v, search, same, hx⟩ := crtSearch u c.tier c.bound (residue5 c.tier) lower candidate
    uReady.modulus5_eq uReady.modulus7_eq uReady.residue7_eq residue bound
  have vReady := uReady.transportCRT same
  have next : ∃ t, Run (Labels.accepted, v) (53, t) ∧
      TierReady t c.tier index c.output (c.remaining - 1) ∧ t Registers.output = c.output := by
    refine ⟨?_, ?path, ?ready, ?output⟩
    case path =>
      source_step 50 [hx]
      source_step 51 [vReady.index_eq, vReady.one_eq, Nat.add_sub_cancel]
      source_step 52 [vReady.remain_eq, vReady.one_eq]
      exact .refl
    case ready => exact ⟨⟨⟨vReady.one_eq, vReady.two_eq, vReady.three_eq,
        vReady.four_eq, vReady.five_eq, vReady.seven_eq, vReady.eleven_eq,
        vReady.hundred_eq, vReady.thousand_eq⟩, vReady.exponent_eq, vReady.ell_eq, rfl, rfl⟩,
      vReady.length_eq, rfl, vReady.modulus5_eq, vReady.modulus7_eq, vReady.residue5_eq,
      vReady.residue7_eq⟩
    case output => exact hx
  obtain ⟨t, tail, hready, hout⟩ := next
  exact ⟨t, (prep.trans search).trans tail, hready, hout⟩

/-- The registers at the source program's last selection branch. -/
structure SelectedRegisters (s : UserFile) (c : Cursor) : Prop where
  one_eq : s one = 1
  two_eq : s two = 2
  four_eq : s four = 4
  ell_eq : s Registers.ell = ell c.tier
  output_eq : s Registers.output = c.output
  remain_eq : s Registers.remain = c.remaining - 1

private theorem proceedStation (s : UserFile) (c : Cursor) (i : ℕ) (positive : 0 < c.remaining)
    (ready : TierReady s c.tier (i + 1) c.output (c.remaining - 1)) :
    ∃ t, Run (53, s) (Labels.nextstation, t) ∧
      TierReady t c.advance.tier (i + 1) c.advance.previous c.advance.remaining := by
  have index : s Registers.i ≠ 0 := by rw [ready.index_eq]; omega
  by_cases last : c.remaining = 1
  · have left : s Registers.remain = 0 := by rw [ready.remain_eq, last]
    have ellNext : ell c.tier + 1 = ell (c.tier + 1) := by unfold ell; omega
    have pre : ∃ u, Run (53, s) (Labels.newlength, u) ∧ Header u (c.tier + 1) (i + 1) c.output := by
      refine ⟨?_, ?path, ?head⟩
      case path =>
        source_step 53 [index]
        source_step 54 [left]
        source_step 56 [ready.ell_eq, ready.one_eq, ellNext]
        source_step 57
        exact .refl
      case head => exact ⟨⟨ready.one_eq, ready.two_eq, ready.three_eq, ready.four_eq,
          ready.five_eq, ready.seven_eq, ready.eleven_eq, ready.hundred_eq, ready.thousand_eq⟩,
        ready.exponent_eq, rfl, ready.index_eq, ready.previous_eq⟩
    obtain ⟨u, lengthPath, head⟩ := pre
    obtain ⟨t, path, ht⟩ := initializeTier u (c.tier + 1) (i + 1) c.output head
    rw [Cursor.advance_next last]
    exact ⟨t, lengthPath.trans path, ht⟩
  · have left : s Registers.remain ≠ 0 := by rw [ready.remain_eq]; omega
    rw [Cursor.advance_same last]
    refine ⟨s, ?_, ready⟩
    source_step 53 [index]
    source_step 54 [left]
    source_step 55
    exact .refl

private theorem advanceToSelected (s : UserFile) (j i : ℕ)
    (ready : TierReady s (cursor j).tier (i + 1) (cursor j).previous (cursor j).remaining) :
    ∃ t, Run (Labels.nextstation, s) (Labels.selected, t) ∧
      SelectedRegisters t (cursor (j + i)) := by
  induction i generalizing j s with
  | zero =>
    obtain ⟨t, path, h, ht⟩ := processStation s (cursor j) 0 ready
    have finish : Run (53, t) (Labels.selected, t) := by
      source_step 53 [h.index_eq, show (0 : ℕ) = 0 by rfl]
      exact .refl
    exact ⟨t, path.trans finish, h.one_eq, h.two_eq, h.four_eq, h.ell_eq, ht, h.remain_eq⟩
  | succ i ih =>
    obtain ⟨t, path, h, _⟩ := processStation s (cursor j) (i + 1) ready
    obtain ⟨u, path', hu⟩ := proceedStation t (cursor j) i (cursor_position j).1 h
    rw [← cursor_succ] at hu
    obtain ⟨v, main, out⟩ := ih u (j + 1) hu
    rw [show j + (i + 1) = j + 1 + i by omega]
    exact ⟨v, (path.trans path').trans main, out⟩

/-- The emitted source recovers the positive index from its seed, counts earlier
stations without running tapes, and reaches selection with the prescribed
length and the successive least CRT exponent. -/
theorem sourceSelection_reaches (i : ℕ) :
    ∃ t, Run (sourceSeed (seedExponent (i + 1))) (Labels.selected, t) ∧
      SelectedRegisters t (cursor i) := by
  let seed := (sourceSeed (seedExponent (i + 1))).2
  obtain ⟨s, setupPath, constants, idx, pwr, target⟩ := setup seed
  have target' : s Registers.target = 7 ^ seedExponent (i + 1) := by
    simpa only [seed, sourceSeed, ite_true] using target
  obtain ⟨u, find, fixed, index⟩ := findIndex (i + 1) 0 (by omega) s constants idx pwr target'
  obtain ⟨v, begin, header⟩ := findSetup u (i + 1) fixed index
  obtain ⟨w, tier, ready⟩ := initializeTier v 0 (i + 1) 0 header
  have ready' : TierReady w (cursor 0).tier (i + 1) (cursor 0).previous (cursor 0).remaining := by
    simpa only [cursor_zero, firstCursor] using ready
  obtain ⟨t, remaining, selected⟩ := advanceToSelected w 0 i ready'
  exact ⟨t, (((setupPath.trans find).trans begin).trans tier).trans remaining, by simpa only [Nat.zero_add] using selected⟩


end StationSource
end LocalField

