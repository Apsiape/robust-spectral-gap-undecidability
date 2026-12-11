import ChainGap.Machine
import RobustGap.Diag
import Mathlib.Computability.Primrec.List
import Mathlib.Data.Nat.Size

/-! Fixed-width instruction packing for the manuscript's blank-input machine. -/
namespace ChainGap
open RobustGap

def attachPrefix : ℕ → ℕ → ℕ
  | 0, x => 2 * x
  | t + 1, x => 2 * attachPrefix t x + 1

theorem prefixRecovers (x t fuel : ℕ) (h : t ≤ fuel) :
    splitProgram fuel (attachPrefix t x) = (t+1,x) := by
  induction t generalizing fuel with
  | zero =>
    cases fuel <;> simp [splitProgram, attachPrefix, Nat.mul_mod]
  | succ t ih =>
    cases fuel with
    | zero => omega
    | succ fuel =>
      have ha (a : ℕ) : (2*a+1)/2 = a := by omega
      have hb (a : ℕ) : (2*a+1)%2 ≠ 0 := by omega
      simp [splitProgram, attachPrefix, ha, hb, ih fuel (by omega)]

theorem prefixFits (x t : ℕ) : t ≤ (attachPrefix t x).size := by
  induction t with
  | zero => omega
  | succ t ih =>
    have eq : attachPrefix (t+1) x = Nat.bit true (attachPrefix t x) := by
      simp [attachPrefix, Nat.bit]
    rw [eq, Nat.size_bit]
    · omega
    · rw [← eq, attachPrefix]
      omega

theorem decodePrefix (x t : ℕ) :
    decodeProgram (attachPrefix t x) = (t+1,x) :=
  prefixRecovers _ _ _ (prefixFits _ _)

def instructionWord (t op a b : ℕ) : ℕ :=
  op + 8 * (a + 2 ^ t * b)

def digitList (base : ℕ) : List ℕ → ℕ
  | [] => 0
  | d :: ds => d + base * digitList base ds

theorem digitList_reads (w : ℕ) (ds : List ℕ) (p : ℕ)
    (h : ∀ d ∈ ds, d < 2 ^ w) :
    bits (digitList (2 ^ w) ds) (p*w) w = ds.getD p 0 := by
  induction ds generalizing p with
  | nil => simp [bits, digitList]
  | cons d ds ih =>
    cases p with
    | zero =>
      have hd := h d (by simp)
      simp [bits, digitList, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hd]
    | succ p =>
      have hd := h d (by simp)
      have hh : ∀ x ∈ ds, x < 2 ^ w := fun x hx => h x (by simp [hx])
      have divided : (d + 2 ^ w * digitList (2 ^ w) ds) / 2 ^ w = digitList (2 ^ w) ds := by
        rw [Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hd, zero_add]
      have shift : (p + 1) * w = w + p * w := by ring
      simp only [bits, digitList, shift, pow_add, ← Nat.div_div_eq_div_mul, divided,
        List.getD_eq_getElem?_getD, List.getElem?_cons_succ]
      simpa only [bits, List.getD_eq_getElem?_getD] using ih p hh

theorem instructionWord_bound (t op a b : ℕ) (ho : op < 8)
    (ha : a < 2 ^ t) (hb : b < 2 ^ t) :
    instructionWord t op a b < 2 ^ (3 + 2*t) := by
  have h := Nat.mul_lt_mul_of_pos_left hb (show 0 < 2 ^ t by positivity)
  rw [show 3 + 2 * t = 3 + (t+t) by omega, pow_add, pow_add, show (2:ℕ)^3=8 by decide]
  unfold instructionWord
  have hb' : b + 1 ≤ 2 ^ t := by omega
  have hbb := Nat.mul_le_mul_left (2^t) hb'
  rw [Nat.mul_add, Nat.mul_one] at hbb
  omega

theorem instructionFields (t op a b : ℕ) (ho : op < 8)
    (ha : a < 2 ^ t) (hb : b < 2 ^ t) :
    bits (instructionWord t op a b) 0 3 = op ∧
    bits (instructionWord t op a b) 3 t = a ∧
    bits (instructionWord t op a b) (3 + t) t = b := by
  have h8 : (instructionWord t op a b) / 8 = a + 2^t*b := by
    unfold instructionWord
    rw [Nat.add_mul_div_left _ _ (by decide), Nat.div_eq_of_lt ho, zero_add]
  have ht : (a + 2^t*b) / 2^t = b := by
    rw [Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt ha, zero_add]
  constructor
  · simp [bits, instructionWord, Nat.mod_eq_of_lt ho]
  · constructor
    · unfold bits
      rw [show (2:ℕ)^3 = 8 by decide, h8, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha]
    · unfold bits
      rw [pow_add, ← Nat.div_div_eq_div_mul, show (2:ℕ)^3 = 8 by decide, h8, ht, Nat.mod_eq_of_lt hb]

/-- A prefix of p increment instructions installs the requested initial
counter. A finite program follows it, with relative instruction labels. -/
def numeral (p pc : ℕ) (body : List (ℕ × ℕ × ℕ)) (entry : ℕ) : ℕ × ℕ × ℕ :=
  if pc < p then (1, if pc + 1 = p then p + entry else pc + 1, 0)
  else
    let (op, a, b) := body.getD (pc-p) (0,0,0)
    (op, p+a, p+b)

def assemble (body : List (ℕ × ℕ × ℕ)) (entry p : ℕ) : ℕ :=
  let t := p + body.length + 2
  let ds := (List.range (p + body.length)).map fun pc =>
    let (op,a,b) := numeral p pc body entry
    instructionWord t op a b
  attachPrefix (t-1) (digitList (2 ^ (3 + 2*t)) ds)

private theorem rawNumeral_bound (body : List (ℕ × ℕ × ℕ)) (entry p pc : ℕ)
    (he : entry < body.length)
    (legal : ∀ d ∈ body, d.1 < 8 ∧ d.2.1 < body.length ∧ d.2.2 < body.length) :
    let d := numeral p pc body entry
    d.1 < 8 ∧ d.2.1 < 2 ^ (p + body.length + 2) ∧ d.2.2 < 2 ^ (p + body.length + 2) := by
  have big : p + body.length + 2 < 2 ^ (p + body.length + 2) := Nat.lt_two_pow_self
  by_cases hp : pc < p
  · simp only [numeral, ite_eq_left hp]
    split_ifs <;> omega
  · simp only [numeral, ite_eq_right hp]
    rcases e : body[pc-p]? with _ | d
    · simp only [List.getD_eq_getElem?_getD, e, Option.getD_none]
      omega
    · have hd := legal d (List.mem_of_getElem? e)
      rcases d with ⟨op,a,b⟩
      simp only [List.getD_eq_getElem?_getD, e, Option.getD_some] at *
      omega

def numericInstr (op a b : ℕ) : CMInstr ℕ :=
  match op with
  | 1 => .incA a | 2 => .incB a | 3 => .decA a b | 4 => .decB a b | _ => .accept

theorem assemble_reads (body : List (ℕ × ℕ × ℕ)) (entry p pc : ℕ)
    (he : entry < body.length) (hpc : pc < p + body.length)
    (legal : ∀ d ∈ body, d.1 < 8 ∧ d.2.1 < body.length ∧ d.2.2 < body.length) :
    let d := numeral p pc body entry
    counterInstr (assemble body entry p) pc = numericInstr d.1 d.2.1 d.2.2 := by
  let t := p + body.length + 2
  let d := numeral p pc body entry
  let ds := (List.range (p + body.length)).map fun pc =>
    let v := numeral p pc body entry
    instructionWord t v.1 v.2.1 v.2.2
  have e : t - 1 + 1 = t := by dsimp [t]
  have hds : ∀ x ∈ ds, x < 2 ^ (3 + 2*t) := by
    intro x hx
    obtain ⟨i, _, hi⟩ := List.mem_map.mp hx
    obtain ⟨h₀,h₁,h₂⟩ := rawNumeral_bound body entry p i he legal
    rw [← hi]
    exact instructionWord_bound _ _ _ _ h₀ h₁ h₂
  have read := digitList_reads (3 + 2*t) ds pc hds
  have hr : ds.getD pc 0 = instructionWord t d.1 d.2.1 d.2.2 := by
    simp [ds, d, List.getD_eq_getElem?_getD, hpc]
  rw [hr] at read
  obtain ⟨h₀,h₁,h₂⟩ := rawNumeral_bound body entry p pc he legal
  have fields := instructionFields t d.1 d.2.1 d.2.2 h₀ h₁ h₂
  have hbits (shift width : ℕ) (hw : shift + width ≤ 3 + 2*t) :
      bits (digitList (2 ^ (3 + 2*t)) ds) (pc * (3 + 2*t) + shift) width =
        bits (instructionWord t d.1 d.2.1 d.2.2) shift width := by
    rw [← read]
    unfold bits
    rw [show 2 ^ (pc * (3 + 2*t) + shift) =
      2 ^ (pc * (3 + 2*t)) * 2 ^ shift from pow_add _ _ _, ← Nat.div_div_eq_div_mul]
    have eq : 2 ^ (3 + 2*t) = 2 ^ shift * 2 ^ width * 2 ^ (3 + 2*t - (shift + width)) := by
      rw [← pow_add, ← pow_add]
      congr 1
      omega
    rw [Nat.mul_assoc] at eq
    conv_rhs => rw [eq, Nat.mod_mul_right_div_self, Nat.mod_mul_right_mod]
    rw [← eq]
  unfold counterInstr assemble
  change (let (t', payload) := decodeProgram (attachPrefix (t-1) (digitList (2^(3+2*t)) ds))
    let offset := pc * (3+2*t')
    numericInstr (bits payload offset 3) (bits payload (offset+3) t')
      (bits payload (offset+3+t') t')) = _
  rw [decodePrefix, e]
  dsimp only
  have hob := hbits 0 3 (by omega)
  rw [Nat.add_zero] at hob
  rw [add_assoc, hob, hbits 3 t (by omega),
    hbits (3+t) t (by omega), fields.1, fields.2.1, fields.2.2]

private theorem attachPrefix_primrec : Primrec₂ attachPrefix := by
  have h₀ := Primrec.nat_mul.comp (Primrec.const 2) (Primrec.id : Primrec (id : ℕ → ℕ))
  have h₁ : Primrec₂ (fun (_ : ℕ) (s : ℕ × ℕ) => 2 * s.2 + 1) :=
    (Primrec.succ.comp (Primrec.nat_mul.comp (Primrec.const 2)
      (Primrec.snd.comp Primrec.snd))).to₂
  have h := ((Primrec.nat_rec h₀ h₁).to₂.comp Primrec.snd Primrec.fst).to₂
  refine h.of_eq fun t x => ?_
  induction t with
  | zero => rfl
  | succ t ih =>
    change 2 * _ + 1 = 2 * attachPrefix t x + 1
    rw [← ih]

theorem assemble_primrec (body : List (ℕ × ℕ × ℕ)) (entry : ℕ) :
    Primrec (assemble body entry) := by
  let t (p : ℕ) := p + body.length + 2
  let baseSize (p : ℕ) := 2 ^ (3 + 2*t p)
  have ht : Primrec t := Primrec.nat_add.comp
    (Primrec.nat_add.comp Primrec.id (Primrec.const body.length)) (Primrec.const 2)
  have hb : Primrec baseSize := primrec_pow.comp (Primrec.const 2) (Primrec.nat_add.comp
    (Primrec.const 3) (Primrec.nat_mul.comp (Primrec.const 2) ht))
  have hn : Primrec₂ (fun p pc => numeral p pc body entry) := by
    have hlt : Primrec (fun a : ℕ × ℕ => decide (a.2 < a.1)) :=
      (Primrec.nat_lt.comp Primrec.snd Primrec.fst).decide
    have hs := Primrec.succ.comp (Primrec.snd : Primrec (Prod.snd : ℕ × ℕ → ℕ))
    have hstart := Primrec.nat_add.comp (Primrec.fst : Primrec (Prod.fst : ℕ × ℕ → ℕ)) (Primrec.const entry)
    have hnext := Primrec.cond (Primrec.beq.comp hs Primrec.fst) hstart hs
    have hrow := (Primrec.list_getD (0,0,0)).comp (Primrec.const body)
        (Primrec.nat_sub.comp Primrec.snd Primrec.fst)
    have hrow₁ := Primrec.fst.comp hrow
    have hrow₂ := Primrec.snd.comp hrow
    refine (Primrec.cond hlt ((Primrec.const 1).pair (hnext.pair (Primrec.const 0)))
      (hrow₁.pair ((Primrec.nat_add.comp Primrec.fst (Primrec.fst.comp hrow₂)).pair
        (Primrec.nat_add.comp Primrec.fst (Primrec.snd.comp hrow₂))))).to₂.of_eq ?_
    intro p pc
    by_cases h : pc < p <;> simp [numeral, h]
  have hfields := hn.comp (Primrec.fst : Primrec (Prod.fst : ℕ × ℕ → ℕ)) Primrec.snd
  have ha := Primrec.fst.comp (Primrec.snd.comp hfields)
  have hc := Primrec.snd.comp (Primrec.snd.comp hfields)
  have hpow := primrec_pow.comp (Primrec.const 2) (ht.comp
    (Primrec.fst : Primrec (Prod.fst : ℕ × ℕ → ℕ)))
  have hword := (Primrec.nat_add.comp (Primrec.fst.comp hfields)
    (Primrec.nat_mul.comp (Primrec.const 8)
      (Primrec.nat_add.comp ha (Primrec.nat_mul.comp hpow hc)))).to₂
  have hlist := Primrec.list_map
    (Primrec.list_range.comp (Primrec.nat_add.comp Primrec.id (Primrec.const body.length))) hword
  have hfold := Primrec.list_foldr hlist (Primrec.const 0)
    ((Primrec.nat_add.comp (Primrec.fst.comp Primrec.snd)
      (Primrec.nat_mul.comp (hb.comp Primrec.fst) (Primrec.snd.comp Primrec.snd))).to₂)
  refine (attachPrefix_primrec.comp (Primrec.nat_sub.comp ht (Primrec.const 1)) hfold).of_eq ?_
  intro p
  unfold assemble
  congr 1
  change ((List.range (p + body.length)).map (fun pc =>
    let v := numeral p pc body entry
    instructionWord (t p) v.1 v.2.1 v.2.2)).foldr
      (fun b s => b + baseSize p * s) 0 = _
  generalize (List.range (p + body.length)).map (fun pc =>
    let v := numeral p pc body entry
    instructionWord (t p) v.1 v.2.1 v.2.2) = ds
  induction ds with
  | nil => rfl
  | cons d ds ih => simp only [List.foldr_cons, digitList, ih, baseSize, t]

end ChainGap
