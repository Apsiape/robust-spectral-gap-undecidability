import ChainGap.QueryLifting

/-! The compiler's little-endian binary fields. Using the same codec for
a site and for a window makes each round trip independent of its width. -/
namespace ChainGap

def fieldGet (x offset width : ℕ) : ℕ := x / 2 ^ offset % 2 ^ width

theorem fieldGet_bits (x offset width : ℕ) :
    (x >>> offset) &&& ((1 <<< width) - 1) = fieldGet x offset width := by
  rw [Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq, one_mul, Nat.and_two_pow_sub_one_eq_mod,
    fieldGet]

def FieldTuple : List ℕ → Type
  | [] => Unit
  | width :: rest => Fin (2 ^ width) × FieldTuple rest

def fieldEncode : (layout : List ℕ) → FieldTuple layout → ℕ
  | [], _ => 0
  | width :: rest, (low, high) => low.val + 2 ^ width * fieldEncode rest high

def fieldDecode : (layout : List ℕ) → ℕ → FieldTuple layout
  | [], _ => ()
  | width :: rest, x =>
    (⟨x % 2 ^ width, Nat.mod_lt _ (by positivity)⟩, fieldDecode rest (x / 2 ^ width))

theorem fieldEncode_bound (layout : List ℕ) (fields : FieldTuple layout) :
    fieldEncode layout fields < 2 ^ layout.sum := by
  induction layout with
  | nil => simp [fieldEncode]
  | cons width rest ih =>
    change fields.1.val + 2 ^ width * fieldEncode rest fields.2 < 2 ^ (width + rest.sum)
    rw [pow_add]
    have tail := ih fields.2
    have head := fields.1.isLt
    have step := Nat.mul_le_mul_left (2 ^ width)
      (show fieldEncode rest fields.2 + 1 ≤ 2 ^ rest.sum by omega)
    rw [Nat.mul_add, Nat.mul_one] at step
    omega

theorem fieldDecode_encode (layout : List ℕ) (fields : FieldTuple layout) :
    fieldDecode layout (fieldEncode layout fields) = fields := by
  induction layout with
  | nil => cases fields; rfl
  | cons width rest ih =>
    obtain ⟨low, high⟩ := fields
    have positive : 0 < (2 : ℕ) ^ width := by positivity
    change (⟨(low.val + 2 ^ width * fieldEncode rest high) % 2 ^ width, _⟩,
      fieldDecode rest ((low.val + 2 ^ width * fieldEncode rest high) / 2 ^ width)) =
      (low, high)
    apply Prod.ext
    · apply Fin.ext
      change (low.val + 2 ^ width * fieldEncode rest high) % 2 ^ width = low.val
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt low.isLt]
    · change fieldDecode rest ((low.val + 2 ^ width * fieldEncode rest high) / 2 ^ width) = high
      rw [Nat.add_mul_div_left _ _ positive, Nat.div_eq_of_lt low.isLt, zero_add, ih]

theorem fieldEncode_decode (layout : List ℕ) (x : ℕ) (bound : x < 2 ^ layout.sum) :
    fieldEncode layout (fieldDecode layout x) = x := by
  induction layout generalizing x with
  | nil =>
    simp only [List.sum_nil, pow_zero] at bound
    simpa only [fieldEncode] using show 0 = x by omega
  | cons width rest ih =>
    have positive : 0 < (2 : ℕ) ^ width := by positivity
    have tail : x / 2 ^ width < 2 ^ rest.sum := by
      apply (Nat.div_lt_iff_lt_mul positive).2
      simpa only [List.sum_cons, pow_add, Nat.mul_comm] using bound
    change x % 2 ^ width + 2 ^ width * fieldEncode rest (fieldDecode rest (x / 2 ^ width)) = x
    rw [ih _ tail, Nat.mod_add_div]

/-- Decode in-range register layouts and encode them into the corresponding
finite word type. -/
def fieldCodec (layout : List ℕ) : FieldTuple layout ≃ Fin (2 ^ layout.sum) where
  toFun fields := ⟨fieldEncode layout fields, fieldEncode_bound layout fields⟩
  invFun word := fieldDecode layout word.val
  left_inv := fieldDecode_encode layout
  right_inv word := Fin.ext (fieldEncode_decode layout word.val word.isLt)

/-- A simulator column consists of the stated number of consecutive site
labels. Its range agrees with the domain of the matching obligation. -/
def windowLayout (width : ℕ) : List ℕ := List.replicate width siteWidth

theorem windowLayout_bound (width : ℕ) :
    (2 : ℕ) ^ (windowLayout width).sum = simulatorDimension ^ width := by
  simp only [windowLayout, List.sum_replicate, nsmul_eq_mul, simulatorDimension, ← pow_mul]
  congr 1
  exact Nat.mul_comm _ _

theorem packedColumn_roundTrip (width column : ℕ) (bound : column < simulatorDimension ^ width) :
    fieldEncode (windowLayout width) (fieldDecode (windowLayout width) column) = column := by
  apply fieldEncode_decode
  rwa [windowLayout_bound]

/-- The fields preserved by the Python label editor are followed by kind,
owner, group, parked bit, padding, parameter, phase, head data and padding. -/
def levelOneSiteLayout : List ℕ :=
  [3 * 43024 + 4, 3, 9, 2, 1, 43024 - 19, 43024, 4 * 43024, 3 * 43024, 4 * 43024]

theorem levelOneSiteLayout_sum : levelOneSiteLayout.sum = siteWidth := by
  decide

theorem packedSite_roundTrip (label : ℕ) (bound : label < simulatorDimension) :
    fieldEncode levelOneSiteLayout (fieldDecode levelOneSiteLayout label) = label := by
  apply fieldEncode_decode
  simpa only [levelOneSiteLayout_sum, simulatorDimension] using bound

/-- On a fitted splice the untouched highest site remains in place. This
is the term used by the width-three and width-four branches of the rule. -/
def splicePackedWindow (width original replacement : ℕ) : ℕ :=
  original % simulatorDimension + simulatorDimension * replacement +
    simulatorDimension ^ (width - 1) * (original / simulatorDimension ^ (width - 1))

theorem splicePackedWindow_bound (width original replacement : ℕ) (hw : 2 ≤ width)
    (hX : original < simulatorDimension ^ width)
    (hY : replacement < simulatorDimension ^ (width - 2)) :
    splicePackedWindow width original replacement < simulatorDimension ^ width := by
  let base := simulatorDimension
  change replacement < base ^ (width - 2) at hY
  have hb : 0 < base := by unfold base simulatorDimension; positivity
  have hlast : original / base ^ (width - 1) < base :=
    (Nat.div_lt_iff_lt_mul (by positivity)).2 (by
      rw [← pow_succ', show width - 1 + 1 = width by omega]
      exact hX)
  have head := Nat.mod_lt original hb
  have hcut : original % base + base * replacement < base ^ (width - 1) := by
    have step := Nat.mul_le_mul_left base
      (show replacement + 1 ≤ base ^ (width - 2) by omega)
    rw [Nat.mul_add, Nat.mul_one, ← pow_succ', show width - 2 + 1 = width - 1 by omega] at step
    omega
  have step := Nat.mul_le_mul_left (base ^ (width - 1))
    (show original / base ^ (width - 1) + 1 ≤ base by omega)
  rw [Nat.mul_add, Nat.mul_one, ← pow_succ, show width - 1 + 1 = width by omega] at step
  change original % base + base * replacement +
    base ^ (width - 1) * (original / base ^ (width - 1)) < base ^ width
  omega

/-- Replacing the two head bits preserves any decoded field disjoint from
them. The theorem is about the actual packed integer and includes reserved
fields and exterior sites. -/
theorem fieldGet_writeHeadPair_disjoint (label head start width : ℕ) (bits : HeadPair)
    (h₀ : head < start ∨ start + width ≤ head)
    (h₃ : head + 3 < start ∨ start + width ≤ head + 3) :
    fieldGet (writeHeadPair head label bits) start width = fieldGet label start width := by
  apply Nat.eq_of_testBit_eq
  intro index
  unfold fieldGet
  simp only [Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow]
  by_cases low : index < width
  · have away0 : index + start ≠ head := by omega
    have away3 : index + start ≠ head + 3 := by omega
    simp [low, writeHeadPair_testBit, away0, away3]
  · simp [low]

/-- Even the boundary of the largest four-site column fits after shifting
in the four descriptor bits. This is stronger than input-word fit. -/
theorem packedDescriptor_wordRange (width label : ℕ) (hw : width ≤ 4)
    (inRange : label < simulatorDimension ^ width) (bits : Fin 16) :
    16 * label + bits.val < 2 ^ (256 * fieldWidth 1) := by
  have h : 16 * label + bits.val < 16 * (simulatorDimension ^ width) := by
    have next := Nat.mul_le_mul_left 16 (show label + 1 ≤ simulatorDimension ^ width by omega)
    rw [Nat.mul_add, Nat.mul_one] at next
    have hb := bits.isLt
    omega
  apply h.trans_le
  rw [simulatorDimension, show (16 : ℕ) = 2^4 by decide, ← pow_mul, ← pow_add,
    show 256 * fieldWidth 1 = 11014144 by decide]
  apply Nat.pow_le_pow_right (by decide)
  unfold siteWidth
  omega


end ChainGap
