import ChainGap.HeadPair

namespace ChainGap

def packedPartner (f : ℕ → ℕ) (x : ℕ) : ℕ := f x / 16

def packedHadamard (f : ℕ → ℕ) (x : ℕ) : Bool :=
  hadamard (if finalSide (f x) then f x else f (packedPartner f x))

def packedOffEntry (offset : ℕ) (f : ℕ → ℕ) (r c : ℕ) : ℚ :=
  if active (f c) then
    if packedHadamard f c then
      ∑ p : HeadPair,
        if r = writeHeadPair offset (packedPartner f c) p then
          headPairAmplitude p (readHeadPair offset (packedPartner f c))
        else 0
    else if r = packedPartner f c then -1/2 else 0
  else 0

/-- The discrete obligations on decoded moves. The forward and reverse
descriptors have opposite side bits and use the Hadamard bit of the final
endpoint. At a Hadamard turn the stripped partner commutes with replacing
the head bits. -/
structure PackedMatching (offset : ℕ) (f : ℕ → ℕ) (D : ℕ → Prop) : Prop where
  reverse : ∀ x, D x → active (f x) →
    D (packedPartner f x) ∧ active (f (packedPartner f x)) ∧
    packedPartner f (packedPartner f x) = x ∧
    finalSide (f (packedPartner f x)) = !(finalSide (f x))
  fiber : ∀ x, D x → active (f x) → packedHadamard f x → ∀ p : HeadPair,
    let x' := writeHeadPair offset x p
    D x' ∧ active (f x') ∧ packedHadamard f x' ∧
      packedPartner f x' = writeHeadPair offset (packedPartner f x) p

private theorem PackedMatching.bits_unchanged {o : ℕ} {f : ℕ → ℕ} {D : ℕ → Prop}
    (M : PackedMatching o f D) {x : ℕ} (hx : D x) (ha : active (f x))
    (hH : packedHadamard f x) :
    readHeadPair o (packedPartner f x) = readHeadPair o x := by
  have hf := M.fiber x hx ha hH (readHeadPair o x)
  dsimp only at hf
  rw [write_readHeadPair] at hf
  exact (congrArg (readHeadPair o) hf.2.2.2).trans (read_writeHeadPair _ _ _)

theorem PackedMatching.head_fits {o bits : ℕ} {f : ℕ → ℕ} {D : ℕ → Prop}
    (M : PackedMatching o f D) (bound : ∀ x, D x → x < 2^bits)
    {x : ℕ} (hx : D x) (ha : active (f x)) (hH : packedHadamard f x) :
    o + 3 < bits := by
  by_contra! h
  let y := writeHeadPair o x (0,1)
  have hy : D y := (M.fiber x hx ha hH (0,1)).1
  have low : y.testBit (o+3) = false := Nat.testBit_lt_two_pow
    ((bound y hy).trans_le (Nat.pow_le_pow_right (by decide) h))
  have high : y.testBit (o+3) = true := by
    unfold y
    rw [writeHeadPair_testBit, ite_eq_right (by omega : o + 3 ≠ o), ite_eq_left rfl]
    decide
  rw [high] at low
  contradiction

private theorem packedHadamard_reverse {f : ℕ → ℕ} {x : ℕ}
    (mate : packedPartner f (packedPartner f x) = x)
    (side : finalSide (f (packedPartner f x)) = !(finalSide (f x))) :
    packedHadamard f (packedPartner f x) = packedHadamard f x := by
  simp only [packedHadamard, mate, side]
  cases finalSide (f x) <;> rfl

private theorem hadamard_sum (o target r : ℕ) :
    (∑ p : HeadPair, if r = writeHeadPair o target p then
      headPairAmplitude p (readHeadPair o target) else 0) =
      if r = writeHeadPair o target (readHeadPair o r) then
        headPairAmplitude (readHeadPair o r) (readHeadPair o target) else 0 := by
  apply Finset.sum_eq_single (readHeadPair o r)
  · intro p _ hp
    apply ite_eq_right
    intro eq
    apply hp
    exact (read_writeHeadPair o target p).symm.trans (congrArg (readHeadPair o) eq).symm
  · simp

private def plainEdge (f : ℕ → ℕ) (r c : ℕ) : Prop :=
  active (f c) ∧ ¬ packedHadamard f c ∧ r = packedPartner f c

private def hadamardEdge (o : ℕ) (f : ℕ → ℕ) (r c : ℕ) : Prop :=
  active (f c) ∧ packedHadamard f c ∧
    r = writeHeadPair o (packedPartner f c) (readHeadPair o r)

private instance (f : ℕ → ℕ) (r c : ℕ) : Decidable (plainEdge f r c) := by
  unfold plainEdge
  infer_instance

private instance (o : ℕ) (f : ℕ → ℕ) (r c : ℕ) : Decidable (hadamardEdge o f r c) := by
  unfold hadamardEdge
  infer_instance

private theorem offEntry_decompose (o : ℕ) (f : ℕ → ℕ) (r c : ℕ) :
    packedOffEntry o f r c =
      (if plainEdge f r c then -1/2 else 0) +
      (if hadamardEdge o f r c then
        headPairAmplitude (readHeadPair o r) (readHeadPair o (packedPartner f c)) else 0) := by
  by_cases h : active (f c) <;> by_cases h' : packedHadamard f c <;>
    simp [packedOffEntry, plainEdge, hadamardEdge, hadamard_sum, h, h']

private theorem reverse_plain {o : ℕ} {f : ℕ → ℕ} {D : ℕ → Prop}
    (M : PackedMatching o f D) {r c : ℕ} (hc : D c) (edge : plainEdge f r c) :
    plainEdge f c r := by
  obtain ⟨active, noH, rfl⟩ := edge
  obtain ⟨_, hRev, mate, side⟩ := M.reverse c hc active
  exact ⟨hRev, by rw [packedHadamard_reverse mate side]; exact noH, mate.symm⟩

private theorem reverse_hadamard {o : ℕ} {f : ℕ → ℕ} {D : ℕ → Prop}
    (M : PackedMatching o f D) {r c : ℕ} (hc : D c) (edge : hadamardEdge o f r c) :
    hadamardEdge o f c r ∧
      headPairAmplitude (readHeadPair o r) (readHeadPair o (packedPartner f c)) =
        headPairAmplitude (readHeadPair o c) (readHeadPair o (packedPartner f r)) := by
  obtain ⟨active, hasH, hr⟩ := edge
  obtain ⟨hy, hRev, mate, side⟩ := M.reverse c hc active
  have hasHRev : packedHadamard f (packedPartner f c) := by
    rw [packedHadamard_reverse mate side]
    exact hasH
  have ff := M.fiber (packedPartner f c) hy hRev hasHRev (readHeadPair o r)
  dsimp only at ff
  rw [← hr, mate] at ff
  obtain ⟨_, activeR, hasHR, mateR⟩ := ff
  refine ⟨⟨activeR, hasHR, ?_⟩, ?_⟩
  · rw [mateR, write_writeHeadPair, write_readHeadPair]
  · rw [M.bits_unchanged hc active hasH, mateR, read_writeHeadPair, headPairAmplitude_symmetric]

/-- The ordinary and paired-Hadamard terms of a decoded matching are symmetric. -/
theorem packedOffEntry_symmetric (o : ℕ) (f : ℕ → ℕ) (D : ℕ → Prop)
    (M : PackedMatching o f D) (r c : ℕ) (hr : D r) (hc : D c) :
    packedOffEntry o f r c = packedOffEntry o f c r := by
  rw [offEntry_decompose, offEntry_decompose]
  congr 1
  · by_cases h : plainEdge f r c
    · rw [ite_eq_left h, ite_eq_left (reverse_plain M hc h)]
    · rw [ite_eq_right h, ite_eq_right (fun rev => h (reverse_plain M hr rev))]
  · by_cases h : hadamardEdge o f r c
    · obtain ⟨rev, amplitude⟩ := reverse_hadamard M hc h
      rw [ite_eq_left h, ite_eq_left rev, amplitude]
    · rw [ite_eq_right h, ite_eq_right (fun rev => h (reverse_hadamard M hr rev).1)]

end ChainGap
