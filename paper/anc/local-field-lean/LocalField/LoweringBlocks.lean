import LocalField.LoweringMachine

namespace LocalField
namespace Lowering

/-- Straight-line code and the emitted decrement loop. A saturated decrement has
the same successor on both branches. -/
inductive Block where
  | incs (p : Reg) (count : ℕ)
  | sub (p : Reg)
  | seq (a b : Block)
  | loop (p : Reg) (body : Block)

infixr:65 " ;; " => Block.seq

def Block.size : Block → ℕ
  | .incs _ n => n
  | .sub _ => 1
  | .seq a b => a.size + b.size
  | .loop _ b => b.size + 2

private def incRows (p : Reg) (pc : ℕ) : ℕ → List RomOp
  | 0 => []
  | n + 1 => .inc p (pc + 1) :: incRows p (pc + 1) n

@[simp] private theorem incRows_length (p : Reg) (pc n : ℕ) :
    (incRows p pc n).length = n := by
  induction n generalizing pc with
  | zero => rfl
  | succ n ih => simp [incRows, ih]

def Block.rows : Block → ℕ → List RomOp
  | .incs p n, pc => incRows p pc n
  | .sub p, pc => [.dec p (pc + 1) (pc + 1)]
  | .seq a b, pc => a.rows pc ++ b.rows (pc + a.size)
  | .loop p body, pc =>
    .dec p (pc + 1) (pc + body.size + 2) ::
      (body.rows (pc + 1) ++ [.jump pc])

@[simp] theorem Block.rows_length (b : Block) (pc : ℕ) :
    (b.rows pc).length = b.size := by
  induction b generalizing pc with
  | incs p n => simp [Block.rows, Block.size]
  | sub p => rfl
  | seq a b ha hb => simp [Block.rows, Block.size, ha, hb]
  | loop p b ih => simp [Block.rows, Block.size, ih, Nat.add_assoc]

abbrev Fits (code : Array RomOp) (pc : ℕ) (b : Block) := RowsAt code pc (b.rows pc)

theorem Fits.seq {code : Array RomOp} {pc : ℕ} {a b : Block}
    (h : Fits code pc (a ;; b)) : Fits code pc a ∧ Fits code (pc + a.size) b := by
  simpa only [Fits, Block.rows, Block.rows_length] using RowsAt.append.mp h

theorem Fits.loop {code : Array RomOp} {pc : ℕ} {p : Reg} {b : Block}
    (h : Fits code pc (.loop p b)) :
    code[pc]? = some (.dec p (pc + 1) (pc + b.size + 2)) ∧
    Fits code (pc + 1) b ∧ code[pc + 1 + b.size]? = some (.jump pc) := by
  have h' : code[pc]? = some (.dec p (pc + 1) (pc + b.size + 2)) ∧
      RowsAt code (pc + 1) (b.rows (pc + 1) ++ [.jump pc]) := h
  simpa only [RowsAt, Block.rows_length, and_true] using
    And.intro h'.1 (RowsAt.append.mp h'.2)

theorem run_incs {code : Array RomOp} {pc : ℕ} {p : Reg} {n : ℕ}
    (h : Fits code pc (.incs p n)) (s : File) :
    Reaches code (pc, s) (pc + n, write s p (s p + n)) := by
  induction n generalizing pc s with
  | zero => simpa using (Relation.ReflTransGen.refl : Reaches code (pc, s) (pc, s))
  | succ n ih =>
    have rows : code[pc]? = some (.inc p (pc + 1)) ∧ Fits code (pc + 1) (.incs p n) := h
    have path := (Relation.ReflTransGen.single (step_inc rows.1 s)).trans
      (ih rows.2 (write s p (s p + 1)))
    simpa [Nat.succ_eq_add_one, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using path

theorem run_sub {code : Array RomOp} {pc : ℕ} {p : Reg}
    (h : Fits code pc (.sub p)) (s : File) :
    Reaches code (pc, s) (pc + 1, write s p (s p - 1)) := by
  have row : code[pc]? = some (.dec p (pc + 1) (pc + 1)) := h.1
  by_cases hs : s p = 0
  · have e : s p - 1 = s p := by omega
    simpa [e] using Relation.ReflTransGen.single (step_dec_zero row hs)
  · exact .single (step_dec_pos row hs)

theorem run_loop {code : Array RomOp} {pc : ℕ} {p : Reg} {b : Block}
    (h : Fits code pc (.loop p b)) (I : ℕ → File → Prop)
    (count : ∀ n s, I n s → s p = n)
    (body : ∀ n s, I (n + 1) s → ∃ t, I n t ∧
      Reaches code (pc + 1, write s p n) (pc + 1 + b.size, t))
    {n : ℕ} {s : File} (start : I n s) :
    ∃ t, I 0 t ∧ Advances code (pc, s) (pc + b.size + 2, t) := by
  obtain ⟨take, _, back⟩ := h.loop
  induction n generalizing s with
  | zero => exact ⟨s, start, .single (step_dec_zero take (count 0 s start))⟩
  | succ n ih =>
    obtain ⟨t, ht, path⟩ := body n s start
    obtain ⟨u, hu, tail⟩ := ih ht
    have eq := count (n + 1) s start
    have step : Step code (pc, s) (pc + 1, write s p n) := by
      have he : s p - 1 = n := by omega
      simpa only [he] using step_dec_pos take (show s p ≠ 0 by omega)
    exact ⟨u, hu, (Relation.TransGen.head' step (path.tail (step_jump back t))).trans tail⟩

def clear (p : Reg) : Block := .loop p (.incs p 0)
def move (p q : Reg) : Block := .loop p (.incs q 1)
def clone (p q scratch : Reg) : Block :=
  clear q ;; .loop p (.incs q 1 ;; .incs scratch 1) ;; move scratch p
def subFrom (p q : Reg) : Block := .loop q (.sub p)
def addCopy (p q copy scratch : Reg) : Block := clone p copy scratch ;; move copy q
def product (p q out copy scratch : Reg) : Block :=
  clear out ;; .loop p (addCopy q out copy scratch)
def power (p q out temp copy scratch : Reg) : Block :=
  clear out ;; .incs out 1 ;; .loop q (product out p temp copy scratch ;; move temp out)

/-- Extensional register transformations, including the postconditions for
scratch registers used by another lowering block. -/
def moveOut (s : File) (p q : Reg) : File := write (write s p 0) q (s q + s p)

theorem run_clear {code : Array RomOp} {pc : ℕ} {p : Reg}
    (h : Fits code pc (clear p)) (s : File) :
    Advances code (pc, s) (pc + (clear p).size, write s p 0) := by
  let I (n : ℕ) (t : File) := t = write s p n
  obtain ⟨t, rfl, path⟩ := run_loop h I (by rintro n t rfl; simp)
    (by
      intro n t ht
      change t = write s p (n + 1) at ht
      subst t
      exact ⟨write s p n, rfl, by simpa [Block.size] using
        (Relation.ReflTransGen.refl : Reaches code (pc + 1, write s p n)
          (pc + 1, write s p n))⟩)
    (show I (s p) s by simp [I])
  simpa [clear, Block.size, I] using path

theorem run_move {code : Array RomOp} {pc : ℕ} {p q : Reg}
    (h : Fits code pc (move p q)) (ne : p ≠ q) (s : File) :
    Advances code (pc, s) (pc + (move p q).size, moveOut s p q) := by
  let I (n : ℕ) (t : File) := n ≤ s p ∧ t = write (write s p n) q (s q + (s p - n))
  obtain ⟨t, ht, path⟩ := run_loop h I (by rintro n t ⟨_, rfl⟩; simp [ne])
    (by
      rintro n t ⟨hn, rfl⟩
      have rows := h.loop
      have step := run_incs rows.2.1 (write (write (write s p (n + 1)) q
        (s q + (s p - (n + 1)))) p n)
      simp only [write_comm _ ne.symm _ n, write_write, write_same] at step
      have e : s q + (s p - (n + 1)) + 1 = s q + (s p - n) := by omega
      rw [e] at step
      refine ⟨_, ⟨by omega, rfl⟩, ?_⟩
      simpa only [Block.size, write_comm _ ne.symm _ n, write_write] using step)
    (show I (s p) s by simp [I])
  simpa [move, Block.size, moveOut, I, ht.2] using path

theorem run_clone {code : Array RomOp} {pc : ℕ} {p q scratch : Reg}
    (h : Fits code pc (clone p q scratch))
    (pq : p ≠ q) (ps : p ≠ scratch) (qs : q ≠ scratch)
    (s : File) (zero : s scratch = 0) :
    Advances code (pc, s) (pc + (clone p q scratch).size, write s q (s p)) := by
  obtain ⟨clr, mid⟩ := h.seq
  obtain ⟨copy, back⟩ := mid.seq
  let atCopy := pc + (clear q).size
  let I (n : ℕ) (t : File) := n ≤ s p ∧
    t = write (write (write s p n) q (s p - n)) scratch (s p - n)
  obtain ⟨t, ht, path⟩ := run_loop copy I
    (by rintro n t ⟨_, rfl⟩; simp [pq, ps])
    (by
      rintro n t ⟨hn, rfl⟩
      have rows := copy.loop.2.1.seq
      have step := (run_incs rows.1 (write
        (write (write (write s p (n + 1)) q (s p - (n + 1))) scratch (s p - (n + 1))) p n)).trans
        (run_incs rows.2 _)
      simp only [write_comm _ ps.symm _ n, write_comm _ pq.symm _ n,
        write_write, write_other _ qs, write_same] at step
      rw [write_comm _ qs.symm, write_write, write_write] at step
      have e : s p - (n + 1) + 1 = s p - n := by omega
      simp only [write_same, e] at step
      refine ⟨_, ⟨by omega, rfl⟩, ?_⟩
      simpa only [Block.size, Nat.add_assoc, write_comm _ ps.symm _ n,
        write_comm _ pq.symm _ n, write_write] using step)
    (show I (s p) (write s q 0) by
      simp only [I, le_refl, write_self, Nat.sub_self, true_and]
      rw [write_comm _ qs, ← zero, write_self])
  have endCopy := run_move back ps.symm t
  have e : moveOut t scratch p = write s q (s p) := by
    rw [ht.2]
    simp only [moveOut, Nat.sub_zero, write_write, write_other _ ps, write_other _ pq,
      write_same, Nat.zero_add]
    rw [write_comm _ ps.symm, write_comm _ pq.symm, write_write, write_self,
      write_comm _ qs, ← zero, write_self]
  rw [e] at endCopy
  have start := run_clear clr s
  have path' : Advances code (atCopy, write s q 0)
      (atCopy + (Block.loop p (.incs q 1 ;; .incs scratch 1)).size, t) := by
    simpa [atCopy, Block.size, Nat.add_assoc] using path
  simpa [clone, Block.size, Nat.add_assoc] using start.trans (path'.trans endCopy)

theorem run_subFrom {code : Array RomOp} {pc : ℕ} {p q : Reg}
    (h : Fits code pc (subFrom p q)) (ne : p ≠ q) (s : File) :
    Advances code (pc, s) (pc + (subFrom p q).size,
      write (write s q 0) p (s p - s q)) := by
  let I (n : ℕ) (t : File) := n ≤ s q ∧ t = write (write s q n) p (s p - (s q - n))
  obtain ⟨t, ht, path⟩ := run_loop h I
    (by rintro n t ⟨_, rfl⟩; simp [ne.symm])
    (by
      rintro n t ⟨hn, rfl⟩
      have step := run_sub h.loop.2.1
        (write (write (write s q (n + 1)) p (s p - (s q - (n + 1)))) q n)
      simp only [write_comm _ ne _ n, write_write, write_same, write_other _ ne] at step
      have e : s p - (s q - (n + 1)) - 1 = s p - (s q - n) := by omega
      rw [e] at step
      refine ⟨_, ⟨by omega, rfl⟩, ?_⟩
      simpa only [Block.size, write_comm _ ne _ n, write_write] using step)
    (show I (s q) s by simp [I])
  simpa [subFrom, Block.size, ht.2] using path

theorem run_addCopy {code : Array RomOp} {pc : ℕ} {p q c h : Reg}
    (fits : Fits code pc (addCopy p q c h))
    (pc' : p ≠ c) (ph : p ≠ h) (ch : c ≠ h) (cq : c ≠ q)
    (s : File) (hc : s c = 0) (hh : s h = 0) :
    Advances code (pc, s) (pc + (addCopy p q c h).size, write s q (s q + s p)) := by
  obtain ⟨capture, transfer⟩ := fits.seq
  have h1 := run_clone capture pc' ph ch s hh
  have h2 := run_move transfer cq (write s c (s p))
  have e : moveOut (write s c (s p)) c q = write s q (s q + s p) := by
    simp [moveOut, cq.symm, ← hc]
  rw [e] at h2
  simpa [addCopy, Block.size, Nat.add_assoc] using h1.trans h2

theorem run_product {code : Array RomOp} {pc : ℕ} {p q out c h : Reg}
    (fits : Fits code pc (product p q out c h))
    (pq : p ≠ q) (po : p ≠ out) (pc' : p ≠ c) (ph : p ≠ h)
    (qo : q ≠ out) (qc : q ≠ c) (qh : q ≠ h) (oc : out ≠ c) (oh : out ≠ h)
    (ch : c ≠ h) (s : File) (hc : s c = 0) (hh : s h = 0) :
    Advances code (pc, s)
      (pc + (product p q out c h).size, write (write s p 0) out (s p * s q)) := by
  obtain ⟨clr, loop⟩ := fits.seq
  let I (n : ℕ) (t : File) := n ≤ s p ∧ t = write (write s p n) out ((s p - n) * s q)
  obtain ⟨t, ht, path⟩ := run_loop loop I
    (by rintro n t ⟨_, rfl⟩; simp [po])
    (by
      rintro n t ⟨hn, rfl⟩
      have n' : s p - n = (s p - (n + 1)) + 1 := by omega
      have step := run_addCopy loop.loop.2.1 qc qh ch oc.symm
        (write (write (write s p (n + 1)) out ((s p - (n + 1)) * s q)) p n)
        (by simp [pc'.symm, oc.symm, hc]) (by simp [ph.symm, oh.symm, hh])
      simp only [write_comm _ po.symm _ n, write_write, write_same,
        write_other _ qo, write_other _ pq.symm] at step
      refine ⟨write (write s p n) out ((s p - n) * s q), ⟨by omega, rfl⟩, ?_⟩
      simpa only [write_comm _ po.symm _ n, write_write, n', Nat.add_mul, Nat.one_mul]
        using step.to_reflTransGen)
    (show I (s p) (write s out 0) by simp [I])
  have start := run_clear clr s
  simp only [I, Nat.sub_zero] at ht
  rw [ht.2] at path
  simpa [product, Block.size, Nat.add_assoc] using start.trans path

theorem run_power {code : Array RomOp} {pc : ℕ} {p q out temp c h : Reg}
    (fits : Fits code pc (power p q out temp c h))
    (pq : p ≠ q) (po : p ≠ out) (pt : p ≠ temp) (pc' : p ≠ c) (ph : p ≠ h)
    (qo : q ≠ out) (qt : q ≠ temp) (qc : q ≠ c) (qh : q ≠ h)
    (ot : out ≠ temp) (oc : out ≠ c) (oh : out ≠ h)
    (tc : temp ≠ c) (th : temp ≠ h) (ch : c ≠ h)
    (s : File) (hc : s c = 0) (hh : s h = 0) :
    Advances code (pc, s) (pc + (power p q out temp c h).size,
      write (write (write s q 0) out (s p ^ s q)) temp (if s q = 0 then s temp else 0)) := by
  obtain ⟨clr, rest⟩ := fits.seq
  obtain ⟨one, lp⟩ := rest.seq
  let I (n : ℕ) (t : File) := n ≤ s q ∧
    t = write (write (write s q n) out (s p ^ (s q - n))) temp (if n = s q then s temp else 0)
  have first : Advances code (pc, s)
      (pc + (clear out).size + (Block.incs out 1).size, write s out 1) := by
    have hstep := step_inc one.1 (write s out 0)
    simpa only [write_same, write_write, Block.size] using (run_clear clr s).tail hstep
  obtain ⟨t, ht, path⟩ := run_loop lp I
    (by rintro n t ⟨_, rfl⟩; simp [qo, qt])
    (by
      rintro n t ⟨hn, rfl⟩
      obtain ⟨prodRows, moveRows⟩ := lp.loop.2.1.seq
      let input := write (write (write s q n) out (s p ^ (s q - (n + 1)))) temp
        (if n + 1 = s q then s temp else 0)
      have ein : write (write (write (write s q (n + 1)) out (s p ^ (s q - (n + 1))))
          temp (if n + 1 = s q then s temp else 0)) q n = input := by
        simp only [input, write_comm _ qt.symm _ n, write_comm _ qo.symm _ n, write_write]
      rw [ein]
      have hp := run_product prodRows po.symm ot oc oh pt pc' ph tc th ch input
        (by simp [input, tc.symm, oc.symm, qc.symm, hc])
        (by simp [input, th.symm, oh.symm, qh.symm, hh])
      have hm := run_move moveRows ot.symm (write (write input out 0) temp (input out * input p))
      have eo : moveOut (write (write input out 0) temp (input out * input p)) temp out =
          write (write (write s q n) out (s p ^ (s q - n))) temp
            (if n = s q then s temp else 0) := by
        have ne : n ≠ s q := by omega
        have sub : s q - n = s q - (n + 1) + 1 := by omega
        rw [ite_eq_right ne, sub, pow_succ]
        simp only [input, moveOut, write_same, write_other _ ot, write_other _ pt,
          write_other _ po, write_other _ pq, Nat.zero_add, write_write]
        funext r
        simp only [write, Function.update_apply]
        split_ifs <;> (first | rfl | simp_all)
      rw [eo] at hm
      exact ⟨_, ⟨by omega, rfl⟩,
        by simpa [Block.size, Nat.add_assoc] using (hp.trans hm).to_reflTransGen⟩)
    (show I (s q) (write s out 1) by simp [I, write_comm _ ot, write_self])
  simp only [I, Nat.sub_zero] at ht
  rw [ht.2] at path
  simpa [power, Block.size, Nat.add_assoc, eq_comm] using first.trans path

end Lowering
end LocalField
