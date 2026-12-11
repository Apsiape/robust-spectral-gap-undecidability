import ChainGap.WordVM

namespace ChainGap.WordVM

/-- The four-instruction loop emitted for a source shift. -/
structure ShiftBlock (p counter dest one : ℕ) (leftwards : Bool) : Prop where
  test : decode (rom p) = ⟨10, 0, counter, 0, p + 4⟩
  shift : decode (rom (p + 1)) = ⟨if leftwards then 6 else 7, dest, dest, 0, 0⟩
  decrement : decode (rom (p + 2)) = ⟨5, counter, counter, one, 0⟩
  back : decode (rom (p + 3)) = ⟨10, 0, 1, 0, p⟩

private def shiftOnce (W : ℕ) (leftwards : Bool) (x : ℕ) : ℕ :=
  if leftwards then 2*x % 2^W else x/2

private def shiftRepeated (W : ℕ) (leftwards : Bool) (n x : ℕ) : ℕ :=
  if leftwards then leftLoop (2^W) n x else rightLoop n x

private theorem shiftRepeated_succ (W : ℕ) (dir : Bool) (n x : ℕ) :
    shiftRepeated W dir (n+1) x = shiftRepeated W dir n (shiftOnce W dir x) := by
  cases dir <;> rfl

private theorem shiftBlock_exit (W p counter dest one : ℕ) (dir : Bool)
    (block : ShiftBlock p counter dest one dir) (pcBound : p+4 < 65536)
    (regs : ℕ → ℕ) (hzero : regs counter = 0) :
    run W 1 ⟨p, regs⟩ = ⟨p+4, regs⟩ := by
  simp only [run, step, block.test, show ¬(10 : ℕ) = 0 by decide, ite_false, ite_true, hzero,
    Nat.mod_eq_of_lt pcBound]

private theorem shiftBlock_iter (W p counter dest one : ℕ) (dir : Bool)
    (block : ShiftBlock p counter dest one dir) (pcBound : p+4 < 65536)
    (regs : ℕ → ℕ) (hc : regs counter < 2^W) (hp : 0 < regs counter)
    (hzero : regs 1 = 0) (hone : regs one = 1)
    (hdc : dest ≠ counter) (hdz : 1 ≠ dest) (hcz : 1 ≠ counter)
    (hdo : one ≠ dest) :
    run W 4 ⟨p, regs⟩ =
      ⟨p, Function.update (Function.update regs dest (shiftOnce W dir (regs dest))) counter
        (regs counter - 1)⟩ := by
  have pa : p+1 < 65536 := by omega
  have pb : p+2 < 65536 := by omega
  have pc : p+3 < 65536 := by omega
  have pp : p < 65536 := by omega
  have sub : (2^W + regs counter - 1) % 2^W = regs counter - 1 := by
    rw [show 2^W + regs counter - 1 = (regs counter - 1) + 2^W by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  let nxt := shiftOnce W dir (regs dest)
  have h₁ : step W ⟨p,regs⟩ = some ⟨p+1,regs⟩ := by
    simp [step, block.test, Nat.ne_of_gt hp, Nat.mod_eq_of_lt pa]
  have h₂ : step W ⟨p+1, regs⟩ = some ⟨p+2,Function.update regs dest nxt⟩ := by
    cases dir <;> simp [step, block.shift, wordResult, nxt, shiftOnce, Nat.mod_eq_of_lt pb]
  have h₃ : step W ⟨p+2, Function.update regs dest nxt⟩ =
      some ⟨p+3, Function.update (Function.update regs dest nxt) counter (regs counter-1)⟩ := by
    simp [step, block.decrement, wordResult, Function.update_of_ne hdc.symm,
      Function.update_of_ne hdo, hone, sub, Nat.mod_eq_of_lt pc]
  have h₄ : step W ⟨p+3, Function.update (Function.update regs dest nxt) counter (regs counter-1)⟩ =
      some ⟨p, Function.update (Function.update regs dest nxt) counter (regs counter-1)⟩ := by
    simp [step, block.back, Function.update_of_ne hcz, Function.update_of_ne hdz, hzero,
      Nat.mod_eq_of_lt pp]
  simp only [run, h₁, h₂, h₃, h₄, nxt]

private theorem shiftBlock_run (W p counter dest one : ℕ) (dir : Bool)
    (block : ShiftBlock p counter dest one dir) (pcBound : p+4 < 65536)
    (regs : ℕ → ℕ) (hc : regs counter < 2^W)
    (hzero : regs 1 = 0) (hone : regs one = 1)
    (hdc : dest ≠ counter) (hdz : 1 ≠ dest) (hcz : 1 ≠ counter)
    (hdo : one ≠ dest) (hco : one ≠ counter) :
    run W (4 * regs counter + 1) ⟨p, regs⟩ =
      ⟨p+4, Function.update (Function.update regs dest (shiftRepeated W dir (regs counter) (regs dest)))
        counter 0⟩ := by
  generalize hn : regs counter = n at *
  induction n generalizing regs with
  | zero =>
    rw [show (4*0+1 : ℕ) = 1 by decide, shiftBlock_exit W _ _ _ _ _ block pcBound _ hn]
    have same : shiftRepeated W dir 0 (regs dest) = regs dest := by cases dir <;> rfl
    rw [same, Function.update_eq_self]
    exact congrArg (State.mk (p+4)) ((congrArg (Function.update regs counter) hn.symm).trans
      (Function.update_eq_self _ _)).symm
  | succ n ih =>
    have hp : 0 < regs counter := by omega
    have hbound : regs counter < 2^W := by omega
    let regs' := Function.update (Function.update regs dest (shiftOnce W dir (regs dest)))
      counter (regs counter - 1)
    have hnext : regs' counter = n := by simp only [regs', Function.update_self]; omega
    have hreg : regs' dest = shiftOnce W dir (regs dest) := by
      simp only [regs', Function.update_of_ne hdc, Function.update_self]
    have hz' : regs' 1 = 0 := by
      simp only [regs', Function.update_of_ne hcz, Function.update_of_ne hdz, hzero]
    have ho' : regs' one = 1 := by
      simp only [regs', Function.update_of_ne hco, Function.update_of_ne hdo, hone]
    have hstep : run W 4 ⟨p,regs⟩ = ⟨p,regs'⟩ :=
      shiftBlock_iter W _ _ _ _ _ block pcBound _ hbound hp hzero hone hdc hdz hcz hdo
    rw [show 4 * (n+1) + 1 = 4 + (4*n+1) by omega, run_add, hstep,
      ih regs' hz' ho' hnext (by omega), hreg, shiftRepeated_succ]
    congr 1
    funext r
    by_cases hr : r = counter
    · simp only [hr, Function.update_self]
    · by_cases hd : r = dest
      · simp only [hd, Function.update_of_ne hdc, Function.update_self]
      · simp only [regs', Function.update_of_ne hr, Function.update_of_ne hd]

theorem shiftBlock_executes (W p counter dest one : ℕ) (dir : Bool)
    (block : ShiftBlock p counter dest one dir) (pcBound : p+4 < 65536)
    (regs : ℕ → ℕ) (hc : regs counter < 2^W) (hd : regs dest < 2^W)
    (hzero : regs 1 = 0) (hone : regs one = 1)
    (hdc : dest ≠ counter) (hdz : 1 ≠ dest) (hcz : 1 ≠ counter)
    (hdo : one ≠ dest) (hco : one ≠ counter) :
    run W (4 * regs counter + 1) ⟨p,regs⟩ =
      ⟨p+4, Function.update (Function.update regs dest
        (if dir then regs dest * 2 ^ regs counter % 2^W else regs dest / 2 ^ regs counter))
        counter 0⟩ := by
  rw [shiftBlock_run W _ _ _ _ _ block pcBound _ hc hzero hone hdc hdz hcz hdo hco]
  cases dir <;> simp [shiftRepeated, leftLoop_correct, rightLoop_correct, hd]

structure ShiftSite where
  pc : ℕ
  one : ℕ
  counter : ℕ
  dest : ℕ
  valueInput : ℕ
  countInput : ℕ
  leftwards : Bool

structure ShiftFragment (site : ShiftSite) : Prop where
  loadOne : decode (rom site.pc) = ⟨1, site.one, 0, 0, 1⟩
  loadCount : decode (rom (site.pc + 1)) = ⟨2, site.counter, site.countInput, 1, 0⟩
  loadValue : decode (rom (site.pc + 2)) = ⟨2, site.dest, site.valueInput, 1, 0⟩
  loop : ShiftBlock (site.pc + 3) site.counter site.dest site.one site.leftwards
  pcBound : site.pc + 7 < 65536
  registers :
    1 ≠ site.one ∧ 1 ≠ site.counter ∧ 1 ≠ site.dest ∧
    site.one ≠ site.counter ∧ site.one ≠ site.dest ∧ site.dest ≠ site.counter ∧
    site.countInput ≠ site.one ∧ site.valueInput ≠ site.one ∧ site.valueInput ≠ site.counter

theorem shiftFragment_state (W : ℕ) (site : ShiftSite) (fragment : ShiftFragment site)
    (regs : ℕ → ℕ) (positive : 0 < W) (zero : regs 1 = 0)
    (countBound : regs site.countInput < 2^W) (valueBound : regs site.valueInput < 2^W) :
    run W (3 + (4 * regs site.countInput + 1)) ⟨site.pc, regs⟩ =
      ⟨site.pc + 7, Function.update
        (Function.update (Function.update regs site.one 1) site.dest
          (if site.leftwards then regs site.valueInput * 2^(regs site.countInput) % 2^W
           else regs site.valueInput / 2^(regs site.countInput)))
        site.counter 0⟩ := by
  let r₁ := Function.update regs site.one 1
  let r₂ := Function.update r₁ site.counter (regs site.countInput)
  let r₃ := Function.update r₂ site.dest (regs site.valueInput)
  obtain ⟨z1, zc, zd, oc, od, dc, inputC, inputV, inputVC⟩ := fragment.registers
  have pc7 := fragment.pcBound
  have pc1 : site.pc + 1 < 65536 := by omega
  have pc2 : site.pc + 2 < 65536 := by omega
  have pc3 : site.pc + 3 < 65536 := by omega
  have base : 1 < 2^W := one_lt_pow₀ (by decide) (by omega)
  have s₁ : step W ⟨site.pc, regs⟩ = some ⟨site.pc+1,r₁⟩ := by
    simp [step, fragment.loadOne, r₁, wordResult, Nat.mod_eq_of_lt base, Nat.mod_eq_of_lt pc1]
  have s₂ : step W ⟨site.pc+1,r₁⟩ = some ⟨site.pc+2,r₂⟩ := by
    simp [step, fragment.loadCount, r₂, r₁, wordResult, Function.update_of_ne inputC,
      Function.update_of_ne z1, zero, Nat.mod_eq_of_lt pc2]
  have s₃ : step W ⟨site.pc+2,r₂⟩ = some ⟨site.pc+3,r₃⟩ := by
    simp [step, fragment.loadValue, r₃, r₂, r₁, wordResult, Function.update_of_ne inputVC,
      Function.update_of_ne inputV, Function.update_of_ne zc, Function.update_of_ne z1,
      zero, Nat.mod_eq_of_lt pc3]
  have setup : run W 3 ⟨site.pc, regs⟩ = ⟨site.pc+3,r₃⟩ := by
    simp only [run, s₁, s₂, s₃]
  have count : r₃ site.counter = regs site.countInput := by
    simp only [r₃, r₂, Function.update_of_ne dc.symm, Function.update_self]
  have value : r₃ site.dest = regs site.valueInput := Function.update_self _ _ _
  have zero' : r₃ 1 = 0 := by
    simp only [r₃, r₂, r₁, Function.update_of_ne zd, Function.update_of_ne zc,
      Function.update_of_ne z1, zero]
  have one' : r₃ site.one = 1 := by
    simp only [r₃, r₂, r₁, Function.update_of_ne od, Function.update_of_ne oc, Function.update_self]
  have core := shiftBlock_executes W _ _ _ _ _ fragment.loop pc7 r₃
    (count.symm ▸ countBound) (value.symm ▸ valueBound) zero' one' dc zd zc od oc
  rw [run_add, setup, ← count, core, value, count]
  congr 1
  funext r
  by_cases hc : r = site.counter
  · simp [hc]
  · by_cases hd : r = site.dest
    · simp [hd, dc]
    · simp [r₃, r₂, r₁, hc, hd]

theorem shiftFragment_executes (W : ℕ) (site : ShiftSite) (fragment : ShiftFragment site)
    (regs : ℕ → ℕ) (positive : 0 < W) (zero : regs 1 = 0)
    (countBound : regs site.countInput < 2^W) (valueBound : regs site.valueInput < 2^W) :
    let s := run W (3 + (4 * regs site.countInput + 1)) ⟨site.pc, regs⟩
    s.pc = site.pc + 7 ∧
      s.reg site.dest =
        if site.leftwards then regs site.valueInput * 2^(regs site.countInput) % 2^W
        else regs site.valueInput / 2^(regs site.countInput) := by
  dsimp only
  rw [shiftFragment_state W site fragment regs positive zero countBound valueBound]
  have different : site.dest ≠ site.counter := fragment.registers.2.2.2.2.2.1
  exact ⟨rfl, by simp [Function.update_of_ne different]⟩

theorem checksShifts_nil : ∀ site ∈ ([] : List ShiftSite), ShiftFragment site := by
  simp

theorem checksShifts_cons (site : ShiftSite) (sites : List ShiftSite)
    (head : ShiftFragment site) (tail : ∀ s ∈ sites, ShiftFragment s) :
    ∀ s ∈ site :: sites, ShiftFragment s := by
  intro s h
  rcases List.mem_cons.mp h with rfl | h
  · exact head
  · exact tail s h

end ChainGap.WordVM
