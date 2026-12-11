import LocalField.BankSeedRouting

namespace LocalField
namespace Banks

open StationSelection

private theorem seed_index_le (i : ℕ) : i ≤ seedPower i := by
  induction i with
  | zero => exact Nat.zero_le _
  | succ i ih =>
    exact (Nat.succ_le_succ ih).trans (Nat.succ_le_of_lt (seedPower_strictMono (Nat.lt_succ_self i)))

def IdealSeed (seed : ℕ) : Prop := ∃ i, 0 < i ∧ seed = seedPower i

theorem seed_columns_settle (n : ℕ) :
    ∃ cap, ∀ M ≥ cap, ∀ x ≤ n, (RoutedSeed M x ↔ IdealSeed x) := by
  have each (i : ℕ) : ∃ cap, ∀ M ≥ cap, 0 < i → RoutedSeed M (seedPower i) :=
    ⟨affine 1 * 11 ^ (16 * i), fun M h hi => (routed_seed_exact M _).mpr ⟨i, ⟨hi, h⟩, rfl⟩⟩
  obtain ⟨cap, fit⟩ := uniformNatCap n each
  refine ⟨cap, fun M h x hx => ⟨?_, ?_⟩⟩
  · intro routed
    obtain ⟨i, hi, eq⟩ := (routed_seed_exact M x).mp routed
    exact ⟨i, hi.1, eq⟩
  · rintro ⟨i, hi, rfl⟩
    exact fit M h i ((seed_index_le i).trans hx) hi

abbrev localCoord (p : Site) (j : Fin 3) : ℕ :=
  if j = 0 then p.1 else if j = 1 then p.2.1 else p.2.2

/-- All local face guards, including those on the reversed z axis, stabilize
on a fixed anchored box. -/
theorem local_guards_settle (axes : Axes) (test : Test) (j : Fin 3)
    {n M M' : ℕ} (far : n < M) (far' : n < M') {p : Site} (inside : InCube n p) :
    test.holds M (localCoord (axes.toLocal M p) j) ↔
      test.holds M' (localCoord (axes.toLocal M' p) j) := by
  obtain ⟨x, y, z⟩ := p
  obtain ⟨hx, hy, hz⟩ := inside
  change y ≤ n at hy
  change z ≤ n at hz
  cases axes <;> cases test <;> fin_cases j <;>
    simp [localCoord, Axes.toLocal, Test.holds] <;> omega

theorem source_domains_settle (bank : Bank) {n M M' : ℕ}
    (far : n < M) (far' : n < M') {p : Site} (inside : InCube n p) :
    sourceDomain (paperBinding bank) M p ↔ sourceDomain (paperBinding bank) M' p := by
  have first := local_guards_settle (paperBinding bank).axes (paperBinding bank).domain.1 0 far far' inside
  have second := local_guards_settle (paperBinding bank).axes (paperBinding bank).domain.2.1 1 far far' inside
  have third := local_guards_settle (paperBinding bank).axes (paperBinding bank).domain.2.2 2 far far' inside
  exact and_congr first (and_congr second third)

private theorem authorized_back_yes (bank : Bank)
    (notSeed : bank ≠ .seed) (notJob : ∀ j, bank ≠ .station j)
    (freeStop : (paperBinding bank).compare = none) (M c : ℕ) :
    (yesSite bank M c).2.2 = M := by
  cases bank with
  | seed => exact False.elim (notSeed rfl)
  | station j => exact False.elim (notJob j rfl)
  | up | down => cases freeStop
  | count | bin | move | ordinate | turn | far0 | far1 =>
    rfl

/-- The normal Y occupations. Clean seed and job bits come from the routed
lists. All other Y values may be arbitrary on their authorized sites. -/
def NormalY (yes : ℕ → Bank → Site → Prop) : Prop :=
  (∀ M b p, yes M b p → (paperBinding b).compare = none ∧ ∃ c, yesSite b M c = p) ∧
  (∀ M x, yes M .seed (x, 0, 0) ↔ RoutedSeed M x) ∧
  (∀ M j x, yes M (.station j) (x, 0, 0) ↔
    PrintedAt (fun N i => RoutedSeed N (seedPower (i + 1))) M j x)

def IdealY (b : Bank) (p : Site) : Prop :=
  match b, p with
  | .seed, (x, y, z) => y = 0 ∧ z = 0 ∧ IdealSeed x
  | .station j, (x, y, z) => y = 0 ∧ z = 0 ∧ IdealAt j x
  | _, _ => False

/-- The complete routed Y data settles on every bounded region, with back
outputs and both far transfers absent there. -/
theorem routed_Y_settles (yes : ℕ → Bank → Site → Prop) (normal : NormalY yes) (n : ℕ) :
    ∃ cap, ∀ M ≥ cap, ∀ b p, InCube n p → (yes M b p ↔ IdealY b p) := by
  obtain ⟨seedCap, seeds⟩ := seed_columns_settle n
  obtain ⟨jobCap, jobs⟩ := job_columns_settle _ routed_seed_admitted n
  refine ⟨max (n + 1) (max seedCap jobCap), fun M fit b p box => ?_⟩
  have far : n < M := (le_max_left _ _).trans fit
  have seeds' : seedCap ≤ M := (le_max_left _ _).trans ((le_max_right _ _).trans fit)
  have jobs' : jobCap ≤ M := (le_max_right _ _).trans ((le_max_right _ _).trans fit)
  have frontOnly : ∀ b p, yes M b p → b ≠ .seed → (∀ j, b ≠ .station j) →
      n < p.2.2 := by
    intro b p h noSeed noJob
    obtain ⟨free, c, eq⟩ := normal.1 _ _ _ h
    rw [← eq, authorized_back_yes b noSeed noJob free M c]
    exact far
  obtain ⟨x, y, z⟩ := p
  have hx : x ≤ n := box.1
  have hz : z ≤ n := box.2.2
  cases b with
  | seed =>
    constructor
    · intro bit
      obtain ⟨_, c, h⟩ := normal.1 _ _ _ bit
      change (c, 0, 0) = (x, y, z) at h
      obtain ⟨hy, hz⟩ := Prod.mk.inj (Prod.mk.inj h).2
      subst y
      subst z
      exact ⟨rfl, rfl, (seeds M seeds' x hx).mp ((normal.2.1 M x).mp bit)⟩
    · rintro ⟨rfl, rfl, bit⟩
      exact (normal.2.1 M x).mpr ((seeds M seeds' x hx).mpr bit)
  | station j =>
    constructor
    · intro bit
      obtain ⟨_, c, h⟩ := normal.1 _ _ _ bit
      change (c, 0, 0) = (x, y, z) at h
      obtain ⟨hy, hz⟩ := Prod.mk.inj (Prod.mk.inj h).2
      subst y
      subst z
      exact ⟨rfl, rfl, (jobs M jobs' j x hx).mp ((normal.2.2 M j x).mp bit)⟩
    · rintro ⟨rfl, rfl, bit⟩
      exact (normal.2.2 M j x).mpr ((jobs M jobs' j x hx).mpr bit)
  | count | bin | move | up | ordinate | turn | down | far0 | far1 =>
    refine ⟨fun h => ?_, False.elim⟩
    exact (not_lt_of_ge hz) (frontOnly _ _ h (by simp) (by intro j; simp))

/-- Local settling of data read by the printer's classical portion. N
occupations can vary freely on their authorized receding faces. -/
theorem routed_box_settles (yes faults : ℕ → Bank → Site → Prop) (normal : NormalY yes)
    (authFault : ∀ M b p, faults M b p → ∃ c, faultSite b M c = some p) (n : ℕ) :
    ∃ cap, ∀ M ≥ cap,
      (∀ b p, InCube n p → (yes M b p ↔ IdealY b p) ∧ ¬ faults M b p) ∧
      (∀ b p, InCube n p → (sourceDomain (paperBinding b) M p ↔ sourceDomain (paperBinding b) cap p)) ∧
      (∀ x ≤ n, ∀ y, (FrontAt (PrintedAt (fun M i => RoutedSeed M (seedPower (i + 1))) M) x y ↔
        ∃ i, SelectedAccepts i ∧ x = stationX i ∧ y = stationK i)) := by
  obtain ⟨yCap, ySettled⟩ := routed_Y_settles yes normal n
  obtain ⟨frontCap, frontSettled⟩ := routed_front_settles n
  let cap := max (n + 1) (max yCap frontCap)
  have far : n < cap := (Nat.lt_succ_self n).trans_le (le_max_left _ _)
  refine ⟨cap, fun M h => ⟨?_, ?_, ?_⟩⟩
  · intro b p hp
    exact ⟨ySettled M ((le_max_left _ _).trans ((le_max_right _ _).trans h)) b p hp,
      moving_faults_absent faults authFault (far.trans_le h) b p hp⟩
  · intro b p hp
    exact source_domains_settle b (far.trans_le h) far hp
  · exact frontSettled M ((le_max_right _ _).trans ((le_max_right _ _).trans h))

private abbrev stationMarks (M i : ℕ) : Prop := RoutedSeed M (seedPower (i + 1))

private def bankBit (M : ℕ) (b : Bank) (x : ℕ) : Prop :=
  match b with
  | .count => CountBit M x
  | .bin => BinBit M x
  | .move j => RearList M j x
  | .ordinate | .turn => ∃ a, RearAt M a x
  | .seed => RoutedSeed M x
  | .station j => PrintedAt stationMarks M j x
  | .far0 | .far1 => PrintedAt stationMarks M 0 x
  | .up _ | .down _ => False

/-- The clean Y occupations of the routed bank model, in global coordinates. -/
def routedY (M : ℕ) (b : Bank) (p : Site) : Prop :=
  (paperBinding b).compare = none ∧ ∃ col, yesSite b M col = p ∧ bankBit M b col

theorem routedY_normal : NormalY routedY := by
  constructor
  · rintro M b p ⟨free, col, eq, _⟩
    exact ⟨free, col, eq⟩
  · constructor
    · intro M x
      constructor
      · rintro ⟨_, col, eq, bit⟩
        change (col, 0, 0) = (x, 0, 0) at eq
        exact (Prod.mk.inj eq).1 ▸ bit
      · exact fun bit => ⟨rfl, x, rfl, bit⟩
    · intro M j x
      constructor
      · rintro ⟨_, col, eq, bit⟩
        change (col, 0, 0) = (x, 0, 0) at eq
        exact (Prod.mk.inj eq).1 ▸ bit
      · exact fun bit => ⟨rfl, x, rfl, bit⟩

def routedFront (M x y : ℕ) : Prop := FrontAt (PrintedAt stationMarks M) x y

def idealFront (x y : ℕ) : Prop :=
  ∃ i, SelectedAccepts i ∧ x = stationX i ∧ y = stationK i

def readSign (M : ℕ) (p : Site) : Read → Prop
  | .one => True
  | .rearPoint => p.2.2 = M ∧ RearAt M p.1 p.2.1
  | .frontPoint => p.2.2 = 0 ∧ routedFront M p.1 p.2.1
  | .bank b => routedY M b p
  | .right b => p.1 < M ∧ routedY M b (p.1 + 1, p.2)

private def xorList (bit : Read → Prop) : List Read → Prop
  | [] => False
  | a :: rest => (bit a ∧ ¬ xorList bit rest) ∨ (¬ bit a ∧ xorList bit rest)

private theorem xorList_congr (a b : Read → Prop) (agree : ∀ r, a r ↔ b r) (reads : List Read) :
    xorList a reads ↔ xorList b reads := by
  induction reads with
  | nil => rfl
  | cons r rs ih =>
    simp only [xorList, agree r, ih]

/-- Every source sign in a bank is placed at its single entry role, with the
right-neighbour convention and the prescribed XOR. -/
def sourceSign (M : ℕ) (b : Bank) (p : Site) : Prop :=
  sourceDomain (paperBinding b) M p ∧ xorList (readSign M p) (paperBinding b).sources

def comparisonSign (M : ℕ) (b : Bank) (p : Site) : Prop :=
  let binding := paperBinding b
  let loc := binding.axes.toLocal M p
  ∃ supplier, binding.compare = some supplier ∧ loc.2.1 = 0 ∧
    loc.2.2 = binding.yesFace.value M ∧ routedY M supplier p

private theorem comparisonSign_congr {M N n : ℕ} {p : Site} (box : InCube n p)
    (far : n < M) (far' : n < N) (b : Bank)
    (stable : ∀ supplier, routedY M supplier p ↔ routedY N supplier p) :
    comparisonSign M b p ↔ comparisonSign N b p := by
  let binding := paperBinding b
  have bGuard := local_guards_settle binding.axes .zero 1 far far' box
  have cGuard := local_guards_settle binding.axes
    (match binding.yesFace with | .zero => .zero | .far => .far) 2 far far' box
  have cGuard' :
      (binding.axes.toLocal M p).2.2 = binding.yesFace.value M ↔
        (binding.axes.toLocal N p).2.2 = binding.yesFace.value N := by
    cases h : binding.yesFace <;>
      simpa [h, Test.holds, Face.value, localCoord] using cGuard
  exact exists_congr fun supplier =>
    and_congr_right fun _ => and_congr bGuard (and_congr cGuard' (stable supplier))

/-- Ideal point bits, Y occupations, and the source and comparison signs
agree throughout each fixed logical box for all sufficiently large cubes. -/
theorem ideal_printer_local_settles (n : ℕ) :
    ∃ cap, ∀ M ≥ cap, ∀ b p, InCube n p →
      (routedY M b p ↔ routedY cap b p) ∧
      (sourceSign M b p ↔ sourceSign cap b p) ∧
      (comparisonSign M b p ↔ comparisonSign cap b p) ∧
      (routedFront M p.1 p.2.1 ↔ idealFront p.1 p.2.1) := by
  obtain ⟨yCap, ySettled⟩ := routed_Y_settles routedY routedY_normal (n + 1)
  obtain ⟨frontCap, frontSettled⟩ := routed_front_settles n
  let cap := max (n + 2) (max yCap frontCap)
  have farCap : n + 1 < cap := (Nat.lt_succ_self (n + 1)).trans_le (le_max_left _ _)
  have yCap' : yCap ≤ cap := (le_max_left _ _).trans (le_max_right _ _)
  have frontCap' : frontCap ≤ cap := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨cap, fun M h b p small => ?_⟩
  have farM := farCap.trans_le h
  have large (p : Site) (hp : InCube (n + 1) p) (b : Bank) :
      routedY M b p ↔ routedY cap b p :=
    (ySettled M (yCap'.trans h) b p hp).trans (ySettled cap yCap' b p hp).symm
  have relaxed : InCube (n + 1) p := ⟨by have := small.1; omega,
    by have := small.2.1; omega, by have := small.2.2; omega⟩
  have neighbour : InCube (n + 1) (p.1 + 1, p.2) := ⟨by have := small.1; omega,
    relaxed.2.1, relaxed.2.2⟩
  have points : routedFront M p.1 p.2.1 ↔ idealFront p.1 p.2.1 :=
    frontSettled M (frontCap'.trans h) p.1 small.1 p.2.1
  have points' : routedFront cap p.1 p.2.1 ↔ idealFront p.1 p.2.1 :=
    frontSettled cap frontCap' p.1 small.1 p.2.1
  have sign : ∀ r, readSign M p r ↔ readSign cap p r := by
    intro read
    cases read with
    | one => rfl
    | rearPoint =>
      have nz : p.2.2 ≠ M := by have := small.2.2; omega
      have nz' : p.2.2 ≠ cap := by have := small.2.2; omega
      simp [readSign, nz, nz']
    | frontPoint => exact and_congr_right fun _ => points.trans points'.symm
    | bank b => exact large p relaxed b
    | right b =>
      have x : p.1 < M := by have := small.1; omega
      have x' : p.1 < cap := by have := small.1; omega
      simpa only [readSign, x, x', true_and] using large (p.1 + 1, p.2) neighbour b
  have domain := source_domains_settle b (show n < M by omega) (show n < cap by omega) small
  exact ⟨large p relaxed b, and_congr domain (xorList_congr _ _ sign _),
    comparisonSign_congr small (by omega) (by omega) b (large p relaxed), points⟩


end Banks
end LocalField

