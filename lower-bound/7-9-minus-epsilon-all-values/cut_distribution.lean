import Std

namespace CutDistribution

abbrev Size := Fin 4
def width (g : Size) := 4 + g.val
def selected (mask pos : Nat) : Nat := if mask.testBit pos then 1 else 0
def markCount (g : Size) (mask : Nat) : Nat :=
  ((List.range (width g)).map (selected mask)).sum

/-- Each nonzero-mass state represents a particular subset of the original
    edge positions. All group distributions use the common denominator 840. -/
def mass (g : Size) (mask : Nat) : Nat :=
  match g.val, markCount g mask with
  | 0, 1 => 210
  | 1, 1 => 126
  | 1, 2 => 21
  | 2, 1 => 70
  | 2, 2 => 28
  | 3, 1 => 30
  | 3, 2 => 30
  | _, _ => 0

def weightSum (xs : List Nat) (w f : Nat → Nat) : Nat :=
  (xs.map (fun x => w x * f x)).sum

def groupSum (g : Size) (f : Nat → Nat) : Nat :=
  weightSum (List.range (2 ^ width g)) (mass g) f

private theorem sum_const (xs : List Nat) (w : Nat → Nat) (c : Nat) :
    weightSum xs w (fun _ => c) = weightSum xs w (fun _ => 1) * c := by
  induction xs with
  | nil => simp [weightSum]
  | cons x xs ih => simpa [weightSum, Nat.add_mul] using congrArg (w x * c + ·) ih

private theorem sum_add (xs : List Nat) (w f h : Nat → Nat) :
    weightSum xs w (fun x => f x + h x) = weightSum xs w f + weightSum xs w h := by
  induction xs with
  | nil => simp [weightSum]
  | cons x xs ih =>
    simp only [weightSum, List.map_cons, List.sum_cons, Nat.mul_add] at ih ⊢
    omega


private theorem sum_scale (xs : List Nat) (w f : Nat → Nat) (c : Nat) :
    weightSum xs w (fun x => f x * c) = weightSum xs w f * c := by
  induction xs with
  | nil => simp [weightSum]
  | cons x xs ih =>
    simpa [weightSum, Nat.add_mul, Nat.mul_assoc] using congrArg (w x * (f x * c) + ·) ih

set_option maxRecDepth 40000 in
set_option maxHeartbeats 5000000 in
theorem group_mass : ∀ g : Size, groupSum g (fun _ => 1) = 840 := by decide

-- (840/4) marks per specified edge, in every one of the four distributions.
set_option maxRecDepth 40000 in
set_option maxHeartbeats 15000000 in
theorem edge_marginal : ∀ (g : Size) (i : Fin 7), i.val < width g →
    groupSum g (fun mask => selected mask i.val) = 210 := by decide

set_option maxRecDepth 40000 in
set_option maxHeartbeats 15000000 in
theorem group_mark_mean : ∀ g : Size,
    4 * groupSum g (markCount g) = 840 * width g := by decide

-- Supported states have at least one cut and at most two cuts.
set_option maxRecDepth 40000 in
set_option maxHeartbeats 15000000 in
theorem supported_cuts : ∀ (g : Size) (m : Fin 128), 0 < mass g m.val →
    1 ≤ markCount g m.val ∧ markCount g m.val ≤ 2 := by decide

-- The actual one-group tilted mean is 3 - 8/h.
set_option maxRecDepth 40000 in
set_option maxHeartbeats 15000000 in
theorem marked_first_moment : ∀ (g : Size) (i : Fin 7), i.val < width g →
    width g * groupSum g (fun m => selected m i.val * markCount g m) =
      (3 * width g - 8) * 210 := by decide

theorem group_const (g : Size) (c : Nat) : groupSum g (fun _ => c) = 840 * c := by
  unfold groupSum
  rw [sum_const, ← groupSum, group_mass]
theorem group_scale (g : Size) (f : Nat → Nat) (c : Nat) :
    groupSum g (fun x => f x * c) = groupSum g f * c := sum_scale _ _ _ _
theorem group_scale_left (g : Size) (f : Nat → Nat) (c : Nat) :
    groupSum g (fun x => c * f x) = groupSum g f * c := by
  rw [show (fun x => c * f x) = (fun x => f x * c) from funext (fun x => Nat.mul_comm c (f x))]
  exact group_scale g f c
theorem group_add (g : Size) (f h : Nat → Nat) :
    groupSum g (fun x => f x + h x) = groupSum g f + groupSum g h := sum_add _ _ _ _

/-- Product probability model: each group chooses its mask independently. -/
def Sample : List Size → Type
  | [] => Unit
  | _ :: gs => Nat × Sample gs
def expect : (gs : List Size) → (Sample gs → Nat) → Nat
  | [], f => f ()
  | g :: gs, f => groupSum g (fun m => expect gs (fun rest => f (m, rest)))
def denom (gs : List Size) := 840 ^ gs.length

inductive Slot : List Size → Type
  | here (g : Size) (tail : List Size) (pos : Fin (width g)) : Slot (g :: tail)
  | there (g : Size) {tail : List Size} (p : Slot tail) : Slot (g :: tail)

def readSlot {gs : List Size} (p : Slot gs) : Sample gs → Nat :=
  match p with
  | .here _ _ pos => fun sample => selected sample.1 pos.val
  | .there _ p => fun sample => readSlot p sample.2

def indexOf {gs : List Size} (p : Slot gs) : Nat :=
  match p with
  | .here .. => 0
  | .there _ q => indexOf q + 1

theorem expect_const (gs : List Size) (c : Nat) :
    expect gs (fun _ => c) = denom gs * c := by
  induction gs with
  | nil => simp [expect, denom]
  | cons g gs ih => simp [expect, ih, group_const, denom, Nat.pow_succ, Nat.mul_assoc,
      Nat.mul_left_comm, Nat.mul_comm]

theorem expect_scale (gs : List Size) (f : Sample gs → Nat) (c : Nat) :
    expect gs (fun z => f z * c) = expect gs f * c := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    simp only [expect]
    have h (m : Nat) := ih (fun s => f (m,s))
    simp only [h, group_scale]

theorem expect_add (gs : List Size) (f h : Sample gs → Nat) :
    expect gs (fun z => f z + h z) = expect gs f + expect gs h := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    simp only [expect]
    have h' (m : Nat) := ih (fun s => f (m,s)) (fun s => h (m,s))
    simp only [h', group_add]

private theorem edge_here (g : Size) (i : Fin (width g)) :
    groupSum g (fun m => selected m i.val) = 210 := by
  have h : width g ≤ 7 := by have := g.isLt; unfold width; omega
  exact edge_marginal g ⟨i.val, Nat.lt_of_lt_of_le i.isLt h⟩ i.isLt

theorem single_probability {gs : List Size} (p : Slot gs) :
    4 * expect gs (readSlot p) = denom gs := by
  induction p with
  | here g gs i =>
    change 4 * groupSum g (fun m => expect gs (fun _ => selected m i.val)) = _
    simp only [expect_const]
    rw [group_scale_left, edge_here]
    simp only [denom, List.length_cons, Nat.pow_succ]
    omega
  | there g p ih =>
    change 4 * groupSum g (fun _ => expect _ (readSlot p)) = _
    rw [group_const]
    simp only [denom, List.length_cons, Nat.pow_succ]
    unfold denom at ih
    omega

theorem expect_scale_left (gs : List Size) (f : Sample gs → Nat) (c : Nat) :
    expect gs (fun z => c * f z) = expect gs f * c := by
  rw [show (fun z => c * f z) = (fun z => f z * c) from funext (fun z => Nat.mul_comm c (f z))]
  exact expect_scale gs f c

private theorem joint_front (g : Size) (gs : List Size) (i : Fin (width g)) (q : Slot gs) :
    expect (g :: gs) (fun z => selected z.1 i.val * readSlot q z.2) =
      210 * expect gs (readSlot q) := by
  change groupSum g (fun m => expect gs (fun r => selected m i.val * readSlot q r)) = _
  simp only [expect_scale_left, group_scale_left, edge_here]

theorem pair_probability {gs : List Size} (p q : Slot gs) (hne : indexOf p ≠ indexOf q) :
    16 * expect gs (fun z => readSlot p z * readSlot q z) = denom gs := by
  induction p with
  | here g gs i =>
    cases q with
    | here _ _ j => exact False.elim (hne rfl)
    | there _ q =>
      change 16 * expect (g :: gs) (fun z => selected z.1 i.val * readSlot q z.2) = _
      rw [joint_front]
      have t := single_probability q
      simp only [denom, List.length_cons, Nat.pow_succ] at t ⊢
      omega
  | @there g tail p ih =>
    cases q with
    | here _ _ j =>
      change 16 * expect (g :: tail) (fun z => readSlot p z.2 * selected z.1 j.val) = _
      rw [show (fun z : Sample (g :: tail) => readSlot p z.2 * selected z.1 j.val) =
           (fun z => selected z.1 j.val * readSlot p z.2) from funext (fun _ => Nat.mul_comm _ _),
        joint_front]
      have t := single_probability p
      simp only [denom, List.length_cons, Nat.pow_succ] at t ⊢
      omega
    | there _ q =>
      have h : indexOf p ≠ indexOf q := by
        intro bad
        apply hne
        simp only [indexOf, bad]
      have t := ih q h
      change 16 * groupSum g (fun _ => expect _ (fun z => readSlot p z * readSlot q z)) = _
      rw [group_const]
      simp only [denom, List.length_cons, Nat.pow_succ] at t ⊢
      omega

def freeEnds {gs : List Size} (p q : Slot gs) (z : Sample gs) := readSlot p z + readSlot q z

/-- Endpoint edge slots may share groups at each end; only the cross-end
    groups must be disjoint, as on different paths at far cycle positions. -/
theorem far_joint {gs : List Size} (a b c d : Slot gs)
    (hac : indexOf a ≠ indexOf c) (had : indexOf a ≠ indexOf d)
    (hbc : indexOf b ≠ indexOf c) (hbd : indexOf b ≠ indexOf d) :
    4 * expect gs (fun z => freeEnds a b z * freeEnds c d z) = denom gs := by
  have ac := pair_probability a c hac
  have ad := pair_probability a d had
  have bc := pair_probability b c hbc
  have bd := pair_probability b d hbd
  simp only [freeEnds, Nat.add_mul, Nat.mul_add, expect_add]
  omega

theorem product_heads (g : Size) (gs : List Size) (f : Nat → Nat) (h : Sample gs → Nat) :
    expect (g :: gs) (fun z => f z.1 * h z.2) = groupSum g f * expect gs h := by
  change groupSum g (fun m => expect gs (fun r => f m * h r)) = _
  simp only [expect_scale_left, group_scale_left]

def factor (g : Size) (tag : Option (Fin (width g))) (mask : Nat) : Nat :=
  match tag with
  | none => 1
  | some pos => 4 * selected mask pos.val

def surcharge {g : Size} (tag : Option (Fin (width g))) : Nat :=
  match tag with | none => 0 | some _ => 1

theorem factor_mass (g : Size) (tag : Option (Fin (width g))) : groupSum g (factor g tag) = 840 := by
  cases tag with
  | none => exact group_mass g
  | some i =>
    change groupSum g (fun m => 4 * selected m i.val) = _
    rw [group_scale_left, edge_here]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 15000000 in
private theorem tagged_mean_finite : ∀ (g : Size) (i : Fin 7), i.val < width g →
    4 * groupSum g (fun m => (4 * selected m i.val) * markCount g m) ≤
      840 * (width g + 1) := by decide

theorem factor_moment (g : Size) (tag : Option (Fin (width g))) :
    4 * groupSum g (fun m => factor g tag m * markCount g m) ≤
      840 * (width g + surcharge tag) := by
  cases tag with
  | none => simpa [factor, surcharge] using Nat.le_of_eq (group_mark_mean g)
  | some i =>
    have h : width g ≤ 7 := by have := g.isLt; unfold width; omega
    exact tagged_mean_finite g ⟨i.val, Nat.lt_of_lt_of_le i.isLt h⟩ i.isLt

/-- A normalized tilt on a list of independent groups, with at most one
    marked edge conditioned on per group. -/
inductive Profile : List Size → Type
  | nil : Profile []
  | cons (g : Size) {gs : List Size} (tag : Option (Fin (width g))) (rest : Profile gs) :
      Profile (g :: gs)

def density {gs : List Size} (p : Profile gs) : Sample gs → Nat :=
  match p with
  | .nil => fun _ => 1
  | .cons g tag rest => fun z => factor g tag z.1 * density rest z.2
def totalWidth (gs : List Size) := (gs.map width).sum
def cuts : (gs : List Size) → Sample gs → Nat
  | [], _ => 0
  | g :: gs, z => markCount g z.1 + cuts gs z.2
def numTags {gs : List Size} (p : Profile gs) : Nat :=
  match p with
  | .nil => 0
  | .cons _ tag rest => surcharge tag + numTags rest

theorem density_mass {gs : List Size} (p : Profile gs) : expect gs (density p) = denom gs := by
  induction p with
  | nil => rfl
  | @cons g gs tag rest ih =>
    change expect (g :: gs) (fun z => factor g tag z.1 * density rest z.2) = _
    rw [product_heads, factor_mass, ih]
    simp [denom, Nat.pow_succ, Nat.mul_comm]

theorem density_moment {gs : List Size} (p : Profile gs) :
    4 * expect gs (fun z => density p z * cuts gs z) ≤ (totalWidth gs + numTags p) * denom gs := by
  induction p with
  | nil => decide
  | @cons g gs tag rest ih =>
    have expand :
        (fun z => density (.cons g tag rest) z * cuts (g :: gs) z) =
        (fun z => (factor g tag z.1 * markCount g z.1) * density rest z.2 +
                  factor g tag z.1 * (density rest z.2 * cuts gs z.2)) := by
      funext z
      simp only [density, cuts, Nat.mul_add]
      ac_rfl
    rw [expand, expect_add,
      product_heads g gs (fun m => factor g tag m * markCount g m) (density rest),
      product_heads g gs (factor g tag) (fun s => density rest s * cuts gs s),
      density_mass, factor_mass]
    have front := Nat.mul_le_mul_right (denom gs) (factor_moment g tag)
    have tail := Nat.mul_le_mul_left 840 ih
    have hden : denom (g :: gs) = 840 * denom gs := by simp [denom, Nat.pow_succ, Nat.mul_comm]
    have hwidth : totalWidth (g :: gs) = width g + totalWidth gs := rfl
    rw [hden, hwidth]
    simp only [numTags, Nat.add_mul, Nat.mul_add, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
      at front tail ⊢
    omega

def unmarked : (gs : List Size) → Profile gs
  | [] => .nil
  | g :: gs => .cons g none (unmarked gs)

theorem unmarked_count (gs : List Size) : numTags (unmarked gs) = 0 := by
  induction gs with
  | nil => rfl
  | cons g gs ih => simp [unmarked, numTags, surcharge, ih]

theorem unmarked_density (gs : List Size) (z : Sample gs) : density (unmarked gs) z = 1 := by
  induction gs with
  | nil => rfl
  | cons g gs ih => simp [unmarked, density, factor, ih]

theorem one_tag {gs : List Size} (p : Slot gs) :
    ∃ t : Profile gs, numTags t = 1 ∧ ∀ z, density t z = 4 * readSlot p z := by
  induction p with
  | here g gs i =>
    refine ⟨.cons g (some i) (unmarked gs), ?_, ?_⟩
    · simp [numTags, surcharge, unmarked_count]
    · intro z
      simp [density, factor, readSlot, unmarked_density]
  | there g p ih =>
    obtain ⟨t, ht, hz⟩ := ih
    refine ⟨.cons g none t, ?_, ?_⟩
    · simp [numTags, surcharge, ht]
    · intro z
      simp [density, factor, readSlot, hz]

theorem two_tags {gs : List Size} (p q : Slot gs) (hne : indexOf p ≠ indexOf q) :
    ∃ t : Profile gs, numTags t = 2 ∧
      ∀ z, density t z = 16 * (readSlot p z * readSlot q z) := by
  induction p with
  | here g gs i =>
    cases q with
    | here _ _ j => exact False.elim (hne rfl)
    | there _ q =>
      obtain ⟨t, ht, hz⟩ := one_tag q
      refine ⟨.cons g (some i) t, ?_, ?_⟩
      · simp [numTags, surcharge, ht]
      · intro z
        simp [density, factor, readSlot, hz, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
  | @there g tail p ih =>
    cases q with
    | here _ _ j =>
      obtain ⟨t, ht, hz⟩ := one_tag p
      refine ⟨.cons g (some j) t, ?_, ?_⟩
      · simp [numTags, surcharge, ht]
      · intro z
        simp [density, factor, readSlot, hz, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
    | there _ q =>
      have h : indexOf p ≠ indexOf q := fun e => hne (by simp only [indexOf, e])
      obtain ⟨t, ht, hz⟩ := ih q h
      refine ⟨.cons g none t, ?_, ?_⟩
      · simp [numTags, surcharge, ht]
      · intro z
        simp [density, factor, readSlot, hz]

theorem pair_cut_moment {gs : List Size} (p q : Slot gs) (h : indexOf p ≠ indexOf q) :
    64 * expect gs (fun z => (readSlot p z * readSlot q z) * cuts gs z) ≤
      (totalWidth gs + 2) * denom gs := by
  obtain ⟨t, ht, hd⟩ := two_tags p q h
  have bound := density_moment t
  rw [ht] at bound
  have obs : (fun z => density t z * cuts gs z) =
      (fun z => 16 * ((readSlot p z * readSlot q z) * cuts gs z)) := by
    funext z
    rw [hd, Nat.mul_assoc]
  rw [obs, expect_scale_left] at bound
  omega

/-- After the normalized tilt 4 q_u q_v the expected number of cuts is at
    most (n+2)/4, hence also n/4+4 as required in the original proof. -/
theorem far_cut_moment {gs : List Size} (a b c d : Slot gs)
    (hac : indexOf a ≠ indexOf c) (had : indexOf a ≠ indexOf d)
    (hbc : indexOf b ≠ indexOf c) (hbd : indexOf b ≠ indexOf d) :
    16 * expect gs (fun z => (freeEnds a b z * freeEnds c d z) * cuts gs z) ≤
      (totalWidth gs + 2) * denom gs := by
  have ac := pair_cut_moment a c hac
  have ad := pair_cut_moment a d had
  have bc := pair_cut_moment b c hbc
  have bd := pair_cut_moment b d hbd
  simp only [freeEnds, Nat.add_mul, Nat.mul_add, expect_add] at ac ad bc bd ⊢
  omega

def supported : (gs : List Size) → Sample gs → Prop
  | [], _ => True
  | g :: gs, z => z.1 < 2 ^ width g ∧ 0 < mass g z.1 ∧ supported gs z.2

private theorem width_small (g : Size) : width g ≤ 7 := by
  have := g.isLt
  unfold width
  omega

private theorem power_small (g : Size) : 2 ^ width g ≤ 128 := by
  have h : ∀ i : Size, 2 ^ width i ≤ 128 := by decide
  exact h g

theorem total_cuts_lower (gs : List Size) (z : Sample gs) (ok : supported gs z) :
    totalWidth gs ≤ 7 * cuts gs z := by
  induction gs with
  | nil => simp [totalWidth, cuts]
  | cons g gs ih =>
    obtain ⟨bound, positive, rest⟩ := ok
    have h : 1 ≤ markCount g z.1 :=
      (supported_cuts g ⟨z.1, Nat.lt_of_lt_of_le bound (power_small g)⟩ positive).1
    have t := ih z.2 rest
    have w := width_small g
    change width g + totalWidth gs ≤ 7 * (markCount g z.1 + cuts gs z.2)
    omega

def edgeBits (g : Size) (m : Nat) := (List.range (width g)).map (selected m)

/-- Streaming test records both the visited run bound and the final run of
    consecutive unmarked original edges. -/
def scan (start : Nat) : List Nat → Bool × Nat
  | [] => (true, start)
  | val :: rest =>
    let next := if val = 0 then start + 1 else 0
    let r := scan next rest
    (decide (next ≤ 12) && r.1, r.2)

theorem scan_append (a b : List Nat) (s : Nat) :
    scan s (a ++ b) =
      ((scan s a).1 && (scan (scan s a).2 b).1, (scan (scan s a).2 b).2) := by
  induction a generalizing s with
  | nil => simp [scan]
  | cons v a ih => simp [scan, ih, Bool.and_assoc]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 40000000 in
private theorem group_scan_finite : ∀ (g : Size) (m : Fin 128) (start : Fin 7),
    0 < mass g m.val →
    (scan start.val (edgeBits g m.val)).1 = true ∧
    (scan start.val (edgeBits g m.val)).2 ≤ 6 := by decide

def flattenBits : (gs : List Size) → Sample gs → List Nat
  | [], _ => []
  | g :: gs, z => edgeBits g z.1 ++ flattenBits gs z.2

theorem forest_scan (gs : List Size) (z : Sample gs) (ok : supported gs z)
    (start : Nat) (short : start ≤ 6) :
    (scan start (flattenBits gs z)).1 = true ∧
    (scan start (flattenBits gs z)).2 ≤ 6 := by
  induction gs generalizing start with
  | nil => simpa [scan, flattenBits] using short
  | cons g gs ih =>
    obtain ⟨bound, positive, rest⟩ := ok
    obtain ⟨first, small⟩ := group_scan_finite g
      ⟨z.1, Nat.lt_of_lt_of_le bound (power_small g)⟩ ⟨start, by omega⟩ positive
    obtain ⟨tail, last⟩ := ih z.2 rest _ small
    simp [flattenBits, scan_append, first, tail, last]

private theorem zero_run_bound (n start : Nat) (good : (scan start (List.replicate n 0)).1 = true)
    (positive : 0 < n) : start + n ≤ 12 := by
  induction n generalizing start with
  | zero => omega
  | succ n ih =>
    simp only [List.replicate_succ, scan, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at good
    by_cases h : n = 0
    · omega
    · have := ih (start + 1) good.2 (by omega)
      omega

/-- Test a circular subrun by scanning two copies. This includes a sequence
    through the boundary between the last and first groups of the cycle. -/
theorem cyclic_uncut_length (gs : List Size) (z : Sample gs) (ok : supported gs z)
    (before after : List Nat) (k : Nat)
    (subrun : flattenBits gs z ++ flattenBits gs z = before ++ (List.replicate k 0 ++ after)) :
    k ≤ 12 := by
  have h1 := forest_scan gs z ok 0 (by decide)
  have h2 := forest_scan gs z ok _ h1.2
  have all_ok : (scan 0 (flattenBits gs z ++ flattenBits gs z)).1 = true := by
    rw [scan_append]
    simp [h1.1, h2.1]
  rw [subrun, scan_append, scan_append] at all_ok
  simp only [Bool.and_eq_true] at all_ok
  by_cases h : k = 0
  · omega
  · have := zero_run_bound k _ all_ok.2.1 (by omega)
    omega

/-- Constructive cyclic grouping: use four edges at a time and put the
    remainder on the last four-edge group. -/
def groupSizes (n : Nat) : List Size :=
  List.replicate (n / 4 - 1) ⟨0, by decide⟩ ++ [⟨n % 4, Nat.mod_lt _ (by decide)⟩]

private theorem width_join (a b : List Size) : totalWidth (a ++ b) = totalWidth a + totalWidth b := by
  induction a with
  | nil => simp [totalWidth]
  | cons g a ih =>
    change width g + totalWidth (a ++ b) = (width g + totalWidth a) + totalWidth b
    rw [ih, Nat.add_assoc]

private theorem width_replicate (g : Size) (n : Nat) :
    totalWidth (List.replicate n g) = width g * n := by
  induction n with
  | zero => simp [totalWidth]
  | succ n ih =>
    simp only [List.replicate_succ]
    change width g + totalWidth (List.replicate n g) = _
    rw [ih, Nat.mul_succ, Nat.add_comm]

theorem grouping_exact (n : Nat) (h : 4 ≤ n) : totalWidth (groupSizes n) = n := by
  unfold groupSizes
  rw [width_join, width_replicate]
  change 4 * (n / 4 - 1) + ((4 + n % 4) + 0) = n
  omega

/-- Coordinate of an edge slot in the linear presentation of a cyclic
    group list. The last edge wraps to the first vertex in the graph. -/
def edgeOffset {gs : List Size} (p : Slot gs) : Nat :=
  match p with
  | .here _ _ pos => pos.val
  | .there g p => width g + edgeOffset p

theorem slot_bounded {gs : List Size} (p : Slot gs) : edgeOffset p < totalWidth gs := by
  induction p with
  | here g gs i =>
    change i.val < width g + totalWidth gs
    have := i.isLt
    omega
  | there g p ih =>
    change width g + edgeOffset p < width g + totalWidth _
    omega

theorem slot_exists {gs : List Size} (i : Nat) (bound : i < totalWidth gs) :
    ∃ p : Slot gs, edgeOffset p = i := by
  induction gs generalizing i with
  | nil => simp [totalWidth] at bound
  | cons g gs ih =>
    by_cases head : i < width g
    · exact ⟨.here g gs ⟨i, head⟩, rfl⟩
    · change i < width g + totalWidth gs at bound
      obtain ⟨q, eq⟩ := ih (i - width g) (by omega)
      refine ⟨.there g q, ?_⟩
      change width g + edgeOffset q = i
      omega

theorem same_group_close {gs : List Size} (p q : Slot gs) (h : indexOf p = indexOf q) :
    edgeOffset p ≤ edgeOffset q + 6 ∧ edgeOffset q ≤ edgeOffset p + 6 := by
  induction p with
  | here g gs i =>
    cases q with
    | here _ _ j =>
      change i.val ≤ j.val + 6 ∧ j.val ≤ i.val + 6
      have hi := i.isLt
      have hj := j.isLt
      have hw := width_small g
      omega
    | there _ q => simp [indexOf] at h
  | there g p ih =>
    cases q with
    | here _ _ j => simp [indexOf] at h
    | there _ q =>
      have he : indexOf p = indexOf q := Nat.add_right_cancel h
      have close := ih q he
      simp only [edgeOffset]
      omega

def incident (n vertex edge : Nat) : Prop :=
  vertex = edge ∨ vertex = edge + 1 ∨ (vertex = 0 ∧ edge + 1 = n)

/-- Both circular routes between the ordered vertices have length >14. -/
def farOnCycle (n u v : Nat) : Prop := u + 14 < v ∧ v + 14 < n + u

theorem far_slots_disjoint {gs : List Size} (u v : Nat) (p q : Slot gs)
    (far : farOnCycle (totalWidth gs) u v)
    (hp : incident (totalWidth gs) u (edgeOffset p))
    (hq : incident (totalWidth gs) v (edgeOffset q)) : indexOf p ≠ indexOf q := by
  intro eq
  have h := same_group_close p q eq
  unfold incident at hp hq
  unfold farOnCycle at far
  omega

def appendSlots (tail : List Size) {gs : List Size} (p : Slot gs) : Slot (gs ++ tail) :=
  match p with
  | .here g rest pos => .here g (rest ++ tail) pos
  | .there g q => .there g (appendSlots tail q)

def prependSlots {gs : List Size} (front : List Size) (p : Slot gs) : Slot (front ++ gs) :=
  match front with
  | [] => p
  | g :: rest => .there g (prependSlots rest p)

theorem group_index_bound {gs : List Size} (p : Slot gs) : indexOf p < gs.length := by
  induction p with
  | here _ gs _ => simp [indexOf]
  | there g p ih => simpa only [indexOf, List.length_cons, Nat.add_lt_add_iff_right] using ih

theorem index_append (tail : List Size) {gs : List Size} (p : Slot gs) :
    indexOf (appendSlots tail p) = indexOf p := by
  induction p with
  | here g rest pos => rfl
  | there g p ih => simp [appendSlots, indexOf, ih]

theorem index_prepend (front : List Size) {gs : List Size} (p : Slot gs) :
    indexOf (prependSlots front p) = front.length + indexOf p := by
  induction front with
  | nil => simp [prependSlots]
  | cons g rest ih => simp [prependSlots, indexOf, ih]; omega

theorem separated_groups {left right : List Size} (p : Slot left) (q : Slot right) :
    indexOf (appendSlots right p) ≠ indexOf (prependSlots left q) := by
  rw [index_append, index_prepend]
  have := group_index_bound p
  omega

theorem read_at_most_one {gs : List Size} (p : Slot gs) (z : Sample gs) : readSlot p z ≤ 1 := by
  induction p with
  | here g gs i => simp only [readSlot, selected]; split <;> decide
  | there g p ih => exact ih z.2

theorem uncut_probability {gs : List Size} (p : Slot gs) :
    4 * expect gs (fun z => 1 - readSlot p z) = 3 * denom gs := by
  have pt : (fun z => readSlot p z + (1 - readSlot p z)) = (fun _ => 1) := by
    funext z
    have := read_at_most_one p z
    omega
  have sum := congrArg (expect gs) pt
  rw [expect_add, expect_const] at sum
  have marg := single_probability p
  omega

def totalEdgeReward {gs : List Size} (es : List (Slot gs × Nat)) := (es.map Prod.snd).sum
def retained {gs : List Size} (es : List (Slot gs × Nat)) (z : Sample gs) :=
  (es.map (fun e => e.2 * (1 - readSlot e.1 z))).sum

/-- Exact expected retained reward for the weighted edges of the cover,
    without any assumption about independence within a group. -/
theorem retained_reward {gs : List Size} (es : List (Slot gs × Nat)) :
    4 * expect gs (retained es) = 3 * (totalEdgeReward es * denom gs) := by
  induction es with
  | nil =>
    change 4 * expect gs (fun _ => 0) = 3 * (0 * denom gs)
    rw [expect_const]
    simp
  | cons edge es ih =>
    obtain ⟨p,w⟩ := edge
    change 4 * expect gs (fun z => w * (1 - readSlot p z) + retained es z) =
      3 * ((w + totalEdgeReward es) * denom gs)
    rw [expect_add, expect_scale_left, Nat.mul_add, ih, Nat.add_mul, Nat.mul_add]
    have H := congrArg (fun x => x*w) (uncut_probability p)
    simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] at H ⊢
    omega

end CutDistribution
