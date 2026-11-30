import mixed_bound

namespace MixedWiringBudget

abbrev Device := MixedContact.Mask × MixedContact.Digits

def signalErrors (x : Device) := MixedContact.errors x.2 (MixedContact.pick x.2) true
def railErrors (x : Device) := MixedContact.errors x.2 (MixedContact.pick x.2) false

def observed (D R : Nat) (x : Device) :=
  D*(2*MixedContact.internal x.1 true + MixedContact.exterior x.2 true) +
  R*(2*MixedContact.internal x.1 false + MixedContact.exterior x.2 false)

theorem contact_sum (D R : Nat) (order : R ≤ D) (xs : List Device)
    (valid : ∀ x ∈ xs, MixedContact.feasible x.1 x.2 = true) :
    (xs.map (observed D R)).sum + D*(xs.map signalErrors).sum + R*(xs.map railErrors).sum ≤
      xs.length*(D*9 + R*7) := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have h := MixedContact.local_account R D x.1 x.2 order (valid x (by simp))
    have rest := ih (fun y hy => valid y (List.mem_cons_of_mem _ hy))
    simp only [MixedContact.coefficient, Nat.mul_add] at h
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul, Nat.mul_add,
      observed, signalErrors, railErrors] at *
    omega

def differs (a b : Bool) := if a = b then 0 else 1

structure Hub where
  ab : Bool
  ac : Bool
  bc : Bool
  pa : Bool
  pb : Bool
  pc : Bool

def oddHub (h : Hub) := (xor (xor h.pa h.pb) h.pc).toNat
def hubErrors (h : Hub) :=
  differs h.pa (xor h.ab h.ac) + differs h.pb (xor h.ab h.bc) +
  differs h.pc (xor h.ac h.bc)

/-- Actual incidence parity at each signal port is the XOR of the two possible
incident triangle edges. This covers all eight selections of triangle edges. -/
theorem hub_charge (h : Hub) : oddHub h ≤ hubErrors h := by
  obtain ⟨ab,ac,bc,pa,pb,pc⟩ := h
  cases ab <;> cases ac <;> cases bc <;> cases pa <;> cases pb <;> cases pc <;> decide

structure Rail where
  used : Bool
  pa : Bool
  pb : Bool

def disagreement (r : Rail) := differs r.pa r.pb
def wireErrors (r : Rail) := differs r.pa r.used + differs r.pb r.used

theorem rail_charge (r : Rail) : disagreement r ≤ wireErrors r := by
  obtain ⟨u,a,b⟩ := r
  cases u <;> cases a <;> cases b <;> decide

private theorem sum_le {α : Type} (f g : α → Nat) (each : ∀ x, f x ≤ g x) (xs : List α) :
    (xs.map f).sum ≤ (xs.map g).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simpa using Nat.add_le_add (each x) ih

private theorem checker_price (R D : Nat) (qs : List UniformWeightedSelector.Observation)
    (roles : ∀ x ∈ qs, x.contact = false) :
    (qs.map (fun x => UniformWeightedSelector.budget R D x.contact)).sum = qs.length*(R*16) := by
  induction qs with
  | nil => simp
  | cons x xs ih =>
    have hp := roles x (by simp)
    have tail := ih (fun y hy => roles y (List.mem_cons_of_mem _ hy))
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul, hp, tail]
    simp [UniformWeightedSelector.budget, UniformWeightedSelector.signalBudget,
      UniformWeightedSelector.railBudget, Nat.add_comm]

/-- The incidence equalities identify the same mismatched ports in the device
and the wiring enumerations. No upper bounds on odd hubs or broken rails are
assumed. The checker observations are all-rail devices. -/
theorem physical_budget (D R : Nat) (order : R ≤ D) (cs : List Device)
    (qs : List UniformWeightedSelector.Observation) (hs : List Hub) (rs : List Rail)
    (contacts : ∀ x ∈ cs, MixedContact.feasible x.1 x.2 = true)
    (checkers : ∀ x ∈ qs, UniformWeightedSelector.feasible x = true)
    (onlyCheckers : ∀ x ∈ qs, x.contact = false)
    (signalInventory : (hs.map hubErrors).sum = (cs.map signalErrors).sum)
    (railInventory : (rs.map wireErrors).sum =
      (cs.map railErrors).sum + (qs.map UniformWeightedSelector.rails).sum) :
    (cs.map (observed D R)).sum + (qs.map (UniformWeightedSelector.score R D)).sum +
      D*(hs.map oddHub).sum + R*(rs.map disagreement).sum ≤
      cs.length*(D*9+R*7) + qs.length*(R*16) := by
  have c := contact_sum D R order cs contacts
  have q := UniformWeightedSelector.sum_accounts R D order qs checkers
  rw [checker_price R D qs onlyCheckers] at q
  have h := Nat.mul_le_mul_left D (sum_le oddHub hubErrors hub_charge hs)
  have r := Nat.mul_le_mul_left R (sum_le disagreement wireErrors rail_charge rs)
  rw [signalInventory] at h
  rw [railInventory, Nat.mul_add] at r
  omega

/-- The NO threshold with the local physical loss derived from the observed
devices and their wiring. Graph realization, source soundness, the pin damage
bound, and terminal expansion are supplied by the reduction. -/
theorem tour_no_bound (cs : List Device) (qs : List UniformWeightedSelector.Observation)
    (hs : List Hub) (rs : List Rail) (blocks sheets pins error changes reward : Nat)
    (contacts : ∀ x ∈ cs, MixedContact.feasible x.1 x.2 = true)
    (checkers : ∀ x ∈ qs, UniformWeightedSelector.feasible x = true)
    (onlyCheckers : ∀ x ∈ qs, x.contact = false)
    (signalInventory : (hs.map hubErrors).sum = (cs.map signalErrors).sum)
    (railInventory : (rs.map wireErrors).sum =
      (cs.map railErrors).sum + (qs.map UniformWeightedSelector.rails).sum)
    (weight : reward = (cs.map (observed 163 101)).sum +
      (qs.map (UniformWeightedSelector.score 101 163)).sum)
    (cityCount : cs.length*(163*9+101*7)+qs.length*(101*16) = 2630880*(sheets*blocks))
    (source : DoubledParityCertificate.moments.1*blocks ≤
      DoubledParityCertificate.wordCount*pins + error)
    (damage : sheets*pins ≤ (hs.map oddHub).sum + changes)
    (expansion : 163*changes ≤ 101*(rs.map disagreement).sum) :
    32768*reward ≤ 85826997648*(sheets*blocks)+sheets*(163*error) := by
  have charge := physical_budget 163 101 (by decide) cs qs hs rs contacts checkers
    onlyCheckers signalInventory railInventory
  rw [← weight, cityCount] at charge
  apply MixedPortBound.no_case blocks sheets pins error (hs.map oddHub).sum changes
    (rs.map disagreement).sum (2630880*(sheets*blocks)-reward) reward source damage expansion
  · omega
  · omega

end MixedWiringBudget
