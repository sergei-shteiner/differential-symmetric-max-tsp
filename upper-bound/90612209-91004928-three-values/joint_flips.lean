import Std

namespace CheckerJointFlip

/-- From a checker at zero, an arm is a direct edge to the far checker or a
path to it through a contact. Booleans are the original colours. -/
inductive Arm
  | direct (far : Bool)
  | marked (contact far : Bool)

def cut (a b : Bool) : Nat := if a = b then 0 else 1

def armCost (center : Bool) : Arm → Nat
  | .direct far => cut center far
  | .marked contact far => cut center contact + cut contact far

def raw : Arm → Nat
  | .direct far | .marked _ far => cut false far

def ordinary : Arm → Nat
  | .direct far => cut false far
  | .marked _ _ => 0

def physical : Arm → Nat
  | .direct far | .marked far _ => cut false far

/-- This contact can be flipped with the checker to recover two more crossings
than flipping that checker alone. It changes originally 0,0,1 into 1,1,1. -/
def hidden : Arm → Bool
  | .marked false true => true
  | _ => false

def sumArms (f : Arm → Nat) : List Arm → Nat
  | [] => 0
  | a :: as => f a + sumArms f as

/-- Flip the checker. Also flip its first hidden contact, if there is one. -/
def jointCost : List Arm → Nat
  | [] => 0
  | a :: as => if hidden a then sumArms (armCost true) as else armCost true a + jointCost as

private theorem oneArm_toggle (a : Arm) :
    armCost true a + 2 * physical a = armCost false a + 1 := by
  cases a with
  | direct far => cases far <;> decide
  | marked c far => cases c <;> cases far <;> decide

private theorem oneArm_without_hidden (a : Arm) (h : hidden a = false) : raw a ≤ physical a := by
  cases a with
  | direct far => cases far <;> decide
  | marked c far => cases c <;> cases far <;> simp [hidden, physical, raw, cut] at *

private theorem oneArm_ordinary (a : Arm) : ordinary a ≤ physical a := by
  cases a with
  | direct far => cases far <;> decide
  | marked c far => cases c <;> cases far <;> decide

private theorem hidden_two (a : Arm) (h : hidden a = true) : armCost true a = 2 := by
  cases a with
  | direct far => cases far <;> simp [hidden] at h
  | marked c far => cases c <;> cases far <;> simp [hidden, armCost, cut] at *

theorem solo_toggle (as : List Arm) :
    sumArms (armCost true) as + 2 * sumArms physical as = sumArms (armCost false) as + as.length := by
  induction as with
  | nil => decide
  | cons a as ih =>
    have h := oneArm_toggle a
    simp only [sumArms, List.length_cons]
    omega

private theorem ordinary_le_physical (as : List Arm) : sumArms ordinary as ≤ sumArms physical as := by
  induction as with
  | nil => decide
  | cons a as ih => exact Nat.add_le_add (oneArm_ordinary a) ih

private theorem raw_le_physical_if_no_hidden (as : List Arm) (h : as.any hidden = false) :
    sumArms raw as ≤ sumArms physical as := by
  induction as with
  | nil => decide
  | cons a as ih =>
    simp only [List.any_cons, Bool.or_eq_false_iff] at h
    exact Nat.add_le_add (oneArm_without_hidden a h.1) (ih h.2)

private theorem joint_saves_extra (as : List Arm) :
    jointCost as + (if as.any hidden then 2 else 0) = sumArms (armCost true) as := by
  induction as with
  | nil => decide
  | cons a as ih =>
    cases ha : hidden a with
    | false =>
      simp only [jointCost, ha, Bool.false_eq_true, ↓reduceIte, List.any_cons, Bool.false_or, sumArms]
      omega
    | true =>
      have h := hidden_two a ha
      simp [jointCost, ha, sumArms, h, Nat.add_comm]

/-- Four physical incident arms suffice. If at least three raw transitions and
at least two ordinary crossings meet a zero checker, one checker flip, possibly
accompanied by just one incident contact flip, saves at least two cut edges. -/
theorem joint_flip (as : List Arm) (four : as.length = 4)
    (ho : 2 ≤ sumArms ordinary as) (hr : 3 ≤ sumArms raw as) :
    jointCost as + 2 ≤ sumArms (armCost false) as := by
  have toggled := solo_toggle as
  rw [four] at toggled
  have p := ordinary_le_physical as
  have gain := joint_saves_extra as
  cases h : as.any hidden with
  | false =>
    have high := raw_le_physical_if_no_hidden as h
    simp [h] at gain
    omega
  | true =>
    simp [h] at gain
    omega

/-- The physical cost comparison implies strict improvement of 129 c - 80 J
if the minority contact count falls by at most one. Scores are cross-added. -/
theorem violates_optimality (cOld cNew jOld jNew : Nat)
    (contact : cOld ≤ cNew+1) (boundary : jNew+2 ≤ jOld) :
    129*cOld + 80*jNew < 129*cNew + 80*jOld := by omega

/-- With one original contact moved, the minority count falls by at most one.
Either direction of the colour change follows from the two lower bounds. -/
theorem minority_change (p q p' q' : Nat) (hp : p ≤ p'+1) (hq : q ≤ q'+1) :
    min p q ≤ min p' q' + 1 := by omega

/-- Each ordinary crossing is incident to one one-checker. If a one-checker has
at most one ordinary crossing, A counts edges as well as one endpoints. Thus
A=S+2B for the ordinary zero singles S and doubles B. -/
theorem zero_count_split (a singles doubles : Nat) (incident : a = singles + 2*doubles) :
    (4*doubles ≤ a → 3*a ≤ 4*(singles+doubles)) ∧
    (a ≤ 4*doubles → a ≤ 2*(singles+doubles) ∧ a ≤ 4*doubles) := by omega

/-- A marked gap cannot neighbour another marked gap under a seven-step period.
Thus a zero checker with two raw transitions has at least one ordinary crossing.
Checked for both orientations of a single marked arm. -/
theorem raw_double_has_ordinary (left right : Arm) (marksSeparated :
    (∃ b, left = Arm.direct b) ∨ (∃ b, right = Arm.direct b))
    (double : raw left + raw right = 2) :
    1 ≤ ordinary left + ordinary right := by
  rcases marksSeparated with ⟨b, rfl⟩ | ⟨b, rfl⟩
  · cases b <;> cases right with
    | direct r => cases r <;> simp [ordinary, raw, cut] at *
    | marked c r => cases r <;> simp [ordinary, raw, cut] at *
  · cases b <;> cases left with
    | direct l => cases l <;> simp [ordinary, raw, cut] at *
    | marked c l => cases l <;> simp [ordinary, raw, cut] at *

private theorem ordinary_le_raw (a : Arm) : ordinary a ≤ raw a := by
  cases a with
  | direct far => cases far <;> decide
  | marked c far => cases c <;> cases far <;> decide

/-- Zero matching restrictions in the two certificate tables. An ordinary
zero double cannot meet a raw zero single or double. Similarly an ordinary
zero single cannot meet a raw zero double. In the latter case one ordinary
crossing on the second circle follows from the separation of marked gaps. -/
theorem forbidden_zero_pair (a b c d : Arm)
    (separated : (∃ bit, c = Arm.direct bit) ∨ (∃ bit, d = Arm.direct bit))
    (pair : (2 ≤ ordinary a + ordinary b ∧ 1 ≤ raw c + raw d) ∨
            (1 ≤ ordinary a + ordinary b ∧ raw c + raw d = 2)) :
    jointCost [a,b,c,d] + 2 ≤ sumArms (armCost false) [a,b,c,d] := by
  have ha := ordinary_le_raw a
  have hb := ordinary_le_raw b
  apply joint_flip [a,b,c,d] rfl
  · simp only [sumArms, Nat.add_zero]
    rcases pair with h | h
    · omega
    · have hc := raw_double_has_ordinary c d separated h.2
      omega
  · simp only [sumArms, Nat.add_zero]
    rcases pair with h | h <;> omega

/-- Summing zero degrees 0, 1 or 2 counts ordinary crossings once at their
zero endpoint. Each singleton contributes one and each double contributes two. -/
theorem zero_degree_sum (degrees : List (Fin 3)) :
    (degrees.map Fin.val).sum = degrees.count 1 + 2*degrees.count 2 := by
  induction degrees with
  | nil => decide
  | cons d ds ih =>
    have casesD : d = 0 ∨ d = 1 ∨ d = 2 := by
      rcases d with ⟨x, hx⟩
      have : x = 0 ∨ x = 1 ∨ x = 2 := by omega
      rcases this with rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
    rcases casesD with rfl | rfl | rfl <;>
      simp [List.count_cons, ih] <;> omega

end CheckerJointFlip
