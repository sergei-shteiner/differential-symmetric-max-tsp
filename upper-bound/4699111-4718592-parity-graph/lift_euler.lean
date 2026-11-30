import Std

namespace EulerLift

def change (a b : Bool) : Nat := if a == b then 0 else 1

abbrev Slot := Bool × Bool

def targetSwitch (a b : Slot) := change a.1 b.1
def actualSwitch (a b : Slot) := change a.2 b.2
def err (a : Slot) := change a.1 a.2

theorem oneEdge (a b : Slot) :
    targetSwitch a b ≤ actualSwitch a b + err a + err b := by
  obtain ⟨at₁, aa⟩ := a
  obtain ⟨bt, ba⟩ := b
  cases at₁ <;> cases aa <;> cases bt <;> cases ba <;> decide

-- A path starts at a, visits the middle slots, then takes a final edge to z.
def edgeSum (f : Slot → Slot → Nat) (a : Slot) (middle : List Slot) (z : Slot) : Nat :=
  match middle with
  | [] => f a z
  | b :: tail => f a b + edgeSum f b tail z

-- The last endpoint is excluded, so closing the path counts each position once.
def departures (a : Slot) (middle : List Slot) : Nat :=
  match middle with
  | [] => err a
  | b :: tail => err a + departures b tail

theorem pathComparison (a z : Slot) (middle : List Slot) :
    edgeSum targetSwitch a middle z + err a
      ≤ edgeSum actualSwitch a middle z + 2 * departures a middle + err z := by
  induction middle generalizing a with
  | nil =>
    simp only [edgeSum, departures]
    have := oneEdge a z
    omega
  | cons b tail ih =>
    simp only [edgeSum, departures]
    have hTail := ih b
    have hEdge := oneEdge a b
    omega

theorem circleComparison (a : Slot) (middle : List Slot) :
    edgeSum targetSwitch a middle a
      ≤ edgeSum actualSwitch a middle a + 2 * departures a middle := by
  have := pathComparison a a middle
  omega

-- p and q count the two target classes in the original incident clause slots.
theorem completeCut (p q : Nat) :
    (p + q) * min p q ≤ 2 * (p * q) := by
  by_cases h : p ≤ q
  · rw [Nat.min_eq_left h, Nat.add_mul, Nat.mul_comm q p]
    have := Nat.mul_le_mul_left p h
    omega
  · have h' : q ≤ p := by omega
    rw [Nat.min_eq_right h', Nat.add_mul]
    have := Nat.mul_le_mul_right q h'
    omega

-- For an Euler tape visiting every ordered pair once, the cut count is 2pq.
theorem oneRole (a : Slot) (middle : List Slot) (p q : Nat)
    (hEuler : edgeSum targetSwitch a middle a = 2 * (p * q)) :
    (p + q) * min p q ≤ edgeSum actualSwitch a middle a + 2 * departures a middle := by
  have hCut := completeCut p q
  have hCompare := circleComparison a middle
  omega

-- The D=32 role-replacement recurrence, with coefficients doubled.
theorem stageTwo (c₀ j₀ c₁ jo jn : Nat)
    (hError : 16 * c₀ ≤ 2 * c₁ + 32 * jo + jn) (hVar : j₀ ≤ jo) :
    8 * (2 * c₀ + j₀) ≤ 2 * c₁ + 40 * (jo + jn) := by omega

theorem stageThree (c₁ j₁ c₂ jo jn : Nat)
    (hError : 16 * c₁ ≤ 2 * c₂ + 32 * jo + jn) (hVar : j₁ ≤ jo) :
    8 * (2 * c₁ + 40 * j₁) ≤ 2 * c₂ + 352 * (jo + jn) := by omega

theorem rescaleFinal (c j : Nat) : 2 * c + 352 * j ≤ 352 * (2 * c + j) := by omega

end EulerLift
