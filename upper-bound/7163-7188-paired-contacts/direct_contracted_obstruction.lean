import Std

namespace WeightedWheelCut

/-- One 132-city circle has twelve contacts at multiples of eleven. -/
def checker (i : Fin 120) : Nat := i.val + i.val / 10 + 1

/-- Rectangular transposition gives an explicit perfect matching. -/
def partner (i : Fin 120) : Fin 120 :=
  ⟨10 * (i.val % 12) + i.val / 12, by omega⟩

def inversePartner (j : Fin 120) : Fin 120 :=
  ⟨12 * (j.val % 10) + j.val / 10, by omega⟩

theorem perfect_matching :
    (∀ i, inversePartner (partner i) = i) ∧ (∀ j, partner (inversePartner j) = j) := by
  decide

def top (j : Nat) : Bool := j ≤ 11

def bottom (j : Nat) : Bool := j < 110 && j % 11 ≤ 1

def transitions (side : Nat → Bool) : Nat :=
  ((List.range 132).filter fun j => side j != side ((j+1)%132)).length

def markedContacts (side : Nat → Bool) : Nat :=
  ((List.range 12).filter fun c => side (11*c)).length

def cutMatching : Nat :=
  ((List.range 120).filter fun j =>
    let i : Fin 120 := ⟨j % 120, Nat.mod_lt _ (by decide)⟩
    top (checker i) != bottom (checker (partner i))).length

theorem cut_counts : transitions top = 2 ∧ transitions bottom = 20 ∧
    cutMatching = 0 ∧ markedContacts top = 2 ∧ markedContacts bottom = 10 := by
  decide

theorem strictly_violates :
    let contacts := markedContacts top + markedContacts bottom
    transitions top + transitions bottom + 2 * cutMatching <
      2 * min contacts (24 - contacts) := by
  decide

end WeightedWheelCut
