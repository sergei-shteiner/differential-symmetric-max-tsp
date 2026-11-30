import wiring_budget
import cross_kernel

namespace PairedMixed1008
open MixedWiringBudget CrossParityCertificate CrossPinKernel

def pairsPerBlock : Nat := 3 * (partSize / 2)
def blockBudget (D R : Nat) : Nat := (2*pairsPerBlock) * (9*D + 63*R)

theorem graph_dimensions : edges.length = 2*pairsPerBlock ∧
    2*pairsPerBlock = 1008 ∧ 7*pairsPerBlock = 3528 := by
  rw [graph_valid.2.1]
  decide

/-- One Hamiltonian tour, expressed through its two device inventories, wiring,
    decoded pin statistic, and the inequalities supplied by the reduction. -/
structure ObservationData (D R : Nat) where
  cs : List Device
  qs : List UniformWeightedSelector.Observation
  hs : List Hub
  rs : List Rail
  blocks : Nat
  sheets : Nat
  pins : Nat
  error : Nat
  changes : Nat
  reward : Nat
  priceOrder : R ≤ D
  contacts : ∀ x ∈ cs, MixedContact.feasible x.1 x.2 = true
  checkers : ∀ x ∈ qs, UniformWeightedSelector.feasible x = true
  onlyCheckers : ∀ x ∈ qs, x.contact = false
  signalInventory : (hs.map hubErrors).sum = (cs.map signalErrors).sum
  railInventory : (rs.map wireErrors).sum =
    (cs.map railErrors).sum + (qs.map UniformWeightedSelector.rails).sum
  weight : reward = (cs.map (observed D R)).sum + (qs.map (UniformWeightedSelector.score R D)).sum
  contactCount : cs.length = (2*pairsPerBlock)*(sheets*blocks)
  checkerCount : qs.length = (7*pairsPerBlock)*(sheets*blocks)
  source : pinMass*blocks ≤ wordCount*pins + error
  damage : sheets*pins ≤ (hs.map oddHub).sum + changes
  expansion : D*changes ≤ R*(rs.map disagreement).sum

theorem inventory_budget (D R units : Nat) :
    ((2*pairsPerBlock)*units)*(D*9+R*7) + ((7*pairsPerBlock)*units)*(R*16) =
      blockBudget D R * units := by
  have unit : 2*(D*9+R*7) + 7*(R*16) = 2*(9*D+63*R) := by omega
  calc
    _ = (pairsPerBlock*units)*(2*(D*9+R*7)) + (pairsPerBlock*units)*(7*(R*16)) := by ac_rfl
    _ = blockBudget D R * units := by
      rw [← Nat.mul_add, unit]
      unfold blockBudget
      ac_rfl

/-- Every observation satisfying the two wiring inventories obeys the finite NO
    bound for its prices. The 1008-contact source and its error use the same blocks. -/
theorem tour_no_bound {D R : Nat} (x : ObservationData D R) :
    wordCount*x.reward + (D*pinMass)*(x.sheets*x.blocks) ≤
      (wordCount*blockBudget D R)*(x.sheets*x.blocks) + x.sheets*(D*x.error) := by
  have charge := physical_budget D R x.priceOrder x.cs x.qs x.hs x.rs x.contacts x.checkers
    x.onlyCheckers x.signalInventory x.railInventory
  rw [← x.weight, x.contactCount, x.checkerCount, inventory_budget] at charge
  have damage := Nat.mul_le_mul_left D x.damage
  rw [Nat.mul_add, Nat.mul_left_comm D x.sheets] at damage
  have expansion := x.expansion
  have accounted : x.reward + x.sheets*(D*x.pins) ≤ blockBudget D R*(x.sheets*x.blocks) := by
    omega
  have physical : wordCount*x.reward + wordCount*(x.sheets*(D*x.pins)) ≤
      (wordCount*blockBudget D R)*(x.sheets*x.blocks) := by
    simpa only [Nat.mul_add, Nat.mul_assoc] using Nat.mul_le_mul_left wordCount accounted
  have source : (D*pinMass)*(x.sheets*x.blocks) ≤
      wordCount*(x.sheets*(D*x.pins)) + x.sheets*(D*x.error) := by
    have scaled := Nat.mul_le_mul_left (x.sheets*D) x.source
    rw [Nat.mul_add] at scaled
    simpa only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using scaled
  omega

#print axioms tour_no_bound
end PairedMixed1008
