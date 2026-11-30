import doubled_graph
import moment_transfer

namespace RefinedDoubledTernary
open GraphMomentTransfer DoubledParityCertificate

def numerator : Nat := 87177447
def denominator : Nat := 87556096

/-- Cross-multiplied forms of the two rational-power tilts used by the new interval trees. -/
theorem cross_power (p q low high : Nat) (base : q ≤ p) (expo : low ≤ high) :
    p^low * q^high ≤ p^high * q^low := by
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le expo
  rw [hk, Nat.pow_add, Nat.pow_add]
  have h := Nat.mul_le_mul_left (p^low * q^low) (Nat.pow_le_pow_left base k)
  simpa only [Nat.mul_comm, Nat.mul_assoc, Nat.mul_left_comm] using h

theorem tilt_lower_endpoint (p q A B low den : Nat) (base : q ≤ p)
    (leaf : low * A ≤ den * B) :
    p^(low*A)*q^(den*B) ≤ p^(den*B)*q^(low*A) :=
  cross_power _ _ _ _ base leaf

theorem tilt_upper_endpoint (p q A B high den : Nat) (base : p ≤ q)
    (leaf : den * B ≤ high * A) :
    p^(high*A)*q^(den*B) ≤ p^(den*B)*q^(high*A) := by
  simpa only [Nat.mul_comm] using cross_power q p (den*B) (high*A) base leaf

theorem budget : ternaryBudgetNumerator 336 7 2 163 101 = 2*2693376 := by decide

theorem ceiling :
    (denominator-numerator) * ternaryWidth 163 101 wordCount edges.length 7 2 =
      denominator * ternaryExcluded 163 moments.1 2 := by
  rw [uniform_moments, graph_valid.2.1]
  decide

theorem strict_improvement :
    numerator*682622976 < 679671907*denominator ∧
    99*denominator < 100*numerator := by decide

/-- Given the source, rounding, circle and physical inequalities, bound every NO tour. -/
theorem no_case (blocks pins error sheets odd changes rails loss reward : Nat)
    (source : moments.1*blocks ≤ wordCount*pins + error)
    (damage : sheets*pins ≤ odd+changes)
    (expansion : 163*changes ≤ 101*rails)
    (physical : 163*odd + 101*rails ≤ loss)
    (total : reward+loss = 2693376*(sheets*blocks)) :
    32768*reward ≤ 87874866576*(sheets*blocks) + sheets*(163*error) := by
  rw [uniform_moments] at source
  change 2341584*blocks ≤ 32768*pins+error at source
  have full : 2*(reward+loss) = ternaryBudgetNumerator 336 7 2 163 101*(sheets*blocks) := by
    rw [budget, total]
    omega
  have h := ternary_no 163 101 32768 2341584 blocks pins error sheets odd changes
    rails loss reward 336 7 2 source damage expansion physical full
  change 2*((163*2341584)*(sheets*blocks)) + 32768*(2*reward) ≤
    32768*(5386752*(sheets*blocks)) + 2*(sheets*(163*error)) at h
  omega

theorem normalized_no_threshold :
    87874866576*denominator = (32768*2693376)*numerator := by decide

theorem positive_gap (a d : Nat) (above : numerator*d < denominator*a) :
    87874866576*d < (32768*2693376)*a := by
  change 87177447*d < 87556096*a at above
  omega

end RefinedDoubledTernary
