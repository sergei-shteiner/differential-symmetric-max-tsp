import rewired_graph
import moment_transfer

namespace FourRangeTernary
open GraphMomentTransfer RewiredParityCertificate

def numerator : Nat := 679671907
def denominator : Nat := 682622976

/-- A counts ordinary crossings and Z the zeros incident to one or two.
Each disjunct gives lower bounds on Z and B for the two forbidden sets. -/
theorem double_ranges (A B Z : Nat) (count : Z+B=A) (twice : 2*B ≤ A) :
    (84*B ≤ A ∧ 83*A ≤ 84*Z) ∨
    (A ≤ 84*B ∧ 60*B ≤ A ∧ 59*A ≤ 60*Z) ∨
    (A ≤ 60*B ∧ 16*B ≤ A ∧ 15*A ≤ 16*Z) ∨
    (A ≤ 16*B ∧ A ≤ 2*Z) := by omega

theorem budget : ternaryBudgetNumerator 168 7 2 121 75 = 2*999936 := by decide

theorem ceiling :
    (denominator-numerator) * ternaryWidth 121 75 wordCount edges.length 7 2 =
      denominator * ternaryExcluded 121 moments.1 2 := by
  rw [uniform_moments, graph_valid.2.1]
  decide

theorem strict_improvement :
    numerator*364019712 < 362447675*denominator ∧
    99*denominator < 100*numerator := by decide

/-- Physical rewards are in units of 1/121 of their normalized values.
The signed-source error is expressed in units of 1/32768 of one pin. -/
theorem no_case (blocks pins error sheets odd changes rails loss reward : Nat)
    (source : moments.1*blocks ≤ wordCount*pins + error)
    (damage : sheets*pins ≤ odd+changes)
    (expansion : 121*changes ≤ 75*rails)
    (physical : 121*odd + 75*rails ≤ loss)
    (total : reward+loss = 999936*(sheets*blocks)) :
    32768*reward ≤ 32624251536*(sheets*blocks) + sheets*(121*error) := by
  rw [uniform_moments] at source
  change 1170672*blocks ≤ 32768*pins+error at source
  have full : 2*(reward+loss) = ternaryBudgetNumerator 168 7 2 121 75*(sheets*blocks) := by
    rw [budget, total]
    omega
  have h := ternary_no 121 75 32768 1170672 blocks pins error sheets odd changes
    rails loss reward 168 7 2 source damage expansion physical full
  change 2*((121*1170672)*(sheets*blocks)) + 32768*(2*reward) ≤
    32768*(1999872*(sheets*blocks)) + 2*(sheets*(121*error)) at h
  omega

theorem normalized_no_threshold :
    32624251536*denominator = (32768*999936)*numerator := by decide

theorem positive_gap (a d : Nat) (above : numerator*d < denominator*a) :
    32624251536*d < (32768*999936)*a := by
  change 679671907*d < 682622976*a at above
  omega

end FourRangeTernary
