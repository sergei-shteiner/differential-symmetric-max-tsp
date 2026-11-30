import Std

namespace ShortCircle

/-- The finite NO bound, with the source error in units of 1/512.
    The source test and the tour decoder supply the two score inequalities. -/
theorem no_reward (sheets blocks score error reward lost : Nat)
    (source : 4859 * blocks ≤ 512 * score + error)
    (decode : sheets * score ≤ 2 * lost)
    (cities : reward + lost = 1152 * (sheets * blocks)) :
    1024 * reward ≤ 1174789 * (sheets * blocks) + sheets * error := by
  have scaled := Nat.mul_le_mul_left sheets source
  have norm (a b : Nat) : sheets * (a * b) = a * (sheets * b) := by
    rw [← Nat.mul_assoc, Nat.mul_comm sheets a, Nat.mul_assoc]
  rw [Nat.mul_add, norm, norm] at scaled
  omega

theorem exact_denominator : 1024 * 1152 = 1179648 := by decide

theorem strictly_improves :
    1174789 * 1198080 < 1193221 * 1179648 := by decide

end ShortCircle
