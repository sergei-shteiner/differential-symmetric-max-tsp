import Std

namespace ChunkShuffle

def tilt : Nat := 37^16 * 263^2

/-- Clears denominators in the 1608th power of the final exponential moment.
    The 4 local template tolerances and the NO error 1/100000 are included. -/
theorem strict_moment :
    100001^(4*1608) * 38^(3*1608) * 2^603 * 264^4221 * tilt^8 *
      (50001*tilt+49999)^1608 <
    100000^(4*1608) * 37^(3*1608) * 263^4221 * (100000*tilt)^1608 := by
  native_decide

/-- H/M = 51/2 and kappa = 1/201 give an excluded fraction 2/10251. -/
theorem budget : 51 * 201 = 10251 ∧ 10251 - 2 = 10249 := by decide

end ChunkShuffle
