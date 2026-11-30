import Std

namespace SquareChain

-- A degree-four balanced cut with h ≥ 1/4 has its smaller clean side
-- bounded by sixteen dirty chains.
theorem cleanFour (small entering dirty : Nat)
    (cut : small ≤ 8 * entering) (supply : entering ≤ 2 * dirty) :
    small ≤ 16 * dirty := by omega

-- A degree-six balanced cut with h ≥ 3/4 has the stronger coefficient eight.
theorem cleanSix (small entering dirty : Nat)
    (cut : 3 * small ≤ 8 * entering) (supply : entering ≤ 3 * dirty) :
    small ≤ 8 * dirty := by omega

theorem decodeFour (odd small dirty loss : Nat)
    (witness : odd ≤ small + dirty) (cut : small ≤ 16 * dirty)
    (charges : dirty ≤ 2 * loss) : odd ≤ 34 * loss := by omega

theorem decodeSix (odd small dirty loss : Nat)
    (witness : odd ≤ small + dirty) (cut : small ≤ 8 * dirty)
    (charges : dirty ≤ 2 * loss) : odd ≤ 18 * loss := by omega

example : (3 * (4 + 1)) * 34 = 510 := by decide
example : (3 * (6 + 1)) * 18 = 378 := by decide

end SquareChain
