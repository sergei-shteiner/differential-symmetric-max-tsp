import Std

namespace PairedCode

def countBit : Bool → Nat
  | false => 0
  | true => 1

theorem cliquePenalty (p q r s : Bool) :
    (countBit p + countBit q + countBit r + countBit s) % 2
      = countBit ((p ^^ q) ^^ (r ^^ s)) := by
  cases p <;> cases q <;> cases r <;> cases s <;> decide

theorem complementaryTriples (p q r : Bool) :
    ((!p) ^^ (!q) ^^ (!r)) = !(p ^^ q ^^ r) := by
  cases p <;> cases q <;> cases r <;> decide

theorem switchParity (p q differentP differentQ : Bool) :
    (p ^^ q) ^^ ((p ^^ differentP) ^^ (q ^^ differentQ)) = differentP ^^ differentQ := by
  cases p <;> cases q <;> cases differentP <;> cases differentQ <;> decide

-- In a word h away from either choice of constant, two cumulative errors
-- adding to h force at least one word to pay ceil(h/2).
theorem oneFar (a b h : Nat) (triangle : h ≤ a + b) :
    (h + 1) / 2 ≤ max a b := by
  have ha := Nat.le_max_left a b
  have hb := Nat.le_max_right a b
  omega

end PairedCode
