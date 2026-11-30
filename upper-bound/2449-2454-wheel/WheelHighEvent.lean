import WheelProofMinimal

namespace WheelHighEvent
open WheelProofMatching WheelProofCuts WheelProofMinimal
variable {I : Type*} [Fintype I] [DecidableEq I] {n j : ℕ}

/-- Existence of a boundary-minimizing deficient cut with the given
checker set in the high-crossing regime. -/
def allowed (a : Arcs I n) (s : Layer (Slots n) j) (π : Equiv.Perm (Slots n)) : Prop :=
  ∃ c, witness a π s.1 c ∧ decide (2*n ≤ 64*crosses (permute π s).1) = true

end WheelHighEvent
