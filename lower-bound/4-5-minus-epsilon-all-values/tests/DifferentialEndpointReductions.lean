import StrictDifferentialTarget
import Differential751Program
import OrdinaryRationalSerialization

/-! Executable precision checks and exact-branch regression tests for the
two ordinary-to-differential reductions. -/
open StrictDifferentialTarget (numerator denominator parameter)
open RationalInput (Instance score)

private def checkTarget (p q : Nat) (ε : ℚ) (a b k : Nat) : IO Unit := do
  unless numerator p q ε == a && denominator p q ε == b && parameter p q ε == k do
    throw <| IO.userError s!"Incorrect reduced target or precision for {p}/{q} minus {ε}"

-- On these four cities the input order is a minimum tour, of cost −1.
-- Another tour has cost 4/3. Both bounds are checked by enumeration below.
private def mixed : Instance 4 := fun i j =>
  match min i.val j.val, max i.val j.val with
  | 0, 1 => 2/3
  | 0, 2 => -1/2
  | 1, 2 => 1/3
  | 1, 3 => 3/2
  | 2, 3 => -2
  | _, _ => 0

-- With four cities the exact branch skips the ordinary approximation.
private def inputOrder : Differential751Program.Backend := fun n _ =>
  (⟨List.range n, .refl _⟩, 0)

private def checkTour (p q : Nat) (ε : ℚ) (w : Instance 4) (lo hi : ℚ) : IO Unit := do
  let vs := List.range 4
  let values := vs.permutations.map (score w)
  unless values.min? == some lo && values.max? == some hi do
    throw <| IO.userError "Unexpected extrema in the four-city fixture"
  let data := (OrdinaryRationalSerialization.encode w).reverse
  let out := Differential751Program.runAt (parameter p q ε) inputOrder data
  let pay := score w out.1
  unless out.1.isPerm vs && pay == hi && decide (lo + ((p : ℚ)/q-ε)*(hi-lo) ≤ pay) do
    throw <| IO.userError s!"Incorrect tour for {p}/{q} minus {ε}"
  let exact := OrdinaryRationalExactWork.exact data
  unless out.2 == exact.2 + 3*vs.length + 4 do
    throw <| IO.userError "Incorrect cost for the cutoff check and the exact branch"

def main : IO Unit := do
  checkTarget 7 9 (7/900) 77 100 900
  checkTarget 4 5 (1/1000) 799 1000 5000
  checkTarget 7 9 (1/100) 691 900 8100
  checkTarget 4 5 (1/100) 79 100 500
  checkTarget 7 9 (1/36) 3 4 36
  checkTarget 4 5 (1/20) 3 4 20
  checkTarget 7 9 (7/9) 0 1 9
  checkTarget 4 5 (4/5) 0 1 5
  checkTarget 7 9 2 0 1 9
  checkTarget 4 5 2 0 1 5
  for (p,q) in [(7,9),(4,5)] do
    checkTour p q (1/100) mixed (-1) (4/3)
    checkTour p q (1/100) (fun _ _ => -7/4) (-7) (-7)
    checkTour p q 2 mixed (-1) (4/3)
  IO.println "Verified ten fixed precisions and six exact-branch runs for 7/9 and 4/5."
