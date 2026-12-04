import Operational751Verified
import OrdinaryRationalSerialization

/-! Run the no-fuel interpreter and separately count first-order transitions
to its first halt. Check the signed tour against exhaustive rational optima. -/
open Operational751Verified
open RationalInput (Instance score)
open OrdinaryRationalSerialization (encode valid)

private def drive {n : Nat} : Nat → OperationalClock.State (State n) (List Nat) → Nat →
    Option (List Nat × Nat × Nat)
  | _, .halted xs t, observed => some (xs,t,observed)
  | 0, _, _ => none
  | k+1, state, observed => drive k (step state) (observed+1)

private def check {n : Nat} (w : Instance n) (sym : ∀ i j,w i j=w j i) : IO Unit := do
  let data := encode w
  let (out,t) := run data w (valid w) sym
  let some (xs,ticks,observed) := drive 1000000 (start data) 0 |
    throw <| IO.userError s!"clocked program exceeded test allowance at n={n}"
  let cities := List.range n
  let opt := cities.permutations.foldl (fun wgt x => max wgt (score w x)) (score w cities)
  unless xs == out && ticks == observed && t == observed && out == (Differential751Verified.run data).1 &&
      out.isPerm cities && score w out == opt do
    throw <| IO.userError s!"clock, source equivalence, or route mismatch at n={n}"
  IO.println s!"n={n}: exact first halt at {t} transitions; source charge {(Differential751Verified.run data).2}"

def main : IO Unit := do
  check (n:=0) (fun _ _ => 0) (fun _ _ => rfl)
  check (n:=1) (fun _ _ => -1/127) (fun _ _ => rfl)
  let w : Instance 4 := fun i j => if i.val+j.val = 3 then (-7/3 : ℚ) else ((min i.val j.val+2 : Nat) : ℚ)/5
  check w (by intro i j; simp [w,Nat.add_comm,min_comm])
