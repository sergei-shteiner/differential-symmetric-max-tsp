import Differential751Verified

/-! Small end-to-end checks from signed binary fractions to the final tour.
The independent optimum here enumerates permutations of the city list. -/
open OrdinaryRationalExactWork (Input)
open RationalInput (Instance score)

private def prices (n seed : Nat) : Instance n := fun i j =>
  let a := min i.val j.val
  let b := max i.val j.val
  let t : Int := Int.ofNat ((a*5+b*7+seed)%13)-6
  if seed=0 then 0 else (t:ℚ)/((a+2*b+seed)%5+1:Nat)

private def verify (n seed : Nat) : IO Unit := do
  let w := prices n seed
  let entries := OrdinaryRationalSerialization.encode w
  let data : Input n := if seed%2=0 then entries else entries.reverse
  let out := Differential751Verified.run data
  let vs := List.range n
  let tours := vs.permutations
  let pay := score w out.1
  let hi := tours.foldl (fun g t => max g (score w t)) (score w vs)
  let lo := tours.foldl (fun g t => min g (score w t)) (score w vs)
  unless out.1.isPerm vs && pay==hi && (lo+(751/1000:ℚ)*(hi-lo)≤pay) do
    throw (IO.userError s!"incorrect tour on order {n}, seed {seed}")
  let exact := OrdinaryRationalExactWork.exact data
  unless out.1==exact.1 && out.2==exact.2+3*n+4 do
    throw (IO.userError s!"unexpected exact-branch cost on order {n}, seed {seed}")

def main : IO Unit := do
  for n in List.range 6 do
    for seed in [0,1,2,7] do verify n seed
  IO.println "Verified the public entry point on 24 signed rational matrices against permutation optima and exact branch charges."
