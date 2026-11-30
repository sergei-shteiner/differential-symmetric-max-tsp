import transfer_rails

namespace PairedFlow
open RailTransfer

def absoluteError (q profile : Nat) : Nat :=
  ((List.range 4).map fun v =>
    let d := socket q v
    let r := profile / 2^v % 2
    (d - r) + (r - d)).sum

def absoluteCheck (edgeMask : Fin 512) (digits : Fin 81) : Bool :=
  let e := selected edgeMask.val selector
  let q := digits.val
  !acyclicFrom (List.range 8) e || !selectorValid e q ||
    decide (min (absoluteError q 3) (absoluteError q 12) ≤ deficit e q)

/-- The actual number 0, 1 or 2 of exterior incidences is visible at all
    four ports. In particular an absent port observed twice costs two. -/
theorem absolute_selector : ∀ mask q, absoluteCheck mask q = true := by native_decide

def missing (a d : Nat) := (a - d) + (d - a)

/-- Delete an edge at an overfull endpoint. Its other endpoint can lose at
    most one unit while the first gains one. This applies at each step of
    the trimming argument, including when both endpoints are overfull. -/
theorem trimming_step (a b d e : Nat) (overfull : a < d) (used : 0 < e) :
    missing a (d - 1) + missing b (e - 1) ≤ missing a d + missing b e := by
  unfold missing
  omega

end PairedFlow
