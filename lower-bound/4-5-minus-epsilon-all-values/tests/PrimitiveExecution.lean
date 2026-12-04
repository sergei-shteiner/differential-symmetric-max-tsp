import PrimitiveRunPrint
import PrimitiveFirstPhysical

/-! Run the actual tape loader, heap parser, program driver and output printer
on small fixtures. The expected output words are written out independently of
the production encoders. -/
open PrimitiveTree (Expr)
open PrimitiveInput (Token)
open PrimitiveRunPrint (State)

/-- The parser passes the payload in the right field, with a nil left field.
One advance swaps the first two cities and marks the state ready to return. -/
private def swapFirstTwo : PrimitiveMachine.Program :=
  let state := Expr.var 0
  let tour := state.right
  let swap := Expr.ifNil tour .nil
    (.ifNil tour.right tour (.pair tour.right.left (.pair tour.left tour.right.right)))
  ⟨.ifNil state.left .nil (.pair tour .nil), .pair (.pair .nil .nil) swap⟩

/-- Count completed transitions of the toy solver, independently of parser
advances and of the guard and output phases of the same heap interpreter. -/
private def finishingSolverAdvance : State → Bool
  | .compute (.solve (.eval .advance _ ⟨.done _, _, _, _⟩)) => true
  | _ => false

private def firstHalt (fuel : Nat) (state : State) (ticks advances : Nat) :
    Option (List Bool × Nat × Nat) :=
  match PrimitiveRunPrint.observe state with
  | bits :: _ => some (bits, ticks, advances)
  | [] => match fuel with
    | 0 => none
    | k+1 => firstHalt k (PrimitiveRunPrint.step swapFirstTwo state) (ticks+1)
        (advances + (finishingSolverAdvance state).toNat)

private def check (name : String) (wire : List Token) (expected : List Bool) : IO Unit := do
  let some (out, ticks, advances) := firstHalt 100000 (PrimitiveRunPrint.start wire) 0 0 |
    throw <| IO.userError s!"{name}: failed to halt within the test budget"
  unless out == expected && advances == 1 do
    throw <| IO.userError s!"{name}: got {out} after {advances} solver advances"
  IO.println s!"{name}: first halt after {ticks} steps, {advances} solver advance; output {out}"

private def returnPair : PrimitiveCostedTour.Code where
  start := .var 0
  guard := .var 0
  advance := .pair (.pair .nil .nil) .nil

private def checkPhysical (name : String) (wire : PrimitiveTree.Tree) (expected : Nat) : IO Unit := do
  let initial := (PrimitiveFirstPhysical.boot returnPair wire, 0)
  let tick := PrimitiveFirstPhysical.counted returnPair
  let next := PrimitiveFirstPhysical.next returnPair
  for i in List.range expected do
    let (state, clock) := tick^[i] initial
    unless clock == i && (next state).isSome do
      throw <| IO.userError s!"{name}: stopped early or incorrect clock at {i}"
  for i in [expected, expected+1] do
    let (state, clock) := tick^[i] initial
    let correctOutput := match state with
      | .halt (.pair .nil .nil) => true
      | _ => false
    unless correctOutput && clock == expected && (next state).isNone do
      throw <| IO.userError s!"{name}: incorrect output, successor or clock at {i}"
  IO.println s!"{name}: first physical halt at {expected}, clock then stays fixed"

private def checkSilent : IO Unit := do
  let loop : PrimitiveCostedTour.Code := ⟨.nil, .nil, .nil⟩
  let initial := (PrimitiveFirstPhysical.boot loop .nil, 0)
  for i in List.range 33 do
    let (state, clock) := (PrimitiveFirstPhysical.counted loop)^[i] initial
    unless clock == i && (PrimitiveFirstPhysical.next loop state).isSome do
      throw <| IO.userError s!"silent physical program: incorrect halt or clock at {i}"
  IO.println "silent physical program: no halt through 32 transitions"

def main : IO Unit := do
  check "empty tour" [.empty] [false]
  -- The postfix wire builds [0, 1, 2]. The expected preorder tags encode [1, 0, 2].
  check "three-city tour"
    [.empty, .empty, .bit true, .empty, .bit true, .bit false, .empty, .join, .join, .join]
    [true, true, false, false, true, false, true, true, false, true, false, false, false]
  -- Three transitions for start, two for the guard read, one to enter output, one to halt.
  checkPhysical "physical immediate return" (.pair (.pair .nil .nil) .nil) 7
  -- On nil, the first guard takes three transitions and the pair-building advance takes ten.
  checkPhysical "physical return after one advance" .nil 20
  checkSilent
