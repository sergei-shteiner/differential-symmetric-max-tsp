import OperationalCenterProgram

/-! Run the integer center through its actual transition function and
compare both output matrices. The three-city instance changes the initial
factor and exercises negative signed input and a padded binary radius. -/
open CenterBitDistances (Number)
open CenterBitTranslation (Input)
private def finish (n d : Nat) (tbl : Input) (fuel : Nat)
    (s : OperationalCenterProgram.State n tbl) (count : Nat) : Option ((List Number × List (List Nat)) × Nat) :=
  match s with
  | .done z => some (z,count)
  | other => match fuel with
    | 0 => none
    | left+1 => finish n d tbl left (OperationalCenterProgram.step n d tbl other) (count+1)
private def check (n d maxWidth : Nat) (w : Fin n → Fin n → RationalBitPreparation.SignedWord) : IO Unit := do
  let tbl := CenterBitTranslation.chart (FourFifthsSolver.vertices n) CenterBitSeed.key w
  let ref := (CenterBitFull.program n d tbl).1
  match finish n d tbl 1600000 (OperationalCenterProgram.start n tbl) 0 with
  | none => throw <| IO.userError "exhausted center fixture step limit"
  | some (t,count) =>
    unless (t.1.map fun z => (z.pos,z.neg)) == (ref.1.map fun z => (z.pos,z.neg)) && t.2 == ref.2 do
      throw <| IO.userError "potentials or mass disagree"
    unless count ≤ OperationalCenterProgram.budget n d maxWidth do
      throw <| IO.userError "trace exceeded the certified polynomial"
    IO.println s!"n={n} d={d} steps={count}, mass={t.2}"
def main : IO Unit := do
  check 1 0 0 fun _ _ => (false,[])
  check 2 0 3 fun i j => (decide (i.val<j.val),[false,true,false])
  check 3 1 3 fun i j => if (i.val+1)%3=j.val then (false,[true,true,false]) else (true,[true,false])
