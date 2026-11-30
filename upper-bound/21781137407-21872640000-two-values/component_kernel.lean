import component_graph

/-! Exact kernel calculation on the 2^11 quotient representatives. The elaborator
builds a witness tree from the edge and pin files. The kernel checks the entire
binary tree, every claimed pin, every graph column, and both cardinality sums. -/
namespace ComponentPinKernel
open ComponentParityCertificate

inductive PinTree where
  | leaf (pins : Nat)
  | branch (left right : PinTree)

def freeLabels : List Nat := [3,5,6,7,9,10,11,12,13,14,15]

def graphColumn (label : Nat) : Nat :=
  hubRows.foldr (fun row rest => 2*rest + if row.contains label then 1 else 0) 0

/-- A basis coordinate is the XOR of the indicated free-coordinate columns.
Thus fixing any four basis bits simply translates the 11 free bits. -/
theorem basis_columns :
    ([1,2,4,8] : List Nat).all (fun b =>
      graphColumn b == (freeLabels.filter (fun c => c &&& b != 0)).foldl
        (fun mask c => mask ^^^ graphColumn c) 0) = true := by decide!

open Lean Elab Term in
elab "componentPins% " : term => do
  let ctx ← readThe Lean.Core.Context
  let dir := (System.FilePath.mk ctx.fileName).parent.getD "."
  let mut table : Std.HashMap Nat Nat := {}
  for line in (← IO.FS.readFile (dir / "pin_witnesses.txt")).splitOn "\n" do
    if line.isEmpty then continue
    let [s,p] := (← (line.splitOn " ").mapM fun t =>
      match t.toNat? with | some x => pure x | none => throwError "invalid number")
      | throwError "expected one syndrome and one witness"
    table := table.insert s p
  let mut cols : Array Nat := Array.mkArray 16 0
  for line in (← IO.FS.readFile (dir / "parity_edges.txt")).splitOn "\n" do
    if line.isEmpty then continue
    let [u,v,c] := (← (line.splitOn " ").mapM fun t =>
      match t.toNat? with | some x => pure x | none => throwError "invalid number")
      | throwError "expected three edge fields"
    cols := cols.set! c (cols[c]! ^^^ ((1 <<< u) ||| (1 <<< (21+v))))
  let rec build (labels : List Nat) (mask : Nat) : TermElabM Expr := do
    match labels with
    | [] =>
      let some p := table.get? mask | throwError "missing syndrome witness"
      return mkApp (mkConst ``PinTree.leaf) (toExpr p)
    | c::cs =>
      let left ← build cs mask
      let right ← build cs (mask ^^^ cols[c]!)
      return mkApp2 (mkConst ``PinTree.branch) left right
  build [3,5,6,7,9,10,11,12,13,14,15] 0

def certificate : PinTree := componentPins%

def audit (columns : List Nat) (mask : Nat) (tree : PinTree) : Option (Nat × Nat) :=
  match columns, tree with
  | [], .leaf pins =>
    if pins &&& mask == pins && card pins ≤ partSize &&
       edges.all (fun (u,v,_) => !(pins.testBit u && pins.testBit (partSize+v))) then
      some (card pins, card mask)
    else none
  | c::cs, .branch l r => do
      let (pl,ol) ← audit cs mask l
      let (pr,or_) ← audit cs (mask ^^^ c) r
      pure (pl+pr,ol+or_)
  | _, _ => none

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem representative_moments :
    audit (freeLabels.map graphColumn) 0 certificate = some (27450,43008) := by decide!

theorem sixteen_translates : 16*27450 = 439200 ∧ 16*43008 = 688128 := by decide

end ComponentPinKernel

#print axioms ComponentPinKernel.representative_moments
