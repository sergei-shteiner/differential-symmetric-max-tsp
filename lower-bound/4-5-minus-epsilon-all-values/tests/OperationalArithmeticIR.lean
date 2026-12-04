import Lean.Compiler.IR.EmitUtil
import Operational751Verified

/-! Inspect the operands of arithmetic operations reachable from the public
initial state and one transition in Lean 4.14 IR. This is a compiler regression
test. It relies on the compiler's translation of well-typed constructor fields
and on the interpretation of naturals and signed magnitudes on the pointer machine. -/
namespace OperationalArithmeticIR
open Lean IR

/-- These four constructor fields become object projections in the pinned IR.
Check the declared source types at the indicated positions: the first field of
`filtering` is unbounded, whereas its second field is a five-way choice. -/
private def choices : List (Name × Nat) :=
  [(`OperationalAssignmentCertified.Control.choice, 0), (`OperationalAssignmentCertified.Frame.compare, 0),
   (`OperationalTravelBatch.Control.choice, 0), (`OperationalTravelBatch.Frame.filtering, 1)]

example (b : Bool) : b.toNat ≤ 1 := by cases b <;> decide

private def checkChoiceFields : MetaM Unit := do
  for (ctor, index) in choices do
    let info ← getConstInfoCtor ctor
    Meta.forallTelescopeReducing info.type fun fields _ => do
      unless info.numParams == 0 do throwError "Unexpected parameters in {ctor}"
      let some field := fields[index]? | throwError "Missing field {index} in {ctor}"
      let type ← Meta.inferType field
      unless ← Meta.isDefEq type (mkApp (mkConst `Fin) (mkNatLit 5)) do
        throwError "Expected Fin 5 at {ctor} field {index}, got {type}"

/-- Static information available along one IR control-flow path. Magnitudes
are upper bounds. The constructor tag is known only in its matching case. -/
private structure Facts where
  magnitudes : List (Nat × Nat) := []
  tags : List (Nat × Name) := []

private def magnitude (f : Facts) : Arg → Option Nat
  | .var v => f.magnitudes.lookup v.idx
  | .irrelevant => none

/-- Evaluate straight-line, closed numeric definitions as bounds. Unrecognised
operations and recursive/large definitions simply return unknown. -/
private def closedBound (env : Environment) : Nat → Name → Option Nat
  | 0, _ => none
  | fuel+1, name => do
    let .fdecl (xs := ps) (body := body) .. ← findEnvDecl env name | none
    guard ps.isEmpty
    let rec go (facts : Facts) (b : FnBody) : Option Nat := do
      match b with
      | .ret a => magnitude facts a
      | .vdecl v _ exp rest =>
        let bound ← match exp with
          | .lit (.num k) => some k
          | .fap callee args =>
            if args.isEmpty then closedBound env fuel callee
            else if [`Int.ofNat, `Int.neg].contains callee then magnitude facts (← args[0]?)
            else none
          | _ => none
        go {facts with magnitudes := (v.idx,bound)::facts.magnitudes} rest
      | _ => none
    go {} body

private def bound (env : Environment) (facts : Facts) (exp : IR.Expr) : Option Nat := do
  match exp with
  | .lit (.num k) => some k
  | .proj field object =>
    let tag ← facts.tags.lookup object.idx
    guard (choices.lookup tag == some field)
    some 4
  | .fap fn args =>
    if args.isEmpty then closedBound env 6 fn
    else if fn == `Bool.toNat then some 1
    else if [`Int.ofNat, `Int.neg, `Int.natAbs].contains fn then magnitude facts (← args[0]?)
    else none
  | _ => none

private def fixedFunctions := [`TourAlgorithm.capacity, `TourAlgorithm.cutoff]

private def checkCall (env : Environment) (caller callee : Name) (args : Array Arg) (facts : Facts)
    (partialCall : Bool) : Except String Nat := do
  -- Enforce the caller condition on every reference, including closure creation.
  if fixedFunctions.contains callee then
    let zeroArgs := (findEnvDecl env caller).any (·.params.isEmpty)
    unless !partialCall && (zeroArgs || fixedFunctions.contains caller) do
      throw s!"Dynamic call to fixed cutoff arithmetic: {caller} → {callee}"
  let some decl := findEnvDecl env callee | throw s!"Missing IR for {callee}"
  unless decl.isExtern do return 0
  let values := args.map (magnitude facts)
  let small (i max : Nat) : Bool := (values[i]?.join).any (· ≤ max)
  let fixed := fixedFunctions.contains caller
  let allowed :=
    if callee == `Nat.add then args.size == 2 && (small 1 2 || fixed)
    else if callee == `Nat.sub then args.size == 2 && small 1 1
    else if callee == `Nat.decEq then args.size == 2 && (small 0 4 || small 1 4)
    else if callee == `Nat.decLe then args.size == 2 && small 0 3
    else if callee == `Int.decLt then args.size == 2 && (small 0 1 || small 1 1)
    else if callee == `Int.neg then args.size == 1 && small 0 1
    else if [`Int.ofNat, `Int.natAbs, `Int.negSucc].contains callee then args.size == 1
    else if [`Nat.pow, `Nat.mul].contains callee then args.size == 2 && fixed
    else false
  unless !partialCall && allowed do
    throw s!"Unreviewed primitive operands in {caller} → {callee}: {repr values}"
  return 1

private partial def scan (env : Environment) (caller : Name) (facts : Facts) (body : FnBody) : Except String Nat := do
  match body with
  | .vdecl v _ exp rest =>
    let hits ← match exp with
      | .fap c xs => checkCall env caller c xs facts false
      | .pap c xs => checkCall env caller c xs facts true
      | _ => pure 0
    let f := match bound env facts exp with
      | some k => {facts with magnitudes := (v.idx,k)::facts.magnitudes}
      | none => facts
    return hits + (← scan env caller f rest)
  | .jdecl _ _ sub rest => return (← scan env caller facts sub) + (← scan env caller facts rest)
  | .case _ subject _ alts => alts.foldlM (fun total alt => do
      let f := match alt with
        | .ctor info _ => {facts with tags := (subject.idx,info.name)::facts.tags}
        | .default _ => facts
      return total + (← scan env caller f alt.body)) 0
  | other => if other.isTerminal then return 0 else scan env caller facts other.body

private partial def audit (env : Environment) (todo : List Name) (seen : NameSet := {}) : Except String Nat := do
  match todo with
  | [] => return 0
  | name :: rest =>
    if seen.contains name then return ← audit env rest seen
    let some decl := findEnvDecl env name | throw s!"No compiled code for {name}"
    let n ← match decl with
      | .fdecl (body := b) .. => scan env name {} b
      | .extern .. => pure 0
    return n + (← audit env ((collectUsedDecls env decl).toList ++ rest) (seen.insert name))

@[noinline] private def addTwoInputs (a b : Nat) := a + b
@[noinline] private def compareTwoInputs (a b : Nat) := decide (a = b)
@[noinline] private def cutoffOnInput (a : Nat) := TourAlgorithm.cutoff a

run_cmd do
  Elab.Command.liftTermElabM checkChoiceFields
  let env ← getEnv
  let .ok count := audit env [`Operational751Verified.step, `Operational751Verified.start]
    | throwError "{repr (audit env [`Operational751Verified.step, `Operational751Verified.start])}"
  for (root, bad) in [(``addTwoInputs, `Nat.add), (``compareTwoInputs, `Nat.decEq),
      (``cutoffOnInput, `TourAlgorithm.cutoff)] do
    match audit env [root] with
    | .error e => unless (e.splitOn bad.toString).length > 1 do throwError "Wrong diagnostic: {e}"
    | .ok _ => throwError "Missing negative-control rejection for {root}"
  logInfo m!"Arithmetic operand checks passed at {count} primitive sites; three negative controls rejected."

end OperationalArithmeticIR

def main : IO Unit := pure ()
