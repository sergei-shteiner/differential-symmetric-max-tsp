import Lean.Compiler.IR.EmitUtil
import Operational751Verified

/-! Inspect the reachable compiled bodies of the public interpreter in Lean 4.14.
Run `lean --trust=0 --run tests/OperationalRuntimeIR.lean` in the proof directory
with its compiled modules and pinned Mathlib on `LEAN_PATH`. The graph follows
named full applications and constructed closures. This diagnostic checks for
changes to reviewed calls and loops. A Turing-machine simulation would require
a separate proof. -/
namespace OperationalRuntimeIR
open Lean

private def required := [`OperationalClock.execute._rarg, `OperationalExact751.step, `OperationalCenterProgram.step,
  `OperationalFactorFromMatrix.step, `OperationalExteriorProgram.step, `OperationalRepairMachine.step]
private def forbidden := [`Nat.find, `Classical.choice, `Differential751Verified.run]
private def externals := [`Int.decLt, `Int.natAbs, `Int.neg, `Int.negSucc, `Int.ofNat,
  `Nat.add, `Nat.decEq, `Nat.decLe, `Nat.mul, `Nat.pow, `Nat.sub]
private def loops := [`OperationalClock.execute._rarg, `Fin.foldr.loop._rarg, `List.reverseAux._rarg]

/-- In the compiled program the two fixed cutoff constants account for
nonlinear arithmetic. The assignment table builds a five-element list.
The path-joining helper is entered with a singleton on the left. -/
private def reviewedCallers : List (Name × List Name) :=
  [(`OperationalClock.execute._rarg, [`Operational751Verified.run, `OperationalClock.execute._rarg]),
   (`Nat.pow, [`TourAlgorithm.capacity]),
   (`Nat.mul, [`TourAlgorithm.capacity, `TourAlgorithm.cutoff]),
   (`TourAlgorithm.capacity, [`OperationalPublic751.center._closed_1, `TourAlgorithm.cutoff]),
   (`TourAlgorithm.cutoff, [`Operational751Dispatch.initial._closed_1]),
   (`List.ofFn._rarg, [`OperationalAssignmentTable.step._closed_2]),
   (`Fin.foldr.loop._rarg, [`List.ofFn._rarg, `Fin.foldr.loop._rarg]),
   (`CappedShortLayers.join, [`OperationalTravelResidual.step]),
   (`List.appendTR._rarg, [`CappedShortLayers.join]),
   (`List.reverse._rarg, [`List.appendTR._rarg]),
   (`List.reverseAux._rarg, [`List.appendTR._rarg, `List.reverse._rarg, `List.reverseAux._rarg]),
   (`Nat.decLe, [`OperationalTravelRow.step])]

example (es : List OrdinaryColors.Edge) (a : Nat) (p : OperationalTravelResidual.P)
    (fs : OrdinaryColors.Forest) (k : List OperationalTravelResidual.Frame) :
    OperationalTravelResidual.step es (.flag false, .edge a p fs :: k) =
      (.parts (match p with | .single b => .chain a [] b | .chain b bs c => .chain a (b::bs) c) fs, k) := by
  cases p <;> rfl

example (m : OrdinaryTourBitWork.Matrix) (rs : OperationalAssignmentMultiplier.Rows)
    (es : OperationalAssignmentScore.Edges) (xs : OperationalAssignmentMultiplier.Choices) (j : Nat) (saved : List Nat) :
    OperationalAssignmentTable.step (m:=m) (rs:=rs) (es:=es) (.choices xs (j::saved)) =
      .winner xs j saved (.descend 0 [0,1,2,3,4] []) := by rfl

private partial def localLoop (active : List Nat) (b : IR.FnBody) : Bool :=
  match b with
  | .jdecl j _ body rest => localLoop (j.idx::active) body || localLoop active rest
  | .case _ _ _ alts => alts.any fun a => localLoop active a.body
  | .jmp j _ => active.contains j.idx
  | other => if other.isTerminal then false else localLoop active other.body

private structure Report where
  visited : NameSet := {}
  recursive : NameSet := {}
  edges : Nat := 0

private partial def visit (env : Environment) (outsideRun : Bool) (path : List Name) (name : Name) (r : Report) : IO Report := do
  let trail := fun _ : Unit => String.intercalate " → " (((name::path).reverse).map Name.toString)
  if outsideRun && (`OperationalClock.execute).isPrefixOf name then
    throw <| IO.userError s!"Initialization or transition enters the interpreter: {trail ()}"
  if path.contains name then
    unless path.head? == some name && loops.contains name do
      throw <| IO.userError s!"Unreviewed recursion in {trail ()}"
    return {r with recursive := r.recursive.insert name}
  if r.visited.contains name then return r
  if forbidden.any (·.isPrefixOf name) then
    throw <| IO.userError s!"Runtime reaches a specification or proof operation in {trail ()}"
  let some decl := IR.findEnvDecl env name | throw <| IO.userError s!"No compiled body for {trail ()}"
  match decl with
  | .extern .. =>
    unless externals.contains name do throw <| IO.userError s!"Unreviewed external primitive in {trail ()}"
  | .fdecl (body := b) .. =>
    if localLoop [] b then throw <| IO.userError s!"Local backward jump in {trail ()}"
  let callees := (IR.collectUsedDecls env decl).toList
  let mut result := {r with edges := r.edges + callees.length}
  for callee in callees do
    if let some callers := reviewedCallers.lookup callee then
      unless callers.contains name do throw <| IO.userError s!"Unreviewed call {trail ()} → {callee}"
    result ← visit env outsideRun (name::path) callee result
  return {result with visited := result.visited.insert name}

/-- The transition roots are checked before the entry point, with their own
interpreter-free traversal. Even a permitted outer call site is forbidden
when reached from the implementation of a single transition. -/
private def audit (env : Environment) (start step run : Name) : IO Report := do
  let r ← visit env true [] start {}
  let r ← visit env true [] step r
  let result ← visit env false [] run r
  for stage in required do
    unless result.visited.contains stage do
      throw <| IO.userError s!"Runtime graph no longer reaches {stage}"
  return result

/-- This counterexample hides the entire real interpreter in one outer tick. -/
def nestedStep {n : Nat} (data : OrdinaryRationalExactWork.Input n) (w : RationalInput.Instance n)
    (valid : OrdinaryRationalExactWork.Represents data w) (sym : ∀ i j, w i j = w j i) :
    OperationalClock.State Unit (List Nat) → OperationalClock.State Unit (List Nat) :=
  OperationalClock.tick id (fun _ => some (Operational751Verified.run data w valid sym).1)

def nestedStart : OperationalClock.State Unit (List Nat) := .running () 0

def nestedRun {n : Nat} (data : OrdinaryRationalExactWork.Input n) (w : RationalInput.Instance n)
    (valid : OrdinaryRationalExactWork.Represents data w) (sym : ∀ i j, w i j = w j i) :
    List Nat × Nat :=
  match nestedStep data w valid sym nestedStart with
  | .halted out count => (out, count)
  | .running _ count => ([], count)

example {n : Nat} (data : OrdinaryRationalExactWork.Input n) (w : RationalInput.Instance n)
    (valid : OrdinaryRationalExactWork.Represents data w) (sym : ∀ i j, w i j = w j i) :
    nestedStep data w valid sym nestedStart = .halted (Operational751Verified.run data w valid sym).1 1 :=
  rfl

run_cmd do
  let env ← getEnv
  let result ← audit env `Operational751Verified.start `Operational751Verified.step `Operational751Verified.run
  logInfo m!"Runtime IR audit passed for start, step and run. Inspected {result.visited.toList.length} declarations and {result.edges} call edges. Reviewed recursive functions: {result.recursive.toList}."
  let negative ← (audit env `OperationalRuntimeIR.nestedStart `OperationalRuntimeIR.nestedStep
    `OperationalRuntimeIR.nestedRun).toBaseIO
  match negative with
  | .error (.userError message) =>
    unless message.startsWith "Initialization or transition enters the interpreter:" do
      throwError "Unexpected failure in the nested-interpreter test: {message}"
    logInfo "Rejected the one-tick interpreter wrapper."
  | .error other => throwError "Nested-interpreter test failed unexpectedly: {other}"
  | .ok _ => throwError "The IR audit accepted the one-tick interpreter wrapper."
end OperationalRuntimeIR

def main : IO Unit := pure ()
