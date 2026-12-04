import PrimitiveSourceDerive

/-! Compose finite constructor programs by substituting closed syntax for
register references. A fixed tree is a finite program even when constructing
its (input-independent) constant would be impractical. -/
namespace PrimitiveTree.Expr
open PrimitiveTree (Tree)

def substArgs (ps : List Expr) : Expr → Expr
  | .var n => ps.getD n .nil
  | .nil => .nil
  | .left x => .left (substArgs ps x)
  | .right x => .right (substArgs ps x)
  | .pair x y => .pair (substArgs ps x) (substArgs ps y)
  | .ifNil c x y => .ifNil (substArgs ps c) (substArgs ps x) (substArgs ps y)

private theorem getArg (ps : List Expr) (xs : List Tree) (i : Nat) :
    (ps.getD i .nil).eval xs = (ps.map (fun p => p.eval xs)).getD i .nil := by
  induction ps generalizing i with
  | nil => cases i <;> rfl
  | cons _ _ ih => cases i with | zero => rfl | succ i => exact ih i

theorem evalSubst (ps : List Expr) (q : Expr) (xs : List Tree) :
    (q.substArgs ps).eval xs = q.eval (ps.map (fun p => p.eval xs)) := by
  induction q <;> simp only [substArgs, eval, *, getArg]

def literal : Tree → Expr
  | .nil => .nil
  | .pair x y => .pair (literal x) (literal y)

theorem evalLiteral (v : Tree) (xs : List Tree) : (literal v).eval xs = v := by
  induction v <;> simp only [literal, eval, *]

theorem evalPair (x y : Expr) (xs : List Tree) {a b : Tree} (hx : x.eval xs=a) (hy : y.eval xs=b) :
    (.pair x y : Expr).eval xs = .pair a b := by rw [eval,hx,hy]
end PrimitiveTree.Expr

namespace PrimitiveSource
open Lean Meta Elab Tactic
open private blocked paths quoteP from PrimitiveSourceDerive
private abbrev Term := Lean.Expr
private abbrev Path := PrimitiveTree.Expr
private abbrev Vars := List (FVarId × Path)

private partial def listEntries (e : Term) : MetaM (List Term) := do
  let (f,as) := (← whnf e).getAppFnArgs
  if f == ``List.nil then return []
  if f == ``List.cons then return as[1]! :: (← listEntries as[2]!)
  throwError "Expected a finite register list, got {e}"

private structure Rule where
  program : Term
  spec : Term
  fn : Name

/-- Open each existential constructively before synthesizing the parent program. -/
private def rules (g : MVarId) (certs : List Term) : MetaM (MVarId × List Rule) := g.withContext do
  match certs with
  | [] => return (g,[])
  | h :: hs =>
    let (id, g) ← (← g.assert `componentCertificate (← inferType h) h).intro1
    let #[sub] ← g.cases id | throwError "Expected an existential program certificate"
    sub.mvarId.withContext do
      let #[p,spec] := sub.fields | throwError "Expected a program and its specification"
      let (_,_,t) ← forallMetaTelescope (← inferType spec)
      let some (_,_,rhs) := t.eq? | throwError "Unexpected certificate {t}"
      let (goal,rs) ← rules sub.mvarId hs
      return (goal,⟨p,spec,rhs.appArg!.getAppFn.constName!⟩ :: rs)

private inductive Emitted where
  | value (program proof : Term)
  | pending (var : FVarId)

private def applyRule? (r : Rule) (e : Term) : MetaM (Option (List Term × Term)) := do
  if (e.find? (fun x => x.isConstOf r.fn)).isNone then return none
  let (ms,_,t) ← forallMetaTelescope (← inferType r.spec)
  let some (_,lhs,rhs) := t.eq? | return none
  unless ← withTransparency .reducible (isDefEq rhs e) do return none
  let pf ← instantiateMVars (mkAppN r.spec ms)
  if pf.hasExprMVar then return none
  return some (← listEntries (← instantiateMVars lhs.appArg!),pf)

private partial def emit (e env : Term) (vs : Vars) (rs : List Rule) : MetaM Emitted := do
  for (id,p) in vs do
    if e.containsFVar id then
      if let some v ← observing? (mkAppM ``Codec.encode #[mkFVar id]) then
        if ← withTransparency .all (isDefEq e v) then return .value (quoteP p) (← mkEqRefl e)
  -- A closed literal contributes a fixed amount of code for every input.
  if !e.hasFVar then
    let p := mkApp (mkConst ``PrimitiveTree.Expr.literal) e
    return .value p (mkApp2 (mkConst ``PrimitiveTree.Expr.evalLiteral) e env)
  let exposed ← if !rs.isEmpty && e.isAppOfArity ``Codec.encode 3 then do
    let src ← withTransparency .all <| withReader (fun ctx : Meta.Context =>
      {ctx with canUnfold? := some (fun _ info => pure (!rs.any (·.fn == info.name)))}) <| whnf e.appArg!
    pure (mkApp e.appFn! src)
    else pure e
  for r in rs do
    if let some (args,pf) ← applyRule? r exposed then
      let mut ps := []
      let mut hlist ← mkEqRefl (← mkListLit (mkConst ``PrimitiveTree.Tree) [])
      for a in args.reverse do
        match ← emit a env vs rs with
        | .pending j => return .pending j
        | .value p h =>
          ps := p::ps
          hlist ← mkAppM ``congrArg₂ #[mkApp (mkConst ``List.cons [.zero]) (mkConst ``PrimitiveTree.Tree), h, hlist]
      let programs ← mkListLit (mkConst ``PrimitiveTree.Expr) ps
      let applied := mkApp2 (mkConst ``PrimitiveTree.Expr.substArgs) programs r.program
      let congr ← mkCongrArg (mkApp (mkConst ``PrimitiveTree.Expr.eval) r.program) hlist
      let sub := mkApp3 (mkConst ``PrimitiveTree.Expr.evalSubst) programs r.program env
      return .value applied (← mkEqTrans sub (← mkEqTrans congr pf))
  let w ← withTransparency .all <| whnf e
  let (fn,as) := w.getAppFnArgs
  if fn == ``PrimitiveTree.Tree.nil then return .value (mkConst ``PrimitiveTree.Expr.nil) (← mkEqRefl e)
  if fn == ``PrimitiveTree.Tree.pair then
    match ← emit as[0]! env vs rs with
    | .pending id => return .pending id
    | .value a ha => match ← emit as[1]! env vs rs with
      | .pending id => return .pending id
      | .value b hb =>
        let proof := mkAppN (mkConst ``PrimitiveTree.Expr.evalPair) #[a,b,env,as[0]!,as[1]!,ha,hb]
        return .value (mkApp2 (mkConst ``PrimitiveTree.Expr.pair) a b) proof
  if let some id ← blocked w then return .pending id
  throwError "No finite constructor implementation found for {w}"

private def select (adt : Name) (p : Path) (branches : List Term) : Term :=
  let rec choices (tag : Path) : List Term → Term
    | [] => mkConst ``PrimitiveTree.Expr.nil | [a] => a | a::b::cs =>
      mkApp3 (mkConst ``PrimitiveTree.Expr.ifNil) (quoteP tag) a (choices (.right tag) (b::cs))
  choices (if [``Nat,``Bool,``List].contains adt then p else .left p) branches

private partial def assemble (g : MVarId) (bindings : Vars) (rs : List Rule) (depth : Nat) : MetaM (Term × List (MVarId × Term)) := g.withContext do
  if ← impossibleBound g then return (mkConst ``PrimitiveTree.Expr.nil,[])
  if depth > 80 then throwError "Unbounded pattern reduction"
  let some (_,lhs,rhs) := (← g.getType).eq? | throwError "Expected tree equality"
  match ← emit rhs lhs.appArg! bindings rs with
  | .value p h => return (p,[(g,h)])
  | .pending id =>
    let some (_,p) := bindings.find? (fun x => x.1 == id) | throwError "Unrepresented discriminant {mkFVar id}"
    let adt := (← whnf (← inferType (mkFVar id))).getAppFn.constName!
    let subs ← g.cases id
    let mut arms := #[]
    let mut leaves := []
    for sub in subs do
      let (q,ls) ← sub.mvarId.withContext do
        let mut bs := bindings.filterMap fun (old,code) =>
          let x := sub.subst.apply (mkFVar old)
          if x.isFVar then some (x.fvarId!,code) else none
        let fields ← sub.fields.filterM fun x => return !(← isProp (← inferType x))
        for (f,c) in fields.toList.zip (paths adt sub.ctorName p fields.size) do bs := (f.fvarId!,c)::bs
        assemble sub.mvarId bs rs (depth+1)
      arms := arms.push q
      leaves := ls ++ leaves
    return (select adt p arms.toList,leaves)

elab "derive_primitive_with" "[" hs:term,* "]" : tactic => withMainContext do
  let certs ← hs.getElems.mapM fun h => elabTerm h none
  let (g,rs) ← rules (← getMainGoal) certs.toList
  g.withContext do
    let type ← whnf (← g.getType)
    unless type.isAppOfArity ``Exists 2 do throwError "Expected an existential program specification, got {type}"
    let code ← mkFreshExprMVar (mkConst ``PrimitiveTree.Expr)
    let goal ← mkFreshExprSyntheticOpaqueMVar (type.appArg!.beta #[code])
    g.assign (mkApp4 (mkConst ``Exists.intro [.succ .zero]) (mkConst ``PrimitiveTree.Expr) type.appArg! code goal)
    let (ids,sub) ← goal.mvarId!.intros
    let inputs := ids.toList.enum.map fun (i,id) => (id,PrimitiveTree.Expr.var i)
    let (p,ls) ← assemble sub inputs rs 0
    code.mvarId!.assign p
    for (leaf,h) in ls do leaf.withContext do
      unless ← withTransparency .all (isDefEq (← leaf.getType) (← inferType h)) do
        throwError "Emitted branch does not implement its specification: {← leaf.getType}\n{← inferType h}"
      leaf.assign h
    replaceMainGoal []
end PrimitiveSource
