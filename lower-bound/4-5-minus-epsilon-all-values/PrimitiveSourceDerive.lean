import PrimitiveSourceCodec
import Lean.Meta.Tactic.Cases

/-! Synthesis of finite tree programs from source equations. The tactic returns
an ordinary existential witness and its proof. Every generated branch must
reduce to reflexivity in the kernel. -/
namespace PrimitiveSource
open Lean Meta Elab Tactic
private abbrev P := PrimitiveTree.Expr
private abbrev Bindings := List (FVarId × P)

private partial def blocked (e : Lean.Expr) : MetaM (Option FVarId) := do
  if e.isFVar then return some e.fvarId!
  let w ← withTransparency .all <| whnf e
  if w.isFVar then return some w.fvarId!
  if let .proj _ _ obj := w then return ← blocked obj
  let (fn,as) := w.getAppFnArgs
  if [``Nat.beq, ``Nat.ble].contains fn then
    for a in as do
      if let some id ← blocked a then return some id
  if fn.isAnonymous && w.isApp then
    if let some id ← blocked w.getAppFn then return some id
  if let some info ← getMatcherInfo? fn then
    for i in info.getDiscrRange do
      if let some result ← blocked as[i]! then return some result
    if let some v ← delta? w then return ← blocked v
    return none
  if let some (.recInfo v) := (← getEnv).find? fn then
    if let some a := as[v.getMajorIdx]? then return ← blocked a
  if let some i := getMajorPos? (← getEnv) fn then
    if let some a := as[i]? then return ← blocked a
  if !fn.isAnonymous && !(← getEnv).isConstructor fn then
    if let some v ← delta? w then return ← blocked v
  return none

private inductive Parsed where | done (p : P) | split (id : FVarId)

private partial def parse (e : Lean.Expr) (binds : Bindings) : MetaM Parsed := do
  for (id,p) in binds do
    if e.containsFVar id then
      let a := mkFVar id
      if let some enc ← observing? (mkAppM ``Codec.encode #[a]) then
        if ← withTransparency .all (isDefEq e enc) then return .done p
  let w ← withTransparency .all <| whnf e
  let (fn,as) := w.getAppFnArgs
  if fn == ``PrimitiveTree.Tree.nil then return .done .nil
  if fn == ``PrimitiveTree.Tree.pair then
    match ← parse as[0]! binds with
    | .split id => return .split id
    | .done a => match ← parse as[1]! binds with
      | .split id => return .split id
      | .done b => return .done (.pair a b)
  if let some id ← blocked w then return .split id
  throwError "Cannot synthesize a finite constructor program for {w} (head {fn})"

private def paths (adt ctor : Name) (p : P) (arity : Nat) : List P :=
  if adt == ``Nat then if ctor == ``Nat.succ then [.right p] else []
  else if adt == ``Bool || adt == ``Unit then []
  else if adt == ``List then if ctor == ``List.cons then [.left p, .right p] else []
  else if adt == ``Prod then [.left p, .right p]
  else if adt == ``Fin || adt == ``Subtype then [p]
  else (List.range arity).map fun i => PrimitiveTree.Expr.left (Nat.iterate PrimitiveTree.Expr.right i (.right p))

private def branch (adt : Name) (p : P) (branches : List P) : P :=
  let rec choices (tag : P) : List P → P
    | [] => .nil | [a] => a | a::b::cs => .ifNil tag a (choices (.right tag) (b::cs))
  choices (if [``Nat,``Bool,``List].contains adt then p else .left p) branches

/-- A constructor split on the value of a small Fin leaves its bound as a
proof field. Discard infeasible branches only with an actual kernel proof. -/
def impossibleBound (g : MVarId) : MetaM Bool := g.withContext do
  for h in ← getLocalHyps do
    let t ← inferType h
    let (fn,as) := t.getAppFnArgs
    if (fn == ``LT.lt || fn == ``Nat.lt) && as.size ≥ 2 then
      let a := as[as.size-2]!
      let b := as[as.size-1]!
      if let some max := b.rawNatLit? <|> (if b.isAppOf ``OfNat.ofNat then b.getAppArgs[1]!.rawNatLit? else none) then
        let mut x := a
        let mut lower := 0
        for _ in [:max+1] do
          let w ← whnf x
          if let some c := w.rawNatLit? then lower := lower+c; break
          if !w.isAppOf ``Nat.succ then break
          x := w.appArg!; lower := lower+1
        if lower ≥ max then
          let gf ← g.exfalso
          Lean.Elab.Tactic.Omega.omega [h] gf
          return true
  return false

private partial def witness (g : MVarId) (bindings : Bindings) (depth : Nat) : MetaM (P × List MVarId) := g.withContext do
  if ← impossibleBound g then return (.nil,[])
  if depth > 80 then throwError "More than 80 nested cases: unbounded recursion or insufficient reduction"
  let some (_,_,rhs) := (← g.getType).eq? | throwError "Expected tree equality"
  match ← parse rhs bindings with
  | .done p => return (p,[g])
  | .split id =>
    let some (_,p) := bindings.find? (fun x => x.1 == id) | throwError "Discriminant is not an input field: {mkFVar id} in {rhs}"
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
        for (f,c) in fields.toList.zip (paths adt sub.ctorName p fields.size) do
          bs := (f.fvarId!,c)::bs
        witness sub.mvarId bs (depth+1)
      arms := arms.push q
      leaves := ls ++ leaves
    return (branch adt p arms.toList,leaves)

private partial def quoteP : P → Lean.Expr
  | .var n => mkApp (mkConst ``PrimitiveTree.Expr.var) (mkNatLit n)
  | .nil => mkConst ``PrimitiveTree.Expr.nil
  | .left x => mkApp (mkConst ``PrimitiveTree.Expr.left) (quoteP x)
  | .right x => mkApp (mkConst ``PrimitiveTree.Expr.right) (quoteP x)
  | .pair x y => mkApp2 (mkConst ``PrimitiveTree.Expr.pair) (quoteP x) (quoteP y)
  | .ifNil c x y => mkApp3 (mkConst ``PrimitiveTree.Expr.ifNil) (quoteP c) (quoteP x) (quoteP y)

elab "derive_primitive" : tactic => withMainContext do
  let g ← getMainGoal
  let type ← whnf (← g.getType)
  unless type.isAppOfArity ``Exists 2 do throwError "Expected ∃ program, ∀ inputs, program.eval … = encode …"
  let code ← mkFreshExprMVar (mkConst ``PrimitiveTree.Expr)
  let goal ← mkFreshExprSyntheticOpaqueMVar (type.appArg!.beta #[code])
  g.assign (mkApp4 (mkConst ``Exists.intro [.succ .zero]) (mkConst ``PrimitiveTree.Expr) type.appArg! code goal)
  let (ids,sub) ← goal.mvarId!.intros
  let inputs := ids.toList.enum.map fun (i,id) => (id,PrimitiveTree.Expr.var i)
  let (p,ls) ← witness sub inputs 0
  code.mvarId!.assign (quoteP p)
  for leaf in ls do withTransparency .all leaf.refl
  replaceMainGoal []

/-- Derive the canonical tag-and-fields encoding of a nonrecursive inductive.
Proof fields have no run-time representation. Each data field needs a codec. -/
elab "primitive_codec" : tactic => withMainContext do
  let [g] ← (← getMainGoal).constructor | throwError "Expected Codec"
  let (x,g) ← g.intro1
  let subs ← g.cases x
  for (sub,idx) in subs.toList.zip (List.range subs.size) do
    sub.mvarId.withContext do
      let mut fs := #[]
      for f in sub.fields do
        if !(← isProp (← inferType f)) then
          fs := fs.push (← mkAppM ``Codec.encode #[f])
      let vals ← mkListLit (mkConst ``PrimitiveTree.Tree) fs.toList
      sub.mvarId.assign (mkApp2 (mkConst ``node) (mkNatLit idx) vals)
  replaceMainGoal []

end PrimitiveSource
