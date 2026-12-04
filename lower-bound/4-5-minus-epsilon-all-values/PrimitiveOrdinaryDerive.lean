import PrimitiveSourceCompose

namespace PrimitiveOrdinary
open Lean Elab Command Meta
/-- Generate the signature from the concrete function. The result quantifies
one finite program before all argument values. A proof still has to build
that program and establish equality with the source in the kernel. -/
elab "ordinary_certificate " out:ident " for " f:term " using " "[" rules:term,* "]" : command => do
  let name := (← getCurrNamespace) ++ out.getId
  liftTermElabM do
    let fn ← Term.elabTerm f none
    let fn ← instantiateMVars fn
    let goal ← withLocalDeclD `p (mkConst ``PrimitiveTree.Expr) fun p => do
      let spec ← forallTelescopeReducing (← inferType fn) fun xs _ => do
        let args ← xs.mapM fun x => mkAppM ``PrimitiveSource.encode #[x]
        let pack ← mkListLit (mkConst ``PrimitiveTree.Tree) args.toList
        let lhs := mkApp2 (mkConst ``PrimitiveTree.Expr.eval) p pack
        let out ← mkAppM ``PrimitiveSource.encode #[(mkAppN fn xs).headBeta]
        mkForallFVars xs (← mkEq lhs out)
      mkAppM ``Exists #[← mkLambdaFVars #[p] spec]
    let tactic ← `(by derive_primitive_with [$rules,*])
    let proof ← Term.elabTermEnsuringType tactic goal
    Term.synthesizeSyntheticMVarsNoPostponing
    addDecl <| .thmDecl {name:=name, levelParams:=[], type:=← instantiateMVars goal, value:=← instantiateMVars proof}
end PrimitiveOrdinary
