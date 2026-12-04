import PrimitiveSourceCompose

namespace PrimitiveSource
open Lean Meta Elab Term

/-- Form the specification of a fixed constructor expression for a
concrete first-order Lean function, with its arguments in source order. -/
elab "tree_code_for " f:term:max : term => do
  let fn ← elabTerm f none
  let ty ← inferType fn
  withLocalDeclD `code (mkConst ``PrimitiveTree.Expr) fun code => do
    let body ← forallTelescopeReducing ty fun xs _ => do
      let encoded ← xs.mapM fun x => mkAppM ``Codec.encode #[x]
      let args ← mkListLit (mkConst ``PrimitiveTree.Tree) encoded.toList
      let out ← mkAppM ``Codec.encode #[mkAppN fn xs]
      let eq ← mkEq (mkApp2 (mkConst ``PrimitiveTree.Expr.eval) code args) out
      mkForallFVars xs eq
    mkAppM ``Exists #[← mkLambdaFVars #[code] body]
end PrimitiveSource
