import PrimitiveOrdinaryAdapters

namespace PrimitiveOrdinary
open PrimitiveSource
open PrimitiveTree (Expr)
private def port (tag : Nat) (x : Expr) : Expr :=
  .pair (.literal (nat tag)) (.pair x .nil)
private def three (arg a b c : Expr) : Expr :=
  .ifNil (.left arg) a (.ifNil (.right (.left arg)) b c)
private def first (arg : Expr) : Expr := .left (.right arg)

private def checkProgram (ini next : Expr) : Expr :=
  let frame : Expr := .var 1
  let state := first frame
  let work := port 1 (next.substArgs [state])
  three frame (port 1 (ini.substArgs [.var 0,state]))
    (three state work work (port 2 (first state))) frame

private theorem portValue (t : Nat) (x : Expr) (env) :
    (port t x).eval env = node t [x.eval env] := by simp [port,Expr.eval,Expr.evalLiteral,node]

theorem checkedAdapter : ∃ p : Expr, ∀ (n : Nat) (s : (OperationalCheckedTour.leaf n).Frame),
      p.eval [encode n,encode s] = encode ((OperationalCheckedTour.leaf n).step s) := by
  obtain ⟨ini,iniV⟩ := checkedStart
  obtain ⟨next,nextV⟩ := checkedRaw
  refine ⟨checkProgram ini next,?_⟩
  intro n f
  cases f with
  | start xs =>
    let e := [encode n, encode (.start xs : (OperationalCheckedTour.leaf n).Frame)]
    change (port 1 _).eval e = node 1 [encode (OperationalCheckedTour.start n xs)]
    rw [portValue, Expr.evalSubst]
    exact congrArg (fun w => node 1 [w]) (iniV n xs)
  | returned xs => rfl
  | work v =>
    rcases v with ⟨state,h⟩
    cases state with
    | done xs => change (port 2 _).eval _ = _; rw [portValue]; rfl
    | range xs st =>
      change (port 1 _).eval _ = node 1 [encode (OperationalCheckedTour.step (.range xs st))]
      rw [portValue,Expr.evalSubst]
      exact congrArg (fun w => node 1 [w]) (nextV (.range xs st))
    | test st =>
      change (port 1 _).eval _ = node 1 [encode (OperationalCheckedTour.step (.test st))]
      rw [portValue,Expr.evalSubst]
      exact congrArg (fun w => node 1 [w]) (nextV (.test st))

end PrimitiveOrdinary
