import OperationalMatchingPredicates
import OrdinaryFactorDecodeBits

/-! Concrete operations for the path forest in the two-factor decoder.
A path stores both endpoints. Only its interior list is reversed or copied
when orientations change. Taking a component traverses the forest and
rebuilds the rejected prefix one path at a time. -/
namespace OperationalTwoPaths
open OperationalTrace (Within)
open PathSplice OrdinaryColors
open private appendCount from OrdinaryParityBitWork
open private reverseTo from OrdinaryRepairBitWork
open private cityEq from OrdinaryTourBitWork
open private path from OrdinaryForestFinishWork
open private takeBits flip turn joined spliceBits from OrdinaryTravelMoveBitWork
abbrev P := Path Nat
abbrev Taken := Option (P × Forest)
inductive Frame where
  | cons (a : Nat) | chain (a b : Nat) | front (a : Nat)
  | orient (p : P)
  | takeTest (v : Nat) (p : P) (ps : Forest) | putBack (p : P)
  | rightTurn (b : Nat) (q : P) (rest : Forest)
  | joinTurn (p : P) (rest : Forest) | finish (rest : Forest)
inductive Control where
  | compare (s : OperationalMatchingPredicates.State)
  | app (xs ys : List Nat) | rev (xs acc : List Nat)
  | vertices (p : P) | flip (p : P) | turn (v : Nat) (back : Bool) (p : P)
  | join (p q : P) | take (v : Nat) (ps : Forest)
  | splice (a b : Nat) (p q : P) (rest : Forest)
  | vals (xs : List Nat) | flag (b : Bool) | taken (o : Taken) | edgePath (p : P) | forest (f : Forest) | invalid
abbrev State := Control × List Frame
private def expr (p : OperationalMatchingPredicates.Expr) : Control := .compare (.expr p,[])
private def hit (v : Nat) (p : P) : OperationalMatchingPredicates.Expr :=
  .combine .either (.eq v p.first) (.eq v p.last)

def step : State → State
  | (.compare (.flag b,[]),k) => (.flag b,k)
  | (.compare s,k) => (.compare (OperationalMatchingPredicates.step s),k)
  | (.app [] ys,k) => (.vals ys,k)
  | (.app (a::xs) ys,k) => (.app xs ys,.cons a::k)
  | (.vals xs,.cons a::k) | (.vals xs,.front a::k) => (.vals (a::xs),k)
  | (.vals xs,.chain a b::k) => (.edgePath (.chain a xs b),k)
  | (.rev [] acc,k) => (.vals acc,k)
  | (.rev (a::xs) acc,k) => (.rev xs (a::acc),k)
  | (.vertices (.single a),k) => (.vals [a],k)
  | (.vertices (.chain a xs b),k) => (.app xs [b],.front a::k)
  | (.flip (.single a),k) => (.edgePath (.single a),k)
  | (.flip (.chain a xs b),k) => (.rev xs [],.chain b a::k)
  | (.turn v back p,k) => (expr (.eq v (if back then p.last else p.first)),.orient p::k)
  | (.flag b,.orient p::k) => if b then (.edgePath p,k) else (.flip p,k)
  | (.join (.single a) (.single b),k) => (.edgePath (.chain a [] b),k)
  | (.join (.single a) (.chain b bs c),k) => (.edgePath (.chain a (b::bs) c),k)
  | (.join (.chain a xs b) (.single c),k) => (.app xs [b],.chain a c::k)
  | (.join (.chain a xs b) (.chain c cs d),k) => (.app xs (b::c::cs),.chain a d::k)
  | (.take _ [],k) => (.taken none,k)
  | (.take v (p::ps),k) => (expr (hit v p),.takeTest v p ps::k)
  | (.flag b,.takeTest v p ps::k) => if b then (.taken (some (p,ps)),k) else (.take v ps,.putBack p::k)
  | (.taken o,.putBack p::k) => (.taken (o.map (fun (q,ps) => (q,p::ps))),k)
  | (.splice a b p q rest,k) => (.turn a true p,.rightTurn b q rest::k)
  | (.edgePath p,.rightTurn b q rest::k) => (.turn b false q,.joinTurn p rest::k)
  | (.edgePath q,.joinTurn p rest::k) => (.join p q,.finish rest::k)
  | (.edgePath p,.finish rest::k) => (.forest (p::rest),k)
  | (.vals xs,[]) => (.vals xs,[])
  | (.taken o,[]) => (.taken o,[])
  | (.forest f,[]) => (.forest f,[])
  | _ => (.invalid,[])
private abbrev Run (a b : Control) (k : List Frame) (u : Nat) := Within step (a,k) (b,k) u
private abbrev one (s : State) := Within.single (step:=step) s

theorem predicate (e : OperationalMatchingPredicates.Expr) (k : List Frame) :
    Run (expr e) (.flag (OperationalMatchingPredicates.eval e).1) k ((OperationalMatchingPredicates.eval e).2+1) := by
  have t := Within.lift (outer:=step) (fun s => (Control.compare s,k)) (by
    rintro ⟨c,l⟩; cases c <;> cases l <;> first | exact Or.inl rfl | exact Or.inr rfl)
    (OperationalMatchingPredicates.run e [])
  exact t.seq (one _)

private theorem append_steps (xs ys : List Nat) (k : List Frame) : Run (.app xs ys) (.vals (appendCount xs ys).1) k (appendCount xs ys).2 := by
  induction xs generalizing k with
  | nil => exact one _
  | cons a xs ih =>
    apply (((one (.app (a::xs) ys,k)).seq (ih (.cons a::k))).seq (one _)).mono
    simp only [appendCount]; omega

private theorem reverse_steps (xs acc : List Nat) (k : List Frame) : Run (.rev xs acc) (.vals (reverseTo xs acc).1) k (reverseTo xs acc).2 := by
  induction xs generalizing acc with
  | nil => exact one _
  | cons a xs ih =>
    apply ((one (.rev (a::xs) acc,k)).seq (ih (a::acc))).mono
    simp only [reverseTo]; omega

theorem vertices_steps (p : P) (k : List Frame) : Run (.vertices p) (.vals (path p).1) k (path p).2 := by
  cases p with
  | single a => exact (one _).mono (by decide : 1≤2)
  | chain a xs b =>
    apply (((one (.vertices (.chain a xs b),k)).seq (append_steps xs [b] (.front a::k))).seq (one _)).mono
    simp only [path]; omega

private theorem flip_steps (p : P) (k : List Frame) : Run (.flip p) (.edgePath (flip p).1) k (flip p).2 := by
  cases p with
  | single a => exact (one _).mono (by decide : 1≤2)
  | chain a xs b =>
    apply (((one (.flip (.chain a xs b),k)).seq (reverse_steps xs [] (.chain b a::k))).seq (one _)).mono
    change 1 + (reverseTo xs []).2 + 1 ≤ (reverseTo xs []).2+3
    omega

private theorem turn_steps (v : Nat) (back : Bool) (p : P) (k : List Frame) :
    Run (.turn v back p) (.edgePath (turn v back p).1) k (turn v back p).2 := by
  let x := if back then p.last else p.first
  have t := (one (.turn v back p,k)).seq (predicate (.eq v x) (.orient p::k))
  change Within step (.turn v back p,k) (.flag (cityEq v x).1,.orient p::k) (1+((cityEq v x).2+1)) at t
  let out := if (cityEq v x).1 then (p,(cityEq v x).2+3) else ((flip p).1,(cityEq v x).2+(flip p).2+3)
  change Run _ (.edgePath out.1) k out.2
  dsimp only [out]
  cases h : (cityEq v x).1 <;> rw [h] at t
  · apply ((t.seq (one _)).seq (flip_steps p k)).mono; dsimp; omega
  · exact (t.seq (one _)).mono (by dsimp; omega)

private theorem join_steps (p q : P) (k : List Frame) : Run (.join p q) (.edgePath (joined p q).1) k (joined p q).2 := by
  cases p with
  | single a => cases q <;> exact (one _).mono (by simp [joined])
  | chain a xs b => cases q with
    | single c =>
      apply (((one (.join (.chain a xs b) (.single c),k)).seq (append_steps xs [b] (.chain a c::k))).seq (one _)).mono
      simp only [joined]; omega
    | chain c cs d =>
      apply (((one (.join (.chain a xs b) (.chain c cs d),k)).seq (append_steps xs (b::c::cs) (.chain a d::k))).seq (one _)).mono
      simp only [joined]; omega

theorem splice_steps (a b : Nat) (p q : P) (rest : Forest) (k : List Frame) :
    Run (.splice a b p q rest) (.forest (spliceBits a b p q rest).1) k (spliceBits a b p q rest).2 := by
  let l := turn a true p
  let r := turn b false q
  have t := (one (.splice a b p q rest,k)).seq (turn_steps a true p (.rightTurn b q rest::k))
  have u := (t.seq (one _)).seq (turn_steps b false q (.joinTurn l.1 rest::k))
  have s := (u.seq (one _)).seq (join_steps l.1 r.1 (.finish rest::k))
  apply (s.seq (one _)).mono
  dsimp only [spliceBits,l,r]; omega

theorem take_steps (v : Nat) (ps : Forest) (k : List Frame) :
    Run (.take v ps) (.taken (takeBits v ps).1) k (2*(takeBits v ps).2) := by
  induction ps generalizing k with
  | nil => exact (one _).mono (by decide : 1≤2)
  | cons p ps ih =>
    let b := (cityEq v p.first).1 || (cityEq v p.last).1
    let c := (cityEq v p.first).2 + (cityEq v p.last).2
    have t := (one (.take v (p::ps),k)).seq (predicate (hit v p) (.takeTest v p ps::k))
    change Within step (.take v (p::ps),k) (.flag b,.takeTest v p ps::k) (1+(c+3+1)) at t
    let out := if b then (some (p,ps),c+5) else
      ((takeBits v ps).1.map (fun (q,rest) => (q,p::rest)),c+(takeBits v ps).2+7)
    change Run _ (.taken out.1) k (2*out.2)
    dsimp only [out]
    cases h : b <;> rw [h] at t
    · apply (((t.seq (one _)).seq (ih (.putBack p::k))).seq (one _)).mono
      dsimp; omega
    · exact (t.seq (one _)).mono (by dsimp; omega)
end OperationalTwoPaths
#print axioms OperationalTwoPaths.splice_steps
#print axioms OperationalTwoPaths.take_steps
