import OperationalMatrixReads
import OperationalPathData
import OrdinaryAbsorbBitWork

/-! Project proposed links to path owners and split them into exactly the
two source lists, examining each occupied endpoint by a unary scan. -/
namespace OperationalAbsorbSplit
open OperationalTrace (Within)
open OrdinaryColors (Edge Forest)
open private Split Split.mk Split.sides Split.occupied divide owner from OrdinaryAbsorbBitWork
open private path from OrdinaryForestFinishWork
open private contains from OrdinaryMaskBitWork
open private mem from OperationalMatrixReads

abbrev Edges := List Edge
abbrev P := PathSplice.Path Nat
inductive Frame where
  | ownerCity (v : Nat) (p : P) (fs : Forest)
  | found (v : Nat) (p : P) (fs : Forest)
  | scan (e : Edge) (f : Forest)
  | other (e : Edge) (f : Forest) (old : Split)
  | occupied (e : Edge) (a : Nat) (old : Split)
  | right (e : Edge) (a b : Nat) (old : Split)
  | decide (e : Edge) (a b : Nat) (x : Bool) (old : Split)
inductive Control where
  | divide (f : Forest) (es : Edges)
  | owner (v : Nat) (fs : Forest)
  | path (s : OperationalPathData.State)
  | member (s : OperationalMatrixReads.State)
  | id (n : Nat)
  | bit (b : Bool)
  | split (s : Split)
  | invalid
abbrev State := Control × List Frame

def step : State → State
  | (.divide _ [],k) => (.split (Split.mk ⟨[],[]⟩ []),k)
  | (.divide f (e::es),k) => (.divide f es,.scan e f :: k)
  | (.split s,.scan e f :: k) => (.owner e.1 f,.other e f s :: k)
  | (.owner v [],k) => (.id v,k)
  | (.owner v (p::ps),k) => (.path (.path p,[]),.ownerCity v p ps :: k)
  | (.path (.cities xs,[]),.ownerCity v p ps :: k) => (.member (.mem v xs,[]),.found v p ps :: k)
  | (.path s,k) => (.path (OperationalPathData.step s),k)
  | (.member (.bit hit,[]),k) => (.bit hit,k)
  | (.member s,k) => (.member (OperationalMatrixReads.step s),k)
  | (.bit hit,.found v p ps :: k) => if hit then (.id p.first,k) else (.owner v ps,k)
  | (.id a,.other e f s :: k) => (.owner e.2 f,.occupied e a s :: k)
  | (.id b,.occupied e a s :: k) => (.member (.mem a (Split.occupied s),[]),.right e a b s :: k)
  | (.bit x,.right e a b s :: k) => (.member (.mem b (Split.occupied s),[]),.decide e a b x s :: k)
  | (.bit y,.decide e a b x s :: k) => if !x || !y then
      (.split (Split.mk ⟨e::(Split.sides s).left,(Split.sides s).right⟩ (a::b::Split.occupied s)),k)
    else (.split (Split.mk ⟨(Split.sides s).left,e::(Split.sides s).right⟩ (Split.occupied s)),k)
  | (.split s,[]) => (.split s,[])
  | _ => (.invalid,[])

private abbrev Run (a b : Control) (k : List Frame) (u : Nat) := Within step (a,k) (b,k) u
private abbrev one (s : State) := Within.single (step:=step) s
private theorem test (v : Nat) (xs : List Nat) (k : List Frame) :
    Run (.member (.mem v xs,[])) (.bit (contains v xs).1) k ((contains v xs).2+1) := by
  have t := Within.lift (outer:=step) (fun s => (Control.member s,k)) (fun ⟨s,l⟩ => by
    cases s <;> try exact Or.inl rfl
    cases l <;> first | exact Or.inr rfl | exact Or.inl rfl) (mem v xs [])
  exact t.seq (one _)

private theorem projected (v : Nat) (f : Forest) (k : List Frame) :
    Run (.owner v f) (.id (owner v f).1) k (2*(owner v f).2) := by
  induction f generalizing k with
  | nil => exact (one _).mono (by change 1≤2; decide)
  | cons p ps ih =>
    let vs := path p
    have read := Within.lift (outer:=step) (fun s => (Control.path s,.ownerCity v p ps :: k)) (fun ⟨s,l⟩ => by
      cases s <;> try exact Or.inl rfl
      cases l <;> first | exact Or.inr rfl | exact Or.inl rfl) (OperationalPathData.path_steps p [])
    have x := ((one (.owner v (p::ps),k)).seq read).seq (one (.path (.cities vs.1,[]),.ownerCity v p ps :: k))
    have y := x.seq (test v vs.1 (.found v p ps :: k))
    cases h : (contains v vs.1).1 with
    | true =>
      rw [h] at y
      change (contains v (path p).1).1=true at h
      simp only [owner,h,if_true]
      exact (y.seq (one _)).mono (by dsimp only [vs]; omega)
    | false =>
      rw [h] at y
      change (contains v (path p).1).1=false at h
      simp only [owner,h,Bool.false_eq_true,if_false]
      exact ((y.seq (one _)).seq (ih k)).mono (by dsimp only [vs]; omega)

theorem divide_steps (f : Forest) (es : Edges) (k : List Frame) :
    Run (.divide f es) (.split (divide f es).1) k (2*(divide f es).2) := by
  induction es generalizing k with
  | nil => exact (one _).mono (by change 1≤2; decide)
  | cons e es ih =>
    let s := (divide f es).1
    let a := (owner e.1 f).1
    let b := (owner e.2 f).1
    let x := (contains a (Split.occupied s)).1
    let y := (contains b (Split.occupied s)).1
    have g := ((one (.divide f (e::es),k)).seq (ih (.scan e f :: k))).seq (one (.split s,.scan e f :: k))
    have left := (g.seq (projected e.1 f (.other e f s :: k))).seq (one (.id a,.other e f s :: k))
    have right := (left.seq (projected e.2 f (.occupied e a s :: k))).seq (one (.id b,.occupied e a s :: k))
    have check := (right.seq (test a (Split.occupied s) (.right e a b s :: k))).seq (one (.bit x,.right e a b s :: k))
    have fin := (check.seq (test b (Split.occupied s) (.decide e a b x s :: k))).seq (one (.bit y,.decide e a b x s :: k))
    cases hx : x <;> cases hy : y
    all_goals
      change (contains (owner e.1 f).1 (Split.occupied (divide f es).1)).1=_ at hx
      change (contains (owner e.2 f).1 (Split.occupied (divide f es).1)).1=_ at hy
      simp only [step,x,y,a,b,s,hx,hy,Bool.not_true,Bool.not_false,Bool.true_or,Bool.or_true,Bool.or_false,if_true,if_false,Bool.false_eq_true] at fin
      simp only [divide,hx,hy,Bool.not_true,Bool.not_false,Bool.true_or,Bool.or_true,Bool.or_false,if_true,if_false,Bool.false_eq_true]
      apply fin.mono
      omega

end OperationalAbsorbSplit
#print axioms OperationalAbsorbSplit.divide_steps
