import OrdinaryCircuitBitWork
import OperationalMatchingPredicates

/-! Primitive transitions for choosing and removing an edge during circuit
decoding. Both endpoint comparisons are evaluated as unary programs. -/
namespace OperationalCircuitEdges
open OperationalTrace (Within)
open OrdinaryColors (Edge)
open private cityEq from OrdinaryTourBitWork
open private pick remove from OrdinaryCircuitBitWork

private def hit (a : Nat) (e : Edge) : OperationalMatchingPredicates.Expr :=
  .combine .either (.eq a e.1) (.eq a e.2)
private def same (e g : Edge) : OperationalMatchingPredicates.Expr :=
  .combine .both (.eq e.1 g.1) (.eq e.2 g.2)

inductive State where
  | pick (a : Nat) (es : List Edge)
  | testing (a : Nat) (e : Edge) (es : List Edge) (p : OperationalMatchingPredicates.State)
  | found (e : Option Edge)
  | remove (e : Edge) (es pre : List Edge)
  | checking (e g : Edge) (gs pre : List Edge) (p : OperationalMatchingPredicates.State)
  | restore (pre tail : List Edge)
  | removed (es : List Edge)

def step : State → State
  | .pick _ [] => .found none
  | .pick a (e::es) => .testing a e es (.expr (hit a e),[])
  | .testing a e es (.flag b,[]) => if b then .found (some e) else .pick a es
  | .testing a e es p => .testing a e es (OperationalMatchingPredicates.step p)
  | .remove _ [] pre => .restore pre []
  | .remove e (g::gs) pre => .checking e g gs pre (.expr (same e g),[])
  | .checking e g gs pre (.flag b,[]) =>
    if b then .restore pre gs else .remove e gs (g::pre)
  | .checking e g gs pre p => .checking e g gs pre (OperationalMatchingPredicates.step p)
  | .restore [] tail => .removed tail
  | .restore (g::pre) tail => .restore pre (g::tail)
  | .found v => .found v
  | .removed es => .removed es

private abbrev one (s : State) := Within.single (step:=step) s

private theorem cmp (w : OperationalMatchingPredicates.State → State) (p : OperationalMatchingPredicates.Expr)
    (h : ∀ s, step (w s)=w (OperationalMatchingPredicates.step s) ∨ OperationalMatchingPredicates.step s = s) :
    Within step (w (.expr p,[])) (w (.flag (OperationalMatchingPredicates.eval p).1,[])) (OperationalMatchingPredicates.eval p).2 :=
  Within.lift w h (OperationalMatchingPredicates.run p [])

theorem pick_steps (a : Nat) (es : List Edge) :
    Within step (.pick a es) (.found (pick a es).1) (4*(pick a es).2) := by
  induction es with
  | nil => exact (one _).mono (by decide : 1 ≤ 4*1)
  | cons e es ih =>
    let p := hit a e
    have c := cmp (State.testing a e es) p (by
      intro ⟨x,k⟩; cases x <;> cases k <;> first | exact Or.inl rfl | exact Or.inr rfl)
    have pre := (one (.pick a (e::es))).seq c
    have branch := one (.testing a e es (.flag (OperationalMatchingPredicates.eval p).1,[]))
    let b := (cityEq a e.1).1 || (cityEq a e.2).1
    change Within step (.testing a e es (.flag (OperationalMatchingPredicates.eval p).1,[]))
      (if b then .found (some e) else .pick a es) 1 at branch
    have pc : (OperationalMatchingPredicates.eval p).2 = (cityEq a e.1).2+(cityEq a e.2).2+3 := rfl
    cases z : b with
    | false =>
      rw [z] at branch
      have t := ((pre.seq branch).seq ih)
      simp only [pick,show ((cityEq a e.1).1 || (cityEq a e.2).1)=false from z,
        Bool.false_eq_true,if_false]
      exact t.mono (by rw [pc]; omega)
    | true =>
      rw [z] at branch
      simp only [pick,show ((cityEq a e.1).1 || (cityEq a e.2).1)=true from z,if_true]
      exact (pre.seq branch).mono (by rw [pc]; omega)

private theorem restore_steps (pre tail : List Edge) :
    Within step (.restore pre tail) (.removed (pre.reverse++tail)) (pre.length+1) := by
  induction pre generalizing tail with
  | nil => exact one _
  | cons g pre ih =>
    simpa [List.reverse_cons,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using
      (one (.restore (g::pre) tail)).seq (ih (g::tail))

private theorem erase_steps (e : Edge) (es pre : List Edge) :
    Within step (.remove e es pre) (.removed (pre.reverse++(remove e es).1))
      (4*(remove e es).2+pre.length+1) := by
  induction es generalizing pre with
  | nil =>
    apply ((one (.remove e [] pre)).seq (restore_steps pre [])).mono
    change _ ≤ 4*1+pre.length+1
    omega
  | cons g gs ih =>
    let p := same e g
    have c := cmp (State.checking e g gs pre) p (by
      intro ⟨x,k⟩; cases x <;> cases k <;> first | exact Or.inl rfl | exact Or.inr rfl)
    have start := (one (.remove e (g::gs) pre)).seq c
    have branch := one (.checking e g gs pre (.flag (OperationalMatchingPredicates.eval p).1,[]))
    let b := (cityEq e.1 g.1).1 && (cityEq e.2 g.2).1
    change Within step _ (if b then .restore pre gs else .remove e gs (g::pre)) 1 at branch
    have pc : (OperationalMatchingPredicates.eval p).2 = (cityEq e.1 g.1).2+(cityEq e.2 g.2).2+3 := rfl
    cases z : b with
    | false =>
      rw [z] at branch
      have t := ((start.seq branch).seq (ih (g::pre)))
      simp only [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons] at t
      simp only [remove,show ((cityEq e.1 g.1).1 && (cityEq e.2 g.2).1)=false from z,
        Bool.false_eq_true,if_false]
      exact t.mono (by rw [pc]; omega)
    | true =>
      rw [z] at branch
      simp only [remove,show ((cityEq e.1 g.1).1 && (cityEq e.2 g.2).1)=true from z,if_true]
      exact (((start.seq branch).seq (restore_steps pre gs))).mono (by rw [pc]; omega)

theorem remove_steps (e : Edge) (es : List Edge) :
    Within step (.remove e es []) (.removed (remove e es).1) (4*(remove e es).2+1) :=
  erase_steps e es []

end OperationalCircuitEdges
#print axioms OperationalCircuitEdges.pick_steps
#print axioms OperationalCircuitEdges.remove_steps
