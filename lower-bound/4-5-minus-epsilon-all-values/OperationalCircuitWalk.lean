import OperationalCircuitEdges

/-! Follow a circuit one edge at a time. The prefix of departures is stored
in reverse and is rebuilt by one cons per step when the walk ends. -/
namespace OperationalCircuitWalk
open OperationalTrace (Within)
open OrdinaryColors (Edge)
open private cityEq from OrdinaryTourBitWork
open private pick remove trail from OrdinaryCircuitBitWork

inductive State where
  | walk (fuel a : Nat) (es : List Edge) (pre : List Nat)
  | pick (fuel a : Nat) (es : List Edge) (pre : List Nat) (s : OperationalCircuitEdges.State)
  | direction (fuel a : Nat) (e : Edge) (es : List Edge) (pre : List Nat)
      (s : OperationalMatchingPredicates.State)
  | remove (fuel a next : Nat) (pre : List Nat) (s : OperationalCircuitEdges.State)
  | restore (pre tail : List Nat) (es : List Edge)
  | done (departures : List Nat) (es : List Edge)

def step : State → State
  | .walk 0 _ es pre => .restore pre [] es
  | .walk (k+1) a es pre => .pick k a es pre (.pick a es)
  | .pick _ _ es pre (.found none) => .restore pre [] es
  | .pick k a es pre (.found (some e)) =>
    .direction k a e es pre (.expr (.eq e.1 a),[])
  | .pick k a es pre s => .pick k a es pre (OperationalCircuitEdges.step s)
  | .direction k a e es pre (.flag b,[]) =>
    .remove k a (if b then e.2 else e.1) pre (.remove e es [])
  | .direction k a e es pre s => .direction k a e es pre (OperationalMatchingPredicates.step s)
  | .remove k a next pre (.removed es) => .walk k next es (a::pre)
  | .remove k a next pre s => .remove k a next pre (OperationalCircuitEdges.step s)
  | .restore [] tail es => .done tail es
  | .restore (a::pre) tail es => .restore pre (a::tail) es
  | .done ds es => .done ds es

private abbrev one (s : State) := Within.single (step:=step) s

private theorem restore_steps (pre tail : List Nat) (es : List Edge) :
    Within step (.restore pre tail es) (.done (pre.reverse++tail) es) (pre.length+1) := by
  induction pre generalizing tail with
  | nil => exact one _
  | cons a pre ih =>
    simpa [List.reverse_cons,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using
      (one (.restore (a::pre) tail es)).seq (ih (a::tail))

private theorem walking (k a : Nat) (es : List Edge) (pre : List Nat) :
    Within step (.walk k a es pre)
      (.done (pre.reverse++(trail k a es).1.1) (trail k a es).1.2)
      (8*(trail k a es).2+pre.length+1) := by
  induction k generalizing es a pre with
  | zero =>
    exact ((one (.walk 0 a es pre)).seq (restore_steps pre [] es)).mono (by
      change _ ≤ 8*2+pre.length+1; omega)
  | succ k ih =>
    have p := Within.lift (outer:=step) (State.pick k a es pre)
      (by intro s; cases s <;> first | exact Or.inl rfl | exact Or.inr rfl)
      (OperationalCircuitEdges.pick_steps a es)
    have start := (one (.walk (k+1) a es pre)).seq p
    cases z : (pick a es).1 with
    | none =>
      rw [z] at start
      simp only [trail,z]
      exact (((start.seq (one (.pick k a es pre (.found none)))).seq
        (restore_steps pre [] es))).mono (by omega)
    | some e =>
      rw [z] at start
      have d := Within.lift (outer:=step) (State.direction k a e es pre)
        (by intro ⟨x,fs⟩; cases x <;> cases fs <;> first | exact Or.inl rfl | exact Or.inr rfl)
        (OperationalMatchingPredicates.run (.eq e.1 a) [])
      let next := if (cityEq e.1 a).1 then e.2 else e.1
      have r := Within.lift (outer:=step) (State.remove k a next pre)
        (by intro s; cases s <;> first | exact Or.inl rfl | exact Or.inr rfl)
        (OperationalCircuitEdges.remove_steps e es)
      have found := one (.pick k a es pre (.found (some e)))
      have dir := one (.direction k a e es pre (.flag (cityEq e.1 a).1,[]))
      have erased := one (.remove k a next pre (.removed (remove e es).1))
      have thenWalk := ih next (remove e es).1 (a::pre)
      simp only [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons] at thenWalk
      have t := ((((((start.seq found).seq d).seq dir).seq r).seq erased).seq thenWalk)
      simp only [trail,z]
      apply t.mono
      change _ + (cityEq e.1 a).2 + _ + _ + _ + _ ≤ _
      dsimp only [next] at *
      omega

theorem walk_steps (k a : Nat) (es : List Edge) :
    Within step (.walk k a es []) (.done (trail k a es).1.1 (trail k a es).1.2)
      (8*(trail k a es).2+1) :=
  walking k a es []

end OperationalCircuitWalk
#print axioms OperationalCircuitWalk.walk_steps
