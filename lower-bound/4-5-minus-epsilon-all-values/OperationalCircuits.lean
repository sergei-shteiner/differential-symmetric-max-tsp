import OperationalCircuitWalk

/-! Decode a sorted factor edge list into the ordered circuits used by the
tour constructor. The two length queries scan the lists, including when
the input has no graph structure. -/
namespace OperationalCircuits
open OperationalTrace (Within)
open OrdinaryColors (Edge)
open private loops trail from OrdinaryCircuitBitWork

inductive AfterCount where
  | outer (es : List Edge)
  | inner (k : Nat) (e : Edge) (es : List Edge) (pre : List (List Nat))

inductive State where
  | count (p : AfterCount) (es : List Edge) (soFar : Nat)
  | counted (p : AfterCount) (len : Nat)
  | loops (k : Nat) (es : List Edge) (pre : List (List Nat))
  | walk (k first : Nat) (pre : List (List Nat)) (s : OperationalCircuitWalk.State)
  | restore (pre tail : List (List Nat))
  | done (rs : List (List Nat))

def initial (es : List Edge) : State := .count (.outer es) es 0

def step : State → State
  | .count p [] acc => .counted p acc
  | .count p (_::es) acc => .count p es (acc+1)
  | .counted (.outer es) len => .loops len es []
  | .counted (.inner k e es pre) len => .walk k e.1 pre (.walk len e.2 es [])
  | .loops 0 _ pre => .restore pre []
  | .loops (_+1) [] pre => .restore pre []
  | .loops (k+1) (e::es) pre => .count (.inner k e es pre) es 0
  | .walk k first pre (.done ds es) => .loops k es ((first::ds)::pre)
  | .walk k first pre s => .walk k first pre (OperationalCircuitWalk.step s)
  | .restore [] tail => .done tail
  | .restore (c::pre) tail => .restore pre (c::tail)
  | .done rs => .done rs

private abbrev one (s : State) := Within.single (step:=step) s

private theorem counting (p : AfterCount) (es : List Edge) (acc : Nat) :
    Within step (.count p es acc) (.counted p (acc+es.length)) (es.length+1) := by
  induction es generalizing acc with
  | nil => exact one _
  | cons g es ih =>
    simpa [Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using
      (one (.count p (g::es) acc)).seq (ih (acc+1))

private theorem counted (p : AfterCount) (es : List Edge) :
    Within step (.count p es 0) (.counted p es.length) (es.length+1) := by
  simpa only [Nat.zero_add] using counting p es 0

private theorem restore_steps (pre tail : List (List Nat)) :
    Within step (.restore pre tail) (.done (pre.reverse++tail)) (pre.length+1) := by
  induction pre generalizing tail with
  | nil => exact one _
  | cons c pre ih =>
    simpa [List.reverse_cons,Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using
      (one (.restore (c::pre) tail)).seq (ih (c::tail))

private theorem loop_steps (k : Nat) (es : List Edge) (pre : List (List Nat)) :
    Within step (.loops k es pre) (.done (pre.reverse++(loops k es).1))
      (8*(loops k es).2+pre.length+1) := by
  induction k generalizing es pre with
  | zero =>
    exact ((one (.loops 0 es pre)).seq (restore_steps pre [])).mono (by
      change _ ≤ 8*1+pre.length+1; omega)
  | succ k ih =>
    cases es with
    | nil =>
      exact ((one (.loops (k+1) [] pre)).seq (restore_steps pre [])).mono (by
        change _ ≤ 8*2+pre.length+1; omega)
    | cons e es =>
      let p := AfterCount.inner k e es pre
      let t := trail es.length e.2 es
      have c := counted p es
      have w := Within.lift (outer:=step) (State.walk k e.1 pre)
        (by intro s; cases s <;> first | exact Or.inl rfl | exact Or.inr rfl)
        (OperationalCircuitWalk.walk_steps es.length e.2 es)
      have ret := one (.walk k e.1 pre (.done t.1.1 t.1.2))
      have later := ih t.1.2 ((e.1::t.1.1)::pre)
      simp only [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons] at later
      have r := (((((one (.loops (k+1) (e::es) pre)).seq c).seq
          (one (.counted p es.length))).seq w).seq ret).seq later
      apply r.mono
      change _ ≤ 8*(t.2+(loops k t.1.2).2+2*es.length+5)+pre.length+1
      dsimp only [t] at *
      omega

theorem run (es : List Edge) :
    Within step (initial es) (.done (OrdinaryCircuitBitWork.circuitsBits es).1)
      (8*(OrdinaryCircuitBitWork.circuitsBits es).2) := by
  have r := ((counted (.outer es) es).seq (one (.counted (.outer es) es.length))).seq
    (loop_steps es.length es [])
  apply r.mono
  change _ ≤ 8*((loops es.length es).2+2*es.length+1)
  simp only [List.length_nil] at *
  omega

theorem bounded (es : List Edge) (n M : Nat) (room : OrdinaryCircuitBitWork.Bounded n es)
    (cap : es.length ≤ M) :
    Within step (initial es) (.done (OrdinaryCircuitBitWork.circuitsBits es).1)
      (8*OrdinaryCircuitBitWork.budget n M) :=
  (run es).mono (Nat.mul_le_mul_left 8 (OrdinaryCircuitBitWork.circuits_spec es n M room cap).2)

end OperationalCircuits
#print axioms OperationalCircuits.run
#print axioms OperationalCircuits.bounded
