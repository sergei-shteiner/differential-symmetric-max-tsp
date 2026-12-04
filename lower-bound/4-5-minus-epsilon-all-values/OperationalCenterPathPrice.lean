import OperationalCenterResidualArc
import OperationalTourWinner

/-! The physical path-price and path-comparison routines used while
searching for a negative residual cycle. Every edge is read from the
keyed residual table and every signed add/compare runs its bit machine.
Path costs are accumulated in production order to reproduce both words. -/
namespace OperationalCenterPathPrice
open OperationalTrace (Within)
open RationalBitPreparation (Word)
open CenterBitDistances (Number zero plus lessEq)
open CenterBitReaders (Cells nodeRead)
open CenterOptimal (Node)
open CenterBitScan (pathPrice cheaper)

abbrev Vertex := Node Word
inductive State where
  | path (table : Cells) (u : Vertex) (xs : List Vertex) (pending : List Number)
  | reading (table : Cells) (v : Vertex) (xs : List Vertex) (pending : List Number)
      (sub : OperationalCenterResidualArc.State)
  | unwind (pending : List Number) (z : Number)
  | adding (pending : List Number) (sub : OperationalTourWinner.State)
  | done (z : Number)

def start (table : Cells) (u : Vertex) (xs : List Vertex) : State := .path table u xs []
def step : State → State
  | .path _ _ [] k => .unwind k zero
  | .path t u (v::xs) k => .reading t v xs k (OperationalCenterResidualArc.readStart t u v)
  | .reading t v xs k (.price z) => .path t v xs (z::k)
  | .reading t v xs k sub => .reading t v xs k (OperationalCenterResidualArc.step sub)
  | .unwind [] z => .done z
  | .unwind (a::as) z => .adding as (.sum a z,[])
  | .adding k (.num z,[]) => .unwind k z
  | .adding k sub => .adding k (OperationalTourWinner.step sub)
  | .done z => .done z

private theorem sumTrace (pending : List Number) (x y : Number) :
    Within step (.unwind (x::pending) y) (.unwind pending (plus x y).1) (3*(plus x y).2+2) := by
  have sum := Within.lift (outer := step) (State.adding pending)
    (fun s => by
      obtain ⟨ctrl,k⟩ := s
      cases ctrl <;> try exact Or.inl rfl
      case num z => cases k <;> first | exact Or.inl rfl | exact Or.inr rfl)
    (OperationalTourWinner.sum_steps x y [])
  have t := ((Within.single (step := step) (.unwind (x::pending) y)).seq sum).seq
    (Within.single (step := step) (.adding pending (.num (plus x y).1,[])))
  exact t.mono (by omega)

private theorem pathTrace (t : Cells) (u : Vertex) (xs : List Vertex) (pending : List Number) :
    let ref := pathPrice (nodeRead t id) u xs
    Within step (.path t u xs pending) (.unwind pending ref.1) (3*ref.2) := by
  induction xs generalizing u pending with
  | nil => exact (Within.single _).mono (by simp [pathPrice])
  | cons v xs ih =>
    let e := nodeRead t id u v
    let tail := pathPrice (nodeRead t id) v xs
    have cell := Within.lift (outer := step) (State.reading t v xs pending)
      (fun s => by cases s <;> first | exact Or.inl rfl | exact Or.inr rfl)
      (OperationalCenterResidualArc.read_steps t u v)
    have t1 := (Within.single (step := step) (.path t u (v::xs) pending)).seq cell
    have t2 := (t1.seq (Within.single (step := step) (.reading t v xs pending (.price e.1)))).seq
      (ih v (e.1::pending))
    have out := t2.seq (sumTrace pending e.1 tail.1)
    apply out.mono
    dsimp only [pathPrice,e,tail]
    omega

theorem price_steps (t : Cells) (u : Vertex) (xs : List Vertex) :
    let ref := pathPrice (nodeRead t id) u xs
    Within step (start t u xs) (.done ref.1) (3*ref.2+1) :=
  (pathTrace t u xs []).seq (Within.single _)

inductive Compare where
  | left (table : Cells) (u : Vertex) (right : List Vertex) (sub : State)
  | right (first : Number) (sub : State)
  | test (sub : OperationalTourWinner.State)
  | done (b : Bool)

def compareStart (t : Cells) (u : Vertex) (left right : List Vertex) : Compare := .left t u right (start t u left)
def compareStep : Compare → Compare
  | .left t u r (.done a) => .right a (start t u r)
  | .left t u r s => .left t u r (step s)
  | .right a (.done b) => .test (.less a b,[])
  | .right a s => .right a (step s)
  | .test (.flag b,[]) => .done b
  | .test s => .test (OperationalTourWinner.step s)
  | .done b => .done b

theorem cheaper_steps (t : Cells) (u : Vertex) (l r : List Vertex) :
    let ref := cheaper (nodeRead t id) u l r
    Within compareStep (compareStart t u l r) (.done ref.1) (3*ref.2) := by
  let a := pathPrice (nodeRead t id) u l
  let b := pathPrice (nodeRead t id) u r
  have left := Within.lift (outer := compareStep) (Compare.left t u r)
    (fun s => by cases s <;> first | exact Or.inl rfl | exact Or.inr rfl) (price_steps t u l)
  have right := Within.lift (outer := compareStep) (Compare.right a.1)
    (fun s => by cases s <;> first | exact Or.inl rfl | exact Or.inr rfl) (price_steps t u r)
  have test := Within.lift (outer := compareStep) Compare.test
    (fun s => by
      obtain ⟨c,k⟩ := s; cases c <;> try exact Or.inl rfl
      case flag z => cases k <;> cases z <;> first | exact Or.inl rfl | exact Or.inr rfl)
    (OperationalTourWinner.less_steps a.1 b.1 [])
  have first := (left.seq (Within.single (step := compareStep) (.left t u r (.done a.1)))).seq right
  have out := ((first.seq (Within.single (step := compareStep) (.right a.1 (.done b.1)))).seq test).seq
    (Within.single (step := compareStep) (.test (.flag (lessEq a.1 b.1).1,[])))
  apply out.mono
  dsimp only [cheaper,a,b]
  omega
end OperationalCenterPathPrice
#print axioms OperationalCenterPathPrice.price_steps
#print axioms OperationalCenterPathPrice.cheaper_steps
