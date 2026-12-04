import OperationalCenterInputGet
import OperationalCenterShifted

/-! Read a single translated coefficient at any binary scale. City names
are physical words and the shift drops one stored bit per transition. -/
namespace OperationalCenterSource
open OperationalTrace (Within)
open RationalBitPreparation (Word)
open CenterBitScaling (Source shift)
open CenterBitTranslation (Input get shifted source)

def scale {V : Type} : Nat → Source V → Source V
  | 0,f => f
  | k+1,f => shift (scale k f)

theorem scale_eq {V : Type} (k : Nat) (f : Source V) (i j : V) :
    scale k f i j = ((f i j).1.drop k,(f i j).2+k) := by
  induction k with
  | zero => simp [scale]
  | succ k ih => simp [scale,shift,ih,List.drop_drop,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]

inductive State where
  | read (r : Word) (k : Nat) (sub : OperationalCenterInputGet.State)
  | price (k : Nat) (sub : OperationalCenterShifted.State)
  | drop (k : Nat) (value : Word)
  | done (value : Word)

def start (t : Input) (r : Word) (k : Nat) (u v : Word) : State :=
  .read r k (OperationalCenterInputGet.start t u v)
def step : State → State
  | .read r k (.done a) => .price k (OperationalCenterShifted.start r a)
  | .read r k sub => .read r k (OperationalCenterInputGet.step sub)
  | .price k (.done w) => .drop k w
  | .price k sub => .price k (OperationalCenterShifted.step sub)
  | .drop 0 w => .done w
  | .drop (_+1) [] => .done []
  | .drop (k+1) (_::ws) => .drop k ws
  | .done w => .done w

private theorem dropTrace (k : Nat) (w : Word) :
    Within step (.drop k w) (.done (w.drop k)) (k+1) := by
  induction k generalizing w with
  | zero => exact Within.single _
  | succ k ih =>
    cases w with
    | nil => exact (Within.single _).mono (by omega)
    | cons a xs => exact (ih xs).enter

theorem source_steps (t : Input) (r : Word) (k : Nat) (u v : Word) :
    let ref := scale k (source id t r) u v
    Within step (start t r k u v) (.done ref.1) (3*ref.2) := by
  let a := get t u v
  let z := shifted r a.1
  have read := Within.lift (outer := step) (State.read r k)
    (fun s => by cases s <;> first | exact Or.inl rfl | exact Or.inr rfl)
    (OperationalCenterInputGet.get_steps t u v)
  have price := Within.lift (outer := step) (State.price k)
    (fun s => by cases s <;> first | exact Or.inl rfl | exact Or.inr rfl)
    (OperationalCenterShifted.shifted_steps r a.1)
  have out := ((((read.seq (Within.single (step := step) (.read r k (.done a.1)))).seq price).seq
    (Within.single (step := step) (.price k (.done z.1))))).seq (dropTrace k z.1)
  rw [scale_eq]
  apply out.mono
  dsimp only [source,id,a,z]; omega
end OperationalCenterSource
#print axioms OperationalCenterSource.source_steps
