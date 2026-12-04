import OperationalCenterLookup

/-! Price and availability of a directed residual edge between two
tagged binary city names. The same cell lookup supplies the price or
occupancy for either orientation. -/
namespace OperationalCenterResidualArc
open OperationalTrace (Within)
open RationalBitPreparation (Word)
open CenterBitDistances (Number zero negate)
open CenterBitReaders (Cells nodeRead nodeArc wordEq readCell)
open CenterOptimal (Node)
open private flag from CenterBitReaders

inductive State where
  | read (back : Bool) (sub : OperationalCenterLookup.State)
  | self (table : Cells) (i j : Word) (want : Bool) (sub : OperationalCenterLookup.EqState)
  | mark (want : Bool) (sub : OperationalCenterLookup.State)
  | price (w : Number)
  | allowed (ok : Bool)

def readStart (table : Cells) : Node Word → Node Word → State
  | .inl a,.inr b => .read false (OperationalCenterLookup.start table a b)
  | .inr b,.inl a => .read true (OperationalCenterLookup.start table a b)
  | _,_ => .price zero

def arcStart (table : Cells) : Node Word → Node Word → State
  | .inl i,.inr j => .self table i j false (.test i j)
  | .inr j,.inl i => .self table i j true (.test i j)
  | _,_ => .allowed false

def step : State → State
  | .read back (.done c) => .price (if back then negate c.cost else c.cost)
  | .read back sub => .read back (OperationalCenterLookup.step sub)
  | .self _ _ _ _ (.done true) => .allowed false
  | .self t i j b (.done false) => .mark b (OperationalCenterLookup.start t i j)
  | .self t i j b sub => .self t i j b (OperationalCenterLookup.eqStep sub)
  | .mark b (.done c) => .allowed (decide (c.occupied=some b))
  | .mark b sub => .mark b (OperationalCenterLookup.step sub)
  | .price w => .price w
  | .allowed a => .allowed a

private theorem readTrace (t : Cells) (i j : Word) (back : Bool) :
    Within step (.read back (OperationalCenterLookup.start t i j))
      (.price (if back then negate (readCell t i j).1.cost else (readCell t i j).1.cost))
      (2*(readCell t i j).2+1) := by
  have cell := Within.lift (outer := step) (State.read back)
    (fun s => by cases s <;> first | exact Or.inl rfl | exact Or.inr rfl)
    (OperationalCenterLookup.cell_steps t i j)
  exact cell.seq (Within.single _)

theorem read_steps (table : Cells) (u v : Node Word) :
    Within step (readStart table u v) (.price (nodeRead table id u v).1) (2*(nodeRead table id u v).2) := by
  cases u <;> cases v
  case inl.inl | inr.inr => exact (Within.refl _).mono (by simp [nodeRead])
  case inl.inr i j => exact (readTrace table i j false).mono (by simp only [nodeRead,id]; omega)
  case inr.inl j i => exact (readTrace table i j true).mono (by simp only [nodeRead,id]; omega)

private theorem flagTrace (t : Cells) (i j : Word) (b : Bool) :
    Within step (.self t i j b (.test i j)) (.allowed (flag t i j b).1) (2*(flag t i j b).2) := by
  have eq := Within.lift (outer := step) (State.self t i j b)
    (fun s => by cases s with
      | test _ _ => exact Or.inl rfl
      | done _ => exact Or.inr rfl)
    (OperationalCenterLookup.eq_steps i j)
  cases h : (wordEq i j).1 with
  | true =>
    rw [h] at eq
    have out := eq.seq (Within.single (step := step) (.self t i j b (.done true)))
    simp only [flag,h,if_true]
    exact out.mono (by omega)
  | false =>
    rw [h] at eq
    have cell := Within.lift (outer := step) (State.mark b)
      (fun s => by cases s <;> first | exact Or.inl rfl | exact Or.inr rfl)
      (OperationalCenterLookup.cell_steps t i j)
    have out := ((eq.seq (Within.single (step := step) (.self t i j b (.done false)))).seq cell).seq
      (Within.single (step := step) (.mark b (.done (readCell t i j).1)))
    simp only [flag,h,Bool.false_eq_true,if_false]
    exact out.mono (by omega)

theorem arc_steps (table : Cells) (u v : Node Word) :
    Within step (arcStart table u v) (.allowed (nodeArc table id u v).1) (2*(nodeArc table id u v).2) := by
  cases u <;> cases v
  case inl.inl | inr.inr => exact (Within.refl _).mono (by simp [nodeArc])
  case inl.inr i j => exact flagTrace table i j false
  case inr.inl j i => exact flagTrace table i j true
end OperationalCenterResidualArc
#print axioms OperationalCenterResidualArc.read_steps
#print axioms OperationalCenterResidualArc.arc_steps
