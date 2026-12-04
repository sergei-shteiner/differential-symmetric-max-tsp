import OperationalCenterInputGet
import OperationalCenterResidualArc
import OperationalPacked

/-! Read monetary edge weights and occupancy from the actual keyed input
and matching tables, then materialize the residual matrix. -/
namespace OperationalCenterPriceTable
open Operational751Dispatch (Leaf Port)
open OperationalTrace (Within)
open RationalBitPreparation (Word)
open CenterOptimal (Node)
open CenterBitDistances (Number zero negate)
open CenterBitReaders (Cells nodeArc readCell)
open CenterBitTranslation (Input get)
open CenterBitFull (number original edge mass packed)

abbrev Vertex := Node Word
inductive Original where
  | fetch (back : Bool) (s : OperationalCenterInputGet.State)
  | done (v : Number)

def originalStart (t : Input) : Vertex → Vertex → Original
  | .inl i,.inr j => .fetch false (OperationalCenterInputGet.start t i j)
  | .inr j,.inl i => .fetch true (OperationalCenterInputGet.start t i j)
  | _,_ => .done zero

def originalStep : Original → Original
  | .fetch back (.done x) => .done (if back then negate (number x) else number x)
  | .fetch back sub => .fetch back (OperationalCenterInputGet.step sub)
  | .done v => .done v

private theorem fetch (t : Input) (i j : Word) (back : Bool) :
    Within originalStep (.fetch back (OperationalCenterInputGet.start t i j))
      (.done (if back then negate (number (get t i j).1) else number (get t i j).1)) (2*(get t i j).2+1) := by
  have g := Within.lift (outer:=originalStep) (Original.fetch back)
    (fun s => by cases s <;> first | exact Or.inr rfl | exact Or.inl rfl) (OperationalCenterInputGet.get_steps t i j)
  exact g.seq (Within.single _)

private theorem original_steps (t : Input) (u v : Vertex) :
    Within originalStep (originalStart t u v) (.done (original id t u v).1) (2*(original id t u v).2) := by
  cases u <;> cases v
  case inl.inl | inr.inr => exact (Within.refl _).mono (Nat.zero_le _)
  case inl.inr i j => apply (fetch t i j false).mono; simp only [original,id_eq]; omega
  case inr.inl j i => apply (fetch t i j true).mono; simp only [original,id_eq]; omega

inductive State where
  | arc (u v : Vertex) (s : OperationalCenterResidualArc.State)
  | read (s : Original)
  | done (result : Option Number)

def start (matched : Cells) (u v : Vertex) : State :=
  .arc u v (OperationalCenterResidualArc.arcStart matched u v)

def step (t : Input) : State → State
  | .arc u v (.allowed b) => if b then .read (originalStart t u v) else .done none
  | .arc u v sub => .arc u v (OperationalCenterResidualArc.step sub)
  | .read (.done x) => .done (some x)
  | .read sub => .read (originalStep sub)
  | .done x => .done x

private theorem edge_steps (t : Input) (matched : Cells) (u v : Vertex) :
    Within (step t) (start matched u v) (.done (edge id t matched u v).1) (3*(edge id t matched u v).2) := by
  have arc := Within.lift (outer:=step t) (State.arc u v)
    (fun s => by cases s <;> first | exact Or.inr rfl | exact Or.inl rfl) (OperationalCenterResidualArc.arc_steps matched u v)
  cases h : (nodeArc matched id u v).1 with
  | false =>
    rw [h] at arc
    simp only [edge,h,Bool.false_eq_true,if_false]
    apply (arc.seq (Within.single _)).mono; omega
  | true =>
    rw [h] at arc
    have read := Within.lift (outer:=step t) State.read
      (fun s => by cases s <;> first | exact Or.inr rfl | exact Or.inl rfl) (original_steps t u v)
    have h' := (arc.seq (Within.single (step:=step t) (.arc u v (.allowed true)))).seq read
    simp only [edge,h,if_true]
    apply (h'.seq (Within.single _)).mono; omega

def leaf (t : Input) (matched : Cells) : Leaf (Vertex×Vertex) (Option Number) where
  Memory := State
  instruction
    | .inl (u,v) => .inl (start matched u v)
    | .inr (.done x) => .inr x
    | .inr sub => .inl (step t sub)

private theorem call (t : Input) (matched : Cells) (u v : Vertex) :
    (leaf t matched).Call (u,v) (edge id t matched u v).1 (5*(edge id t matched u v).2) := by
  have tr := Within.lift (outer:=(leaf t matched).step) Port.work
    (fun s => by cases s <;> first | exact Or.inl rfl | exact Or.inr rfl) (edge_steps t matched u v)
  have f := ((Within.single (step:=(leaf t matched).step) (.start (u,v))).seq tr).seq (Within.single _)
  apply f.mono; dsimp only [edge]; split <;> dsimp only <;> omega

theorem packed_edges (t : Input) (matched : Cells) (vs : List Vertex) :
    let reader := leaf t matched
    let m := packed vs (edge id t matched)
    Within (OperationalPacked.step reader) (.rows vs vs,[]) (.table m.1,[]) (7*m.2) :=
  OperationalPacked.packed_steps (edge id t matched) (leaf t matched) 5 (call t matched) vs

inductive MassState where
  | first (a b : Word) (s : OperationalCenterLookup.State)
  | second (v : Bool) (s : OperationalCenterLookup.State)
  | done (v : Nat)

def massStart (matched : Cells) (a b : Word) : MassState := .first a b (OperationalCenterLookup.start matched a b)
def massStep (m : Cells) : MassState → MassState
  | .first a b (.done c) => .second (decide (c.occupied=some true)) (OperationalCenterLookup.start m b a)
  | .first a b sub => .first a b (OperationalCenterLookup.step sub)
  | .second left (.done c) => .done (left.toNat+(decide (c.occupied=some true)).toNat)
  | .second left sub => .second left (OperationalCenterLookup.step sub)
  | .done x => .done x

def massLeaf (m : Cells) : Leaf (Word×Word) Nat where
  Memory := MassState
  instruction
    | .inl (a,b) => .inl (massStart m a b)
    | .inr (.done x) => .inr x
    | .inr sub => .inl (massStep m sub)

private theorem mass_call (m : Cells) (a b : Word) :
    (massLeaf m).Call (a,b) (mass m a b).1 (4*(mass m a b).2) := by
  let hit := decide ((readCell m a b).1.occupied=some true)
  have l := Within.lift (outer:=massStep m) (MassState.first a b)
    (fun s => by cases s <;> first | exact Or.inr rfl | exact Or.inl rfl) (OperationalCenterLookup.cell_steps m a b)
  have r := Within.lift (outer:=massStep m) (MassState.second hit)
    (fun s => by cases s <;> first | exact Or.inr rfl | exact Or.inl rfl) (OperationalCenterLookup.cell_steps m b a)
  have z := ((l.seq (Within.single (step:=massStep m) (.first a b (.done (readCell m a b).1)))).seq r).seq (Within.single _)
  have v := Within.lift (outer:=(massLeaf m).step) Port.work
    (fun s => by cases s <;> first | exact Or.inl rfl | exact Or.inr rfl) z
  have f := ((Within.single (step:=(massLeaf m).step) (.start (a,b))).seq v).seq (Within.single _)
  apply f.mono; simp only [mass]; omega

theorem packed_mass (m : Cells) (vs : List Word) :
    let reader := massLeaf m
    let mat := packed vs (mass m)
    Within (OperationalPacked.step reader) (.rows vs vs,[]) (.table mat.1,[]) (6*mat.2) :=
  OperationalPacked.packed_steps (mass m) _ 4 (mass_call m) vs
end OperationalCenterPriceTable
#print axioms OperationalCenterPriceTable.packed_edges
#print axioms OperationalCenterPriceTable.packed_mass
