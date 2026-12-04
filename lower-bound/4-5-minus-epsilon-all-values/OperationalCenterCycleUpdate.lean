import OperationalCenterCycleCell
import CenterBitSeed

/-! One complete change of the materialized residual table after the
cycle detector has returned a witness. Traverse rows and columns in city
order, retaining their keys and cost words. Each occupancy change runs
the explicit edge-by-edge signed counter, including the closing edge. -/
namespace OperationalCenterCycleUpdate
open OperationalTrace (Within)
open RationalBitPreparation (Word)
open CenterBitDistances (Number)
open CenterBitReaders (Cell Cells cells occupancy)
open CenterOptimal (Node toggle)
open FourFifthsSolver (vertices vertex_values vertex_mem)
open CenterBitSeed (key)
open CenterBitScaling (replaceCells updateCell)
open OperationalCenterCycleCell (initial label)

abbrev Row := List (Word × Cell)
structure Pending where
  i : Nat
  name : Word
  rest : Cells
  saved : Cells

inductive State (n : Nat) where
  | rows (i : Nat) (rest saved : Cells)
  | cols (p : Pending) (j : Nat) (rest saved : Row)
  | walk (p : Pending) (j : Nat) (name : Word) (price : Number) (rest saved : Row)
      (sub : OperationalCenterCycleCell.State n)
  | rowOutput (p : Pending) (rev out : Row)
  | tableOutput (rev out : Cells)
  | done (out : Cells)

def start (n : Nat) (old : Cells) : State n := .rows 0 old []

def step {n : Nat} (s : Node (Fin n)) (pre : List (Node (Fin n))) : State n → State n
  | .rows _ [] rev => .tableOutput rev []
  | .rows i ((k,r)::rs) rev => .cols ⟨i,k,rs,rev⟩ 0 r []
  | .cols p _ [] rev => .rowOutput p rev []
  | .cols p j ((k,c)::cs) rev =>
    .walk p j k c.cost cs rev (.walk ⟨p.i,j,s⟩ s pre (initial c.occupied))
  | .walk p j k w cs rev (.done count) => .cols p (j+1) cs ((k,⟨w,label count⟩)::rev)
  | .walk p j k w cs rev sub => .walk p j k w cs rev (OperationalCenterCycleCell.step sub)
  | .rowOutput p [] out => .rows (p.i+1) p.rest ((p.name,out)::p.saved)
  | .rowOutput p (c::cs) out => .rowOutput p cs (c::out)
  | .tableOutput [] out => .done out
  | .tableOutput (r::rs) out => .tableOutput rs (r::out)
  | .done out => .done out

private def oneRow {n} (w : Fin n → Fin n → Number) (y : Fin n → Fin n → Int)
    (i : Fin n) (js : List (Fin n)) : Row :=
  js.map fun j => (key j,⟨w i j,occupancy (y i j)⟩)

private def grid {n} (w : Fin n → Fin n → Number) (y : Fin n → Fin n → Int)
    (is : List (Fin n)) : Cells := is.map fun i => (key i,oneRow w y i (vertices n))

section
variable {n : Nat} (s : Node (Fin n)) (pre : List (Node (Fin n)))

private theorem rowOutputTrace (p : Pending) (rev out : Row) :
    Within (step s pre) (.rowOutput p rev out)
      (.rows (p.i+1) p.rest ((p.name,rev.reverse++out)::p.saved)) (rev.length+1) := by
  induction rev generalizing out with
  | nil => exact Within.single _
  | cons c cs ih =>
    have t := (Within.single (step := step s pre) (.rowOutput p (c::cs) out)).seq (ih (c::out))
    simpa [List.append_assoc,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using t

private theorem tableOutputTrace (rev out : Cells) :
    Within (step s pre) (.tableOutput rev out) (.done (rev.reverse++out)) (rev.length+1) := by
  induction rev generalizing out with
  | nil => exact Within.single _
  | cons r rs ih =>
    have t := (Within.single (step := step s pre) (.tableOutput (r::rs) out)).seq (ih (r::out))
    simpa [List.append_assoc,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using t

private def perEdge (n pathLength : Nat) := (pathLength+1)*(2*n+5)+3

private theorem colTrace (w : Fin n → Fin n → Number) (y : Fin n → Fin n → Int)
    (binary : ∀ i j,y i j=0 ∨ y i j=1) (p : Pending) (i : Fin n) (index : p.i=i.val)
    (js : List (Fin n)) (j : Nat) (ordered : js.map Fin.val=List.range' j js.length) (rev : Row) :
    Within (step s pre) (.cols p j (oneRow w y i js) rev)
      (.rows (p.i+1) p.rest ((p.name,rev.reverse++oneRow w (toggle y s pre) i js)::p.saved))
      (js.length*perEdge n pre.length+rev.length+2) := by
  induction js generalizing j rev with
  | nil =>
    have t := (Within.single (step := step s pre) (.cols p j [] rev)).seq (rowOutputTrace s pre p rev [])
    exact t.mono (by simp; omega)
  | cons b bs ih =>
    simp only [List.map_cons,List.length_cons,List.range'_succ,List.cons.injEq] at ordered
    obtain ⟨rfl,order⟩ := ordered
    let c : Cell := ⟨w i b,occupancy (y i b)⟩
    let cs := oneRow w y i bs
    let c' : Cell := ⟨w i b,occupancy (toggle y s pre i b)⟩
    have old : initial c.occupied=y i b := by
      rcases binary i b with h|h <;> simp [c,h,initial,occupancy]
    have walk := Within.lift (outer := step s pre) (State.walk p b.val (key b) c.cost cs rev)
      (fun st => by cases st <;> first | exact Or.inl rfl | exact Or.inr rfl)
      (OperationalCenterCycleCell.walk_steps i b s s pre (y i b))
    rw [←index,←old] at walk
    have head := Within.single (step := step s pre) (.cols p b.val ((key b,c)::cs) rev)
    have ret := Within.single (step := step s pre)
      (.walk p b.val (key b) c.cost cs rev (.done (initial c.occupied +
        CenterDistances.cost (fun u v => CenterOptimal.jump u v i b) s (pre++[s]))))
    have done := (head.seq walk).seq ret
    have eq : step s pre (.walk p b.val (key b) c.cost cs rev (.done (initial c.occupied+
        CenterDistances.cost (fun u v => CenterOptimal.jump u v i b) s (pre++[s])))) =
        .cols p (b.val+1) cs ((key b,c')::rev) := by
      simp [step,c',OperationalCenterCycleCell.label_eq,old,toggle,c]
    rw [eq] at done
    have t := done.seq (ih _ order ((key b,c')::rev))
    simp only [oneRow,List.map_cons,List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons] at t ⊢
    apply t.mono
    dsimp only [perEdge]
    simp only [Nat.succ_mul]
    omega

theorem cycle_steps (w : Fin n → Fin n → Number) (y : Fin n → Fin n → Int)
    (binary : ∀ i j,y i j=0 ∨ y i j=1) :
    Within (step s pre) (start n (cells (vertices n) key w y))
      (.done (cells (vertices n) key w (toggle y s pre)))
      (n*(n*((pre.length+1)*(2*n+5)+3)+4)+2) := by
  have size : (vertices n).length=n := by simpa using congrArg List.length (vertex_values n)
  have verts : (vertices n).map Fin.val = List.range' 0 (vertices n).length := by
    rw [size,vertex_values,List.range_eq_range']
  have rows (is : List (Fin n)) (a : Nat) (order : is.map Fin.val=List.range' a is.length) (rev : Cells) :
      Within (step s pre) (.rows a (grid w y is) rev) (.done (rev.reverse++grid w (toggle y s pre) is))
        (is.length*(n*perEdge n pre.length+4)+rev.length+2) := by
    induction is generalizing a rev with
    | nil =>
      have t := (Within.single (step := step s pre) (.rows a [] rev)).seq (tableOutputTrace s pre rev [])
      exact t.mono (by simp; omega)
    | cons i is ih =>
      simp only [List.map_cons,List.length_cons,List.range'_succ,List.cons.injEq] at order
      obtain ⟨rfl,order⟩ := order
      let p : Pending := ⟨i.val,key i,grid w y is,rev⟩
      have cols := colTrace s pre w y binary p i rfl (vertices n) 0 verts []
      have tail := ih _ order ((key i,oneRow w (toggle y s pre) i (vertices n))::rev)
      have t := ((Within.single (step := step s pre) (.rows i.val (grid w y (i::is)) rev)).seq cols).seq tail
      simp only [grid,List.map_cons,List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons,
        List.length_nil,Nat.add_zero,size] at t ⊢
      apply t.mono
      rw [Nat.succ_mul]
      omega
  simpa [grid,oneRow,cells,start,size,perEdge] using rows (vertices n) 0 verts []

/-- Physical output of the update invoked after the cancellation routine
recognizes a short residual cycle. Every cost and key word is retained. -/
theorem production (w : Fin n → Fin n → Number) (y : Fin n → Fin n → Int)
    (binary : ∀ i j,y i j=0 ∨ y i j=1) (short : pre.length+1≤2*(vertices n).length) :
    let t := cells (vertices n) key w y
    Within (step s pre) (start n t)
      (.done (replaceCells (vertices n) key (updateCell key t s pre)).1)
      (n*(n*((pre.length+1)*(2*n+5)+3)+4)+2) := by
  let t := cells (vertices n) key w y
  have per := CenterBitScaling.updateCell_spec (vertices n) vertex_mem key (CenterBitSeed.key_injective n)
    n CenterBitSeed.key_length w y binary s pre short
  have out := (CenterBitScaling.replaceCells_spec (vertices n) key (updateCell key t s pre)
    (CenterBitScaling.updateBudget (vertices n).length n) (fun i _ j _ => (per i j).2)).1
  have eq : (replaceCells (vertices n) key (updateCell key t s pre)).1 =
      cells (vertices n) key w (toggle y s pre) := by
    rw [out]; simp only [t,fun i j => (per i j).1]; rfl
  change Within (step s pre) (start n t) (State.done (replaceCells (vertices n) key (updateCell key t s pre)).1) _
  rw [eq]
  exact cycle_steps s pre w y binary
end
end OperationalCenterCycleUpdate
#print axioms OperationalCenterCycleUpdate.cycle_steps
#print axioms OperationalCenterCycleUpdate.production
