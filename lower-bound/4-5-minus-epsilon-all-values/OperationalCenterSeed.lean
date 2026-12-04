import OperationalCenterSeedCell
import OperationalCityNames

/-! Build the entire initial cyclic factor by walking the materialized
binary city labels in order and running the shift-count machine per cell.
The output contains the production cost words, labels and occupancy. -/
namespace OperationalCenterSeed
open OperationalTrace (Within)
open RationalBitPreparation (Word)
open CenterBitReaders (Cell Cells cells occupancy)
open CenterBitSeed (key seedProgram cellBudget)
open CenterBitDistances (zero)
open CenterComplete (seedMatrix)
open FourFifthsSolver (vertices vertex_values)
open private seedCell seed_cell from CenterBitSeed

abbrev Row := List (Word × Cell)
structure Pending where
  i : Nat
  name : Word
  all : List Word
  rest : List Word
  saved : Cells

inductive State where
  | labels (sub : OperationalCityNames.State)
  | rows (all rest : List Word) (i : Nat) (rev : Cells)
  | cols (p : Pending) (rest : List Word) (j : Nat) (rev : Row)
  | evalCell (p : Pending) (key : Word) (rest : List Word) (j : Nat) (rev : Row)
      (sub : OperationalCenterSeedCell.State)
  | rowOutput (p : Pending) (rev out : Row)
  | tableOutput (rev out : Cells)
  | done (t : Cells)

def start (n : Nat) : State := .labels (OperationalCityNames.start n)
def step (n d : Nat) : State → State
  | .labels (.done ns) => .rows ns ns 0 []
  | .labels s => .labels (OperationalCityNames.step s)
  | .rows _ [] _ rev => .tableOutput rev []
  | .rows all (u::us) i rev => .cols ⟨i,u,all,us,rev⟩ all 0 []
  | .cols p [] _ rev => .rowOutput p rev []
  | .cols p (v::vs) j rev => .evalCell p v vs j rev (OperationalCenterSeedCell.start d)
  | .evalCell p v vs j rev (.done c) => .cols p vs (j+1) ((v,c)::rev)
  | .evalCell p v vs j rev s => .evalCell p v vs j rev (OperationalCenterSeedCell.step n p.i j s)
  | .rowOutput p [] out => .rows p.all p.rest (p.i+1) ((p.name,out)::p.saved)
  | .rowOutput p (c::cs) out => .rowOutput p cs (c::out)
  | .tableOutput [] out => .done out
  | .tableOutput (r::rs) out => .tableOutput rs (r::out)
  | .done out => .done out

private def oneRow (n d : Nat) (i : Fin n) (js : List (Fin n)) : Row :=
  js.map fun j => (key j,⟨zero,occupancy (seedMatrix n d i j)⟩)
private def grid (n d : Nat) (is : List (Fin n)) : Cells :=
  is.map fun i => (key i,oneRow n d i (vertices n))

private theorem rowOutputTrace (n d : Nat) (p : Pending) (rev out : Row) :
    Within (step n d) (.rowOutput p rev out) (.rows p.all p.rest (p.i+1) ((p.name,rev.reverse++out)::p.saved))
      (rev.length+1) := by
  induction rev generalizing out with
  | nil => exact Within.single _
  | cons c cs ih =>
    have t := (Within.single (step := step n d) (.rowOutput p (c::cs) out)).seq (ih (c::out))
    simpa [List.append_assoc,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using t

private theorem tableOutputTrace (n d : Nat) (rev out : Cells) :
    Within (step n d) (.tableOutput rev out) (.done (rev.reverse++out)) (rev.length+1) := by
  induction rev generalizing out with
  | nil => exact Within.single _
  | cons r rs ih =>
    have t := (Within.single (step := step n d) (.tableOutput (r::rs) out)).seq (ih (r::out))
    simpa [List.append_assoc,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using t

private theorem colTrace (n d : Nat) (deg : d<n) (p : Pending) (i : Fin n) (index : p.i=i.val)
    (js : List (Fin n)) (j : Nat) (ordered : js.map Fin.val=List.range' j js.length) (rev : Row) :
    Within (step n d) (.cols p (js.map key) j rev)
      (.rows p.all p.rest (p.i+1) ((p.name,rev.reverse++oneRow n d i js)::p.saved))
      (js.length*(2*cellBudget n d+3)+rev.length+2) := by
  induction js generalizing j rev with
  | nil =>
    have t := (Within.single (step := step n d) (.cols p [] j rev)).seq (rowOutputTrace n d p rev [])
    exact t.mono (by simp; omega)
  | cons b bs ih =>
    simp only [List.map_cons,List.length_cons,List.range'_succ,List.cons.injEq] at ordered
    obtain ⟨rfl,order⟩ := ordered
    have call := Within.lift (outer := step n d) (State.evalCell p (key b) (bs.map key) b.val rev)
      (step := OperationalCenterSeedCell.step n p.i b.val)
      (fun s => by cases s <;> first | exact Or.inl rfl | exact Or.inr rfl)
      (show Within (OperationalCenterSeedCell.step n p.i b.val) _ _ _ by
        rw [index]; exact OperationalCenterSeedCell.seed_steps i b d)
    have ⟨eq,cost⟩ := seed_cell deg i b
    change (seedCell n d i b).2≤cellBudget n d at cost
    rw [eq] at call
    let c : Cell := ⟨zero,occupancy (seedMatrix n d i b)⟩
    have enter := (Within.single (step := step n d) (.cols p ((key b)::(bs.map key)) b.val rev)).seq call
    have t := (enter.seq (Within.single (step := step n d)
      (.evalCell p (key b) (bs.map key) b.val rev (.done c)))).seq (ih _ order ((key b,c)::rev))
    simp only [oneRow,List.map_cons,List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons] at t ⊢
    apply t.mono
    simp only [Nat.succ_mul]
    omega

def budget (n d : Nat) := OperationalCityNames.budget n + n*(n*(2*cellBudget n d+3)+4)+3

theorem seed_steps (n d : Nat) (deg : d<n) :
    Within (step n d) (start n) (.done (seedProgram n d).1) (budget n d) := by
  let vs := vertices n
  have size : vs.length=n := by simpa [vs] using congrArg List.length (vertex_values n)
  have verts : vs.map Fin.val=List.range' 0 vs.length := by
    rw [size,←List.range_eq_range']; exact vertex_values n
  have ids : (List.range n).map Nat.bits=vs.map key := by
    simp [vs,←vertex_values n,List.map_map,Function.comp_def,key]
  have rows (is : List (Fin n)) (a : Nat) (order : is.map Fin.val=List.range' a is.length) (rev : Cells) :
      Within (step n d) (.rows (vs.map key) (is.map key) a rev) (.done (rev.reverse++grid n d is))
        (is.length*(n*(2*cellBudget n d+3)+4)+rev.length+2) := by
    induction is generalizing a rev with
    | nil =>
      have t := (Within.single (step := step n d) (.rows (vs.map key) [] a rev)).seq (tableOutputTrace n d rev [])
      exact t.mono (by simp; omega)
    | cons i is ih =>
      simp only [List.map_cons,List.length_cons,List.range'_succ,List.cons.injEq] at order
      obtain ⟨rfl,order⟩ := order
      let p : Pending := ⟨i.val,key i,vs.map key,is.map key,rev⟩
      have cols := colTrace n d deg p i rfl vs 0 verts []
      have tail := ih _ order ((key i,oneRow n d i vs)::rev)
      have t := ((Within.single (step := step n d) (.rows (vs.map key) ((key i)::(is.map key)) i.val rev)).seq cols).seq tail
      simp only [grid,List.map_cons,List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons,
        List.length_nil,Nat.add_zero,size] at t ⊢
      apply t.mono
      simp only [Nat.succ_mul]
      omega
  have names := Within.lift (outer := step n d) State.labels
    (fun s => by cases s <;> first | exact Or.inl rfl | exact Or.inr rfl) (OperationalCityNames.names_steps n)
  rw [ids] at names
  have out := (names.seq (Within.single (step := step n d) (.labels (.done (vs.map key))))).seq (rows vs 0 verts [])
  rw [(CenterBitSeed.seed_spec n d deg).1]
  simp only [List.reverse_nil,List.nil_append,List.length_nil,Nat.add_zero,size] at out
  exact out.mono (by unfold budget; omega)
end OperationalCenterSeed
#print axioms OperationalCenterSeed.seed_steps
