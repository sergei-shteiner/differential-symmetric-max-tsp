import Operational751Dispatch

/-! Materialize a dense matrix by stepping one supplied cell reader at a
time. All column, row and return-stack traversals are explicit. -/
namespace OperationalGridBuild
open Operational751Dispatch (Leaf)
open OperationalTrace (Within)
open CenterBitDistances (Number)
open OrdinaryTourBitWork (Matrix)
open private tabulate from OrdinaryRationalExactWork

inductive Frame where
  | column (i j left : Nat)
  | cell (v : Number)
  | row (n i left : Nat)
  | prepend (xs : List Number)
inductive Control (p : Leaf (Nat × Nat) Number) where
  | cols (i j left : Nat)
  | rows (n i left : Nat)
  | value (s : p.Frame)
  | line (r : List Number)
  | matrix (m : Matrix)
  | invalid
abbrev State (p : Leaf (Nat × Nat) Number) := Control p × List Frame

def step (p : Leaf (Nat × Nat) Number) : State p → State p
  | (.cols _ _ 0,k) => (.line [],k)
  | (.cols i j (l+1),k) => (.value (.start (i,j)),.column i (j+1) l :: k)
  | (.value (.returned v),.column i j l :: k) => (.cols i j l,.cell v :: k)
  | (.value sub,k) => (.value (p.step sub),k)
  | (.line r,.cell v :: k) => (.line (v::r),k)
  | (.rows _ _ 0,k) => (.matrix [],k)
  | (.rows n i (l+1),k) => (.cols i 0 n,.row n (i+1) l :: k)
  | (.line r,.row n i l :: k) => (.rows n i l,.prepend r :: k)
  | (.matrix m,.prepend r :: k) => (.matrix (r::m),k)
  | (.matrix m,[]) => (.matrix m,[])
  | _ => (.invalid,[])

private abbrev Run {p : Leaf (Nat × Nat) Number} (a b : Control p) (k : List Frame) (u : Nat) :=
  Within (step p) (a,k) (b,k) u

variable (f : Nat → Nat → Number × Nat) (p : Leaf (Nat × Nat) Number) (c : Nat)
variable (calls : ∀ i j, p.Call (i,j) (f i j).1 (c*(f i j).2))
include calls

private theorem cols (i j l : Nat) (k : List Frame) :
    let r := tabulate (f i) j l
    Run (p:=p) (.cols i j l) (.line r.1) k ((c+2)*r.2) := by
  induction l generalizing j k with
  | zero => exact (Within.single _).mono (by change 1≤(c+2)*1; omega)
  | succ l ih =>
    let v := (f i j).1
    let r := (tabulate (f i) (j+1) l).1
    have load := Within.lift (outer:=step p) (fun s => (Control.value s,.column i (j+1) l :: k))
      (fun s => by cases s <;> first | exact Or.inr rfl | exact Or.inl rfl) (calls i j)
    have h := (Within.single (step:=step p) (.cols i j (l+1),k)).seq load
    have g := (h.seq (Within.single (step:=step p) (.value (.returned v),.column i (j+1) l :: k))).seq
      (ih (j+1) (.cell v :: k))
    apply (g.seq (Within.single (step:=step p) (.line r,.cell v :: k))).mono
    simp only [tabulate,Nat.mul_add,Nat.add_mul]; omega

private theorem rows (n i l : Nat) (k : List Frame) :
    let t := tabulate (fun j => tabulate (f j) 0 n) i l
    Run (p:=p) (.rows n i l) (.matrix t.1) k ((c+2)*t.2) := by
  induction l generalizing i k with
  | zero => exact (Within.single _).mono (by change 1≤(c+2)*1; omega)
  | succ l ih =>
    let r := (tabulate (f i) 0 n).1
    let m := (tabulate (fun j => tabulate (f j) 0 n) (i+1) l).1
    have h := (Within.single (step:=step p) (.rows n i (l+1),k)).seq
      (cols f p c calls i 0 n (.row n (i+1) l :: k))
    have g := (h.seq (Within.single (step:=step p) (.line r,.row n (i+1) l :: k))).seq
      (ih (i+1) (.prepend r :: k))
    apply (g.seq (Within.single (step:=step p) (.matrix m,.prepend r :: k))).mono
    simp only [tabulate,Nat.mul_add]; omega

theorem materialize (n : Nat) :
    let m := CenterResidualGrids.materialize n f
    Within (step p) (.rows n 0 n,[]) (.matrix m.1,[]) ((c+2)*m.2) :=
  rows f p c calls n 0 n []
end OperationalGridBuild
#print axioms OperationalGridBuild.materialize
