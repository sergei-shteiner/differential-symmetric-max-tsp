import Operational751Dispatch

/-! Eager construction of the keyed matrices used by the centering
algorithm. Each row, column and call to the cell reader is stepped. -/
namespace OperationalPacked
open Operational751Dispatch (Leaf)
open OperationalTrace (Within)
open CenterBitScaling (mapMeter)
open CenterBitFull (packed)

inductive Frame (A B : Type) where
  | moreCols (a : A) (tail : List A)
  | cell (value : B)
  | moreRows (all tail : List A)
  | prepend (row : List B)
inductive Control {A B : Type} (p : Leaf (A×A) B) where
  | cols (a : A) (tail : List A)
  | rows (all tail : List A)
  | cell (s : p.Frame)
  | row (r : List B)
  | table (m : List (List B))
  | invalid
abbrev State {A B : Type} (p : Leaf (A×A) B) := Control p × List (Frame A B)

def step {A B : Type} (p : Leaf (A×A) B) : State p → State p
  | (.cols _ [],k) => (.row [],k)
  | (.cols a (b::bs),k) => (.cell (.start (a,b)),.moreCols a bs :: k)
  | (.cell (.returned v),.moreCols a bs :: k) => (.cols a bs,.cell v :: k)
  | (.cell s,k) => (.cell (p.step s),k)
  | (.row r,.cell v :: k) => (.row (v::r),k)
  | (.rows _ [],k) => (.table [],k)
  | (.rows all (a::as),k) => (.cols a all,.moreRows all as :: k)
  | (.row r,.moreRows all as :: k) => (.rows all as,.prepend r :: k)
  | (.table m,.prepend r :: k) => (.table (r::m),k)
  | (.table m,[]) => (.table m,[])
  | _ => (.invalid,[])

variable {A B : Type} (f : A → A → B × Nat) (p : Leaf (A×A) B) (c : Nat)
variable (calls : ∀ a b, p.Call (a,b) (f a b).1 (c*(f a b).2))
include calls

private theorem cols (a : A) (bs : List A) (k : List (Frame A B)) :
    let row := mapMeter (f a) bs
    Within (step p) (.cols a bs,k) (.row row.1,k) ((c+2)*row.2) := by
  induction bs generalizing k with
  | nil => exact (Within.single _).mono (by change 1≤(c+2)*1; omega)
  | cons b bs ih =>
    let v := (f a b).1
    let r := (mapMeter (f a) bs).1
    have read := Within.lift (outer:=step p) (fun s => (Control.cell s,.moreCols a bs :: k))
      (fun s => by cases s <;> first | exact Or.inr rfl | exact Or.inl rfl) (calls a b)
    have h := (Within.single (step:=step p) (.cols a (b::bs),k)).seq read
    have g := (h.seq (Within.single (step:=step p) (.cell (.returned v),.moreCols a bs :: k))).seq (ih (.cell v :: k))
    apply (g.seq (Within.single (step:=step p) (.row r,.cell v :: k))).mono
    simp only [mapMeter,Nat.mul_add,Nat.add_mul]; omega

private theorem rows (all tail : List A) (k : List (Frame A B)) :
    let m := mapMeter (fun a => mapMeter (f a) all) tail
    Within (step p) (.rows all tail,k) (.table m.1,k) ((c+2)*m.2) := by
  induction tail generalizing k with
  | nil => exact (Within.single _).mono (by change 1≤(c+2)*1; omega)
  | cons a as ih =>
    let r := (mapMeter (f a) all).1
    let m := (mapMeter (fun a => mapMeter (f a) all) as).1
    have h := (Within.single (step:=step p) (.rows all (a::as),k)).seq (cols f p c calls a all (.moreRows all as :: k))
    have g := (h.seq (Within.single (step:=step p) (.row r,.moreRows all as :: k))).seq (ih (.prepend r :: k))
    apply (g.seq (Within.single (step:=step p) (.table m,.prepend r :: k))).mono
    simp only [mapMeter,Nat.mul_add]; omega

theorem packed_steps (as : List A) :
    let m := packed as f
    Within (step p) (.rows as as,[]) (.table m.1,[]) ((c+2)*m.2) :=
  rows f p c calls as as []
end OperationalPacked
#print axioms OperationalPacked.packed_steps
