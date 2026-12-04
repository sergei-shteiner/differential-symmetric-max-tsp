import Operational751Dispatch
import OperationalTourWinner

/-! Ordered maximization with a stepped signed-price routine. Equal prices
select the earlier candidate, as in the source's right-recursive bestBits. -/
namespace OperationalBest
open Operational751Dispatch (Leaf Port)
open OperationalTrace (Within)
open CenterBitDistances (Number lessEq)
open OrdinaryTourBitWork (bestBits)

inductive State {α : Type} (price : Leaf α Number) where
  | descend (a : α) (todo saved : List α)
  | base (a : α) (saved : List α) (sub : price.Frame)
  | unwind (a : α) (v : Number) (saved : List α)
  | read (a best : α) (v : Number) (saved : List α) (sub : price.Frame)
  | compare (a best : α) (u v : Number) (saved : List α) (sub : OperationalTourWinner.State)
  | done (a : α) (v : Number)

def step {α : Type} (p : Leaf α Number) : State p → State p
  | .descend a [] saved => .base a saved (.start a)
  | .descend a (b::bs) saved => .descend b bs (a::saved)
  | .base a saved (.returned v) => .unwind a v saved
  | .base a saved sub => .base a saved (p.step sub)
  | .unwind b v [] => .done b v
  | .unwind b v (a::saved) => .read a b v saved (.start a)
  | .read a b v saved (.returned u) => .compare a b u v saved (.less v u,[])
  | .read a b v saved sub => .read a b v saved (p.step sub)
  | .compare a b u v saved (.flag hit,[]) => if hit then .unwind a u saved else .unwind b v saved
  | .compare a b u v saved sub => .compare a b u v saved (OperationalTourWinner.step sub)
  | .done a v => .done a v

private theorem descend {α : Type} (cost : α → Number × Nat) (p : Leaf α Number) (c : Nat)
    (pc : ∀ a, p.Call a (cost a).1 (c*(cost a).2)) (a : α) (todo saved : List α) :
    let b := bestBits cost a todo
    Within (step p) (.descend a todo saved) (.unwind b.item b.price saved) ((c+5)*b.work) := by
  induction todo generalizing a saved with
  | nil =>
    have val := Within.lift (outer:=step p) (State.base a saved)
      (fun s => by cases s <;> first | exact Or.inr rfl | exact Or.inl rfl) (pc a)
    have h := (Within.single (step:=step p) (.descend a [] saved)).seq val
    apply (h.seq (Within.single (step:=step p) (.base a saved (.returned (cost a).1)))).mono
    simp only [bestBits,Nat.mul_add,Nat.add_mul]; omega
  | cons b bs ih =>
    let t := bestBits cost b bs
    let u := (cost a).1
    let lt := lessEq t.price u
    have tail := (Within.single (step:=step p) (.descend a (b::bs) saved)).seq (ih b (a::saved))
    have val := Within.lift (outer:=step p) (State.read a t.item t.price saved)
      (fun s => by cases s <;> first | exact Or.inr rfl | exact Or.inl rfl) (pc a)
    have h := (tail.seq (Within.single (step:=step p) (.unwind t.item t.price (a::saved)))).seq val
    have cmp := Within.lift (outer:=step p) (State.compare a t.item u t.price saved)
      (fun ⟨s,k⟩ => by
        cases s <;> try exact Or.inl rfl
        cases k <;> first | exact Or.inl rfl | exact Or.inr rfl | next b => cases b <;> exact Or.inr rfl)
      (OperationalTourWinner.less_steps t.price u [])
    have res := (h.seq (Within.single (step:=step p) (.read a t.item t.price saved (.returned u)))).seq cmp
    have z := res.seq (Within.single (step:=step p) (.compare a t.item u t.price saved (.flag lt.1,[])))
    cases hlt : lt.1 <;> simp only [step,hlt,Bool.false_eq_true,if_false,if_true] at z
    all_goals
      change (lessEq (bestBits cost b bs).price (cost a).1).1 = _ at hlt
      simp only [bestBits,hlt,Bool.false_eq_true,if_false,if_true]
      apply z.mono
      dsimp only [t,lt,u]
      simp only [Nat.mul_add,Nat.add_mul]; omega

theorem winner {α : Type} (cost : α → Number × Nat) (p : Leaf α Number) (c : Nat)
    (pc : ∀ a, p.Call a (cost a).1 (c*(cost a).2)) (a : α) (xs : List α) :
    let b := bestBits cost a xs
    Within (step p) (.descend a xs []) (.done b.item b.price) ((c+5)*b.work+1) :=
  (descend cost p c pc a xs []).seq (Within.single _)
end OperationalBest
#print axioms OperationalBest.winner
