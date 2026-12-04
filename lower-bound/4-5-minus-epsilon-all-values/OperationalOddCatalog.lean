import Operational751Dispatch
import OperationalTourWinner
import OrdinaryParityBitWork

/-! Execute the odd solver's full ordered Cartesian cube, including repeated
labels. Each expanded tour is kept in source order. The base tour participates
in the final comparison even when there are no triples. -/
namespace OperationalOddCatalog
open OperationalTrace (Within)
open Operational751Dispatch (Leaf Port)
open OrdinaryTourBitWork (Matrix bestBits cycleBits)
open OrdinaryParityBitWork (EvenTrial oddTour)
open private blocks oneGuess appendCount from OrdinaryParityBitWork
abbrev Cities := List Nat
abbrev Tours := List Cities
abbrev Guess := Nat×Nat×Nat
abbrev Guesser := Leaf Guess Cities
inductive Phase where | heads | lefts (h : Nat) | rights (h l : Nat)
inductive Frame where
  | beginCube | score (ts : Tours)
  | rest (ids : Cities) (p : Phase) (xs : Cities) | merge (front : Tours) | cons (x : Cities)
inductive Control (g : Guesser) where
  | range (left : Nat) (acc : Cities)
  | rows (ids : Cities) (p : Phase) (xs : Cities) | child (ids : Cities) (p : Phase) (i : Nat)
  | guess (s : g.Frame) | batch (ts : Tours) | append (xs ys : Tours)
  | ids (xs : Cities) | win (s : OperationalTourWinner.State) | result (xs : Cities) | invalid
abbrev State (g : Guesser) := Control g × List Frame
def start (g : Guesser) (n : Nat) : State g := (.range n [],[.beginCube])
def step (g : Guesser) (n : Nat) (m : Matrix) : State g → State g
  | (.range 0 acc,k) => (.ids acc,k)
  | (.range (a+1) acc,k) => (.range a (a::acc),k)
  | (.ids ids,.beginCube::k) => (.rows ids .heads ids,k)
  | (.rows _ _ [],k) => (.batch [],k)
  | (.rows ids p (x::xs),k) => (.child ids p x,.rest ids p xs::k)
  | (.child ids .heads h,k) => (.rows ids (.lefts h) ids,k)
  | (.child ids (.lefts h) l,k) => (.rows ids (.rights h l) ids,k)
  | (.child _ (.rights h l) r,k) => (.guess (.start (h,l,r)),k)
  | (.guess (.returned xs),k) => (.batch [xs],k)
  | (.guess s,k) => (.guess (g.step s),k)
  | (.batch front,.rest ids p xs::k) => (.rows ids p xs,.merge front::k)
  | (.batch back,.merge front::k) => (.append front back,k)
  | (.append [] ys,k) => (.batch ys,k)
  | (.append (x::xs) ys,k) => (.append xs ys,.cons x::k)
  | (.batch ts,.cons x::k) => (.batch (x::ts),k)
  | (.batch ts,[]) => (.range (n+1) [],[.score ts])
  | (.ids vs,.score ts::k) => (.win (.best m vs ts,[]),k)
  | (.win (.won xs _,[]),k) => (.result xs,k)
  | (.win s,k) => (.win (OperationalTourWinner.step s),k)
  | (.result xs,[]) => (.result xs,[])
  | _ => (.invalid,[])
private abbrev Run (g : Guesser) (n : Nat) (m : Matrix) (a b : Control g) (k : List Frame) (u : Nat) := Within (step g n m) (a,k) (b,k) u
private abbrev one (g : Guesser) (n : Nat) (m : Matrix) (s : State g) := Within.single (step:=step g n m) s

private theorem range_run (g : Guesser) (n : Nat) (m : Matrix) (d : Nat) (acc : Cities) (k : List Frame) :
    Run g n m (.range d acc) (.ids (List.range d++acc)) k (d+1) := by
  induction d generalizing acc with
  | zero => exact one g n m _
  | succ d ih =>
    simpa only [List.range_succ,List.append_assoc,List.singleton_append] using
      (Within.enter (a:=(Control.range (d+1) acc,k)) (ih (d::acc)))

private theorem append_run (g : Guesser) (n : Nat) (m : Matrix) (xs ys : Tours) (k : List Frame) :
    Run g n m (.append xs ys) (.batch (appendCount xs ys).1) k (appendCount xs ys).2 := by
  induction xs generalizing k with
  | nil => exact one g n m _
  | cons x xs ih =>
    apply (((one g n m (.append (x::xs) ys,k)).seq (ih (.cons x::k))).seq (Within.single _)).mono
    simp only [appendCount]; omega

private theorem fold (g : Guesser) (n : Nat) (m : Matrix) (ids : Cities) (p : Phase) (xs : Cities)
    (f : Nat → Tours×Nat) (C : Nat) (big : 3≤C)
    (each : ∀ i∈xs, ∀ k, Run g n m (.child ids p i) (.batch (f i).1) k (C*(f i).2+2)) (k : List Frame) :
    Run g n m (.rows ids p xs) (.batch (blocks f xs).1) k (C*(blocks f xs).2) := by
  induction xs generalizing k with
  | nil => exact (one g n m _).mono (by simp only [blocks,Nat.mul_one]; omega)
  | cons a xs ih =>
    have head := (one g n m (.rows ids p (a::xs),k)).seq (each a (.head _) (.rest ids p xs::k))
    have tail := (head.seq (Within.single _)).seq (ih (fun i hi => each i (.tail _ hi)) (.merge (f a).1::k))
    have z := (tail.seq (Within.single _)).seq (append_run g n m (f a).1 (blocks f xs).1 k)
    apply z.mono
    have room := Nat.le_mul_of_pos_left (appendCount (f a).1 (blocks f xs).1).2 (by omega : 0<C)
    simp only [blocks,Nat.mul_add]; omega

def expandVal (m : Matrix) (n : Nat) (even : EvenTrial n) (h l r : Nat) :=
  (OrdinaryParityBitWork.expand m n h (even h l r).1.val).1

private theorem cube (g : Guesser) (n : Nat) (m : Matrix) (even : EvenTrial n) (C : Nat) (big : 3≤C)
    (call : ∀ h<n,∀ l<n,∀ r<n, g.Call (h,l,r) (expandVal m n even h l r) (C*(oneGuess m n even h l r).2))
    (k : List Frame) :
    let ids := List.range n
    let f := oneGuess m n even
    Run g n m (.rows ids .heads ids) (.batch (blocks (fun h => blocks (fun l => blocks (f h l) ids) ids) ids).1) k
      (C*(blocks (fun h => blocks (fun l => blocks (f h l) ids) ids) ids).2) := by
  let ids := List.range n
  let f := oneGuess m n even
  apply fold g n m ids .heads ids _ C big
  intro h hh k1
  have inner : ∀ l ∈ ids, ∀ k2, Run g n m (.child ids (.lefts h) l) (.batch (blocks (f h l) ids).1) k2 (C*(blocks (f h l) ids).2+2) := by
    intro l lh k2
    apply ((one g n m (.child ids (.lefts h) l,k2)).seq (fold g n m ids (.rights h l) ids (f h l) C big ?_ k2)).mono (by omega)
    intro r rh stack
    have run := Within.lift (outer:=step g n m) (fun s => (Control.guess s,stack)) (by
      intro s; cases s <;> first | exact Or.inl rfl | exact Or.inr rfl)
      (call h (List.mem_range.mp hh) l (List.mem_range.mp lh) r (List.mem_range.mp rh))
    exact (((one g n m (.child ids (.rights h l) r,stack)).seq run).seq (Within.single _)).mono (by dsimp only [f]; omega)
  apply ((one g n m (.child ids .heads h,k1)).seq (fold g n m ids (.lefts h) ids _ C big inner k1)).mono
  dsimp only [f,ids]; omega

theorem run (g : Guesser) (n : Nat) (m : Matrix) (even : EvenTrial n) (C : Nat) (big : 8≤C)
    (call : ∀ h<n,∀ l<n,∀ r<n, g.Call (h,l,r) (expandVal m n even h l r) (C*(oneGuess m n even h l r).2)) :
    Within (step g n m) (start g n) (.result (oddTour m n even).1,[]) (C*(oddTour m n even).2) := by
  let ids := List.range n
  let f := oneGuess m n even
  let seen := blocks (fun h => blocks (fun l => blocks (f h l) ids) ids) ids
  have r := range_run g n m n [] [.beginCube]
  rw [List.append_nil] at r
  have built := cube g n m even C (by omega) call []
  have t := (r.seq (Within.single _)).seq built
  have base := range_run g n m (n+1) [] [.score seen.1]
  rw [List.append_nil] at base
  have catalog := (t.seq (Within.single _)).seq base
  have win := Within.lift (outer:=step g n m) (fun s => (Control.win s,[])) (by
    rintro ⟨c,k⟩; cases c <;> cases k <;> first | exact Or.inl rfl | exact Or.inr rfl)
    (OperationalTourWinner.winner_steps m (List.range (n+1)) seen.1 [])
  apply (((catalog.seq (Within.single _)).seq win).seq (Within.single _)).mono
  have better := Nat.mul_le_mul_right (bestBits (cycleBits m) (List.range (n+1)) seen.1).work big
  have gen := Nat.mul_le_mul_right (6*(n+2)) big
  change n+1+1+C*seen.2+1+(n+1+1)+1+8*(bestBits (cycleBits m) _ seen.1).work+1≤C*(seen.2+(bestBits (cycleBits m) _ seen.1).work+6*(n+2))
  simp only [Nat.mul_add] at gen ⊢; omega
end OperationalOddCatalog
#print axioms OperationalOddCatalog.run
