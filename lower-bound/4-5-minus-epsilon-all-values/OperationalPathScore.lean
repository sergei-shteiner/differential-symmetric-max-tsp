import OperationalBest
import OrdinaryInternalRouteWork

/-! Signed sums on open paths, including zero-edge paths. -/
namespace OperationalPathScore
open OperationalTrace (Within)
open Operational751Dispatch (Leaf Port)
open CenterBitDistances (Number plus zero)
open OrdinaryTourBitWork (Matrix read)
open private tailScore score from OrdinaryInternalRouteWork
abbrev Cities := List Nat

inductive Frame where
  | more (b : Nat) (bs : Cities)
  | finish (e : Number)
inductive Control where
  | tail (a : Nat) (xs : Cities)
  | basic (s : OperationalTourWinner.State)
  | value (x : Number)
  | invalid
abbrev State := Control × List Frame

def step (m : Matrix) : State → State
  | (.tail _ [],k) => (.value zero,k)
  | (.tail a (b::bs),k) => (.basic (.row m a b,[]),.more b bs :: k)
  | (.basic (.num x,[]),k) => (.value x,k)
  | (.basic s,k) => (.basic (OperationalTourWinner.step s),k)
  | (.value e,.more b bs :: k) => (.tail b bs,.finish e :: k)
  | (.value t,.finish e :: k) => (.basic (.sum e t,[]),k)
  | s => s

private theorem basic (m : Matrix) (k : List Frame) {a b : OperationalTourWinner.State} {u : Nat}
    (h : Within OperationalTourWinner.step a b u) :
    Within (step m) (.basic a,k) (.basic b,k) u :=
  Within.lift (fun s => (Control.basic s,k)) (fun ⟨s,k⟩ => by
    cases s <;> try exact Or.inl rfl
    cases k <;> first | exact Or.inl rfl | exact Or.inr rfl) h

private theorem tail (m : Matrix) (a : Nat) (xs : Cities) (k : List Frame) :
    Within (step m) (.tail a xs,k) (.value (tailScore m a xs).1,k) (5*(tailScore m a xs).2) := by
  induction xs generalizing a k with
  | nil => exact (Within.single _).mono (by change 1≤5; decide)
  | cons b bs ih =>
    let e := (read m a b).1
    let t := (tailScore m b bs).1
    have rd := basic m (.more b bs :: k) (OperationalTourWinner.read_steps m a b [])
    have x := ((Within.single (step:=step m) (.tail a (b::bs),k)).seq rd).seq
      (Within.single (step:=step m) (.basic (.num e,[]),.more b bs :: k))
    have y := ((x.seq (Within.single (step:=step m) (.value e,.more b bs :: k))).seq
      (ih b (.finish e :: k))).seq (Within.single (step:=step m) (.value t,.finish e :: k))
    have z := (y.seq (basic m k (OperationalTourWinner.sum_steps e t []))).seq
      (Within.single (step:=step m) (.basic (.num (plus e t).1,[]),k))
    apply z.mono; simp only [tailScore,e,t]; omega

def leaf (m : Matrix) : Leaf Cities Number where
  Memory := State
  instruction
    | .inl [] => .inr zero
    | .inl (a::as) => .inl (.tail a as,[])
    | .inr (.value x,[]) => .inr x
    | .inr s => .inl (step m s)

theorem call (m : Matrix) (xs : Cities) :
    (leaf m).Call xs (score m xs).1 (7*(score m xs).2) := by
  cases xs with
  | nil => exact (Within.single _).mono (by change 1≤7; decide)
  | cons a xs =>
    have h := Within.lift (outer:=(leaf m).step) Port.work (fun ⟨c,k⟩ => by
      cases c <;> try exact Or.inl rfl
      cases k <;> first | exact Or.inl rfl | exact Or.inr rfl) (tail m a xs [])
    have t := ((Within.single (step:=(leaf m).step) (.start (a::xs))).seq h).seq
      (Within.single (step:=(leaf m).step) (.work (.value (tailScore m a xs).1,[])))
    apply t.mono
    have pos : 0 < (tailScore m a xs).2 := by cases xs <;> simp only [tailScore] <;> omega
    change 1+5*(tailScore m a xs).2+1 ≤ 7*(tailScore m a xs).2
    omega
end OperationalPathScore
#print axioms OperationalPathScore.call
