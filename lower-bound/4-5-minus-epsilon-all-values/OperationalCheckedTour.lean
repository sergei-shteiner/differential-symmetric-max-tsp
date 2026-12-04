import OperationalRepairLists
import Operational751Dispatch
import OrdinaryFiniteMatrix

/-! Return a typed tour after a stepped permutation check. The runtime first
constructs the reference order, then either returns the checked list or the
reference order. An erased safety invariant supplies the proof component of
the output subtype; no Prop is tested to construct that proof at runtime. -/
namespace OperationalCheckedTour
open OperationalTrace (Within)
open Operational751Dispatch (Leaf Port)
open TourAlgorithm (Tour)
open OrdinaryFiniteMatrix (check)
open private rangeFrom from OrdinaryRepairBitWork
open private permTest from OrdinaryTourBitWork
inductive Raw where
  | range (xs : List Nat) (s : OperationalRepairMachine.State)
  | test (s : OperationalRepairMachine.State)
  | done (xs : List Nat)

def start (n : Nat) (xs : List Nat) : Raw := .range xs (.range 0 n,[])
def step : Raw → Raw
  | .range xs (.cities ids,[]) => .test (.perm xs ids,[.guardPerm ids xs])
  | .range xs s => .range xs (OperationalRepairMachine.step s)
  | .test (.cities out,[]) => .done out
  | .test s => .test (OperationalRepairMachine.step s)
  | .done xs => .done xs

theorem raw (n : Nat) (xs : List Nat) : Within step (start n xs) (.done (check n xs).1.val) (check n xs).2 := by
  let ids := (rangeFrom 0 n).1
  have range := Within.lift (outer:=step) (Raw.range xs) (by
    rintro ⟨c,k⟩; cases c <;> try exact Or.inl rfl
    cases k <;> first | exact Or.inl rfl | exact Or.inr rfl) (OperationalRepairMachine.range_run 0 n [])
  have tested := OperationalRepairMachine.permutation_run xs ids [.guardPerm ids xs]
  have decideVal := tested.seq (Within.single _)
  have perm := Within.lift (outer:=step) Raw.test (by
    rintro ⟨c,k⟩; cases c <;> try exact Or.inl rfl
    cases k <;> first | exact Or.inl rfl | exact Or.inr rfl) decideVal
  have t := ((range.seq (Within.single _)).seq perm).seq (Within.single _)
  cases h : (permTest xs ids).1 <;> rw [h] at t <;>
    simp only [check,show (rangeFrom 0 n).1=ids from rfl,h,if_true,dif_pos,Bool.false_eq_true,dif_neg,not_false_eq_true] <;> exact t.mono (by omega)

private def Safe (n : Nat) (s : Raw) : Prop := ∀ j xs, step^[j] s=.done xs → xs.Perm (List.range n)

private theorem at_start (n : Nat) (xs : List Nat) : Safe n (start n xs) := by
  obtain ⟨k,_,got⟩ := raw n xs
  intro j ys done
  have tail (u : Nat) (v : List Nat) : step^[u] (.done v)=.done v :=
    (show Function.IsFixedPt step (.done v) from rfl).iterate u
  have a : step^[j+k] (start n xs)=.done (check n xs).1.val := by rw [Function.iterate_add_apply,got,tail]
  have b : step^[j+k] (start n xs)=.done ys := by rw [Nat.add_comm,Function.iterate_add_apply,done,tail]
  rw [a] at b
  cases b; exact (check n xs).1.property

private theorem advance {n s} (h : Safe n s) : Safe n (step s) := by
  intro j xs done
  apply h (j+1) xs
  rwa [Function.iterate_succ_apply]

private def op (n : Nat) : (xs : {s : Raw // Safe n s}) → {s : Raw // Safe n s} ⊕ Tour (List.range n)
  | ⟨.done xs,h⟩ => .inr ⟨xs,h 0 xs rfl⟩
  | ⟨s,h⟩ => .inl ⟨step s,advance h⟩

def leaf (n : Nat) : Leaf (List Nat) (Tour (List.range n)) where
  Memory := {s : Raw // Safe n s}
  instruction
    | .inl xs => .inl ⟨start n xs,at_start n xs⟩
    | .inr s => op n s

private theorem work (n : Nat) (s : Raw) (h : Safe n s) (j : Nat) (t : Tour (List.range n))
    (eq : step^[j] s=.done t.val) : Within (leaf n).step (.work ⟨s,h⟩) (.returned t) (j+1) := by
  induction j generalizing s with
  | zero =>
    change s=.done t.val at eq
    subst s; exact Within.single _
  | succ j ih =>
    rw [Function.iterate_succ_apply] at eq
    cases s with
    | range xs st => exact Within.enter (ih _ (advance h) eq)
    | test st => exact Within.enter (ih _ (advance h) eq)
    | done xs =>
      have fixed : step^[j] (step (.done xs))=.done xs := (show Function.IsFixedPt step (.done xs) from rfl).iterate j
      rw [fixed] at eq
      have hx := Raw.done.inj eq
      subst xs; exact (Within.single _).mono (by omega)

theorem call (n : Nat) (xs : List Nat) : (leaf n).Call xs (check n xs).1 ((check n xs).2+2) := by
  obtain ⟨j,b,eq⟩ := raw n xs
  have h := (Within.single (step:=(leaf n).step) (.start xs)).seq (work n _ (at_start n xs) j _ eq)
  exact h.mono (by omega)
end OperationalCheckedTour
#print axioms OperationalCheckedTour.call
