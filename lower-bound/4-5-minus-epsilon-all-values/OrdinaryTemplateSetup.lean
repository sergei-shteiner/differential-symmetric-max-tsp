import OrdinaryInternalRouteWork
import OrdinaryRepairBitWork

/-! Eager construction of the fixed short-row permutation library. The
insertion order is the one used by mathlib's List.permutations, so the
same tied candidates win. The counter includes the spine built by the
higher-order prefix at each insertion. No instance or external table is
an input to the setup program. -/
namespace OrdinaryTemplateSetup
open OrdinaryInternalRouteWork (Patterns patterns)
open private rangeFrom rangeFrom_spec from OrdinaryRepairBitWork

/-- Meter both building the prefix closure and applying all of its cons
operations when the full permuted row is emitted. -/
private def insertBits (x : Nat) (tail : List Nat) (acc : Patterns) :
    List Nat → (List Nat → List Nat × Nat) → (List Nat × Patterns) × Nat
  | [],_ => ((tail,acc),2)
  | y::ys,f =>
    let r := insertBits x tail acc ys (fun suffix => let z := f (y::suffix); (z.1,z.2+2))
    let out := f (x::y::r.1.1)
    ((y::r.1.1,out.1::r.1.2),r.2+out.2+7)

private theorem insert_eq (x : Nat) (tail : List Nat) (acc : Patterns) (ys : List Nat)
    (f : List Nat → List Nat × Nat) (g : List Nat → List Nat) (eq : ∀u,(f u).1=g u) :
    (insertBits x tail acc ys f).1=List.permutationsAux2 x tail acc ys g := by
  induction ys generalizing f g with
  | nil => rfl
  | cons y ys ih =>
    let cont := fun suffix => let z := f (y::suffix); (z.1,z.2+2)
    have h := ih cont (fun u => g (y::u)) (fun u => eq (y::u))
    change (y::(insertBits x tail acc ys cont).1.1,
      (f (x::y::(insertBits x tail acc ys cont).1.1)).1::(insertBits x tail acc ys cont).1.2) = _
    rw [h,eq]; rfl

private def block (x : Nat) (tail : List Nat) (acc : Patterns) : Patterns → Patterns × Nat
  | [] => (acc,1)
  | y::ys =>
    let t := block x tail acc ys
    let r := insertBits x tail t.1 y (fun z => (z,1))
    (r.1.2,t.2+r.2+3)

private theorem block_eq (x : Nat) (tail : List Nat) (acc ys : Patterns) :
    (block x tail acc ys).1=ys.foldr (fun y r => (List.permutationsAux2 x tail r y id).2) acc := by
  induction ys with
  | nil => rfl
  | cons y ys ih =>
    have e := insert_eq x tail (block x tail acc ys).1 y (fun z => (z,1)) id (fun _ => rfl)
    change (insertBits _ _ _ _ _).1.2=_
    rw [e,ih]; rfl

private def aux : List Nat → List Nat → Patterns × Nat
  | [],_ => ([],1)
  | x::xs,pre =>
    let rest := aux xs (x::pre)
    let others := aux pre []
    let r := block x xs rest.1 (pre::others.1)
    (r.1,rest.2+others.2+r.2+6)
termination_by xs pre => (xs.length+pre.length,xs.length)
decreasing_by all_goals (simp_wf; omega)

private theorem aux_eq : ∀ xs pre : List Nat,(aux xs pre).1=List.permutationsAux xs pre := by
  refine List.permutationsAux.rec (fun pre => by rw [aux,List.permutationsAux_nil]) ?_
  intro x xs pre ih more
  rw [aux]
  change (block x xs (aux xs (x::pre)).1 (pre::(aux pre []).1)).1=_
  rw [block_eq,ih,more,List.permutationsAux_cons]; rfl

private def template (n : Nat) : Patterns × Nat :=
  let ids := rangeFrom 0 n
  let rest := aux ids.1 []
  (ids.1::rest.1,ids.2+rest.2+3)

private theorem template_eq (n : Nat) : (template n).1=(List.range n).permutations := by
  simp only [template,rangeFrom_spec,←List.range_eq_range',aux_eq,List.permutations]

private def all : Nat → Nat → List Patterns × Nat
  | _,0 => ([],1)
  | i,k+1 =>
    let h := template i
    let t := all (i+1) k
    (h.1::t.1,h.2+t.2+5)

private theorem all_eq (i k : Nat) : (all i k).1=(List.range' i k).map (fun n => (List.range n).permutations) := by
  induction k generalizing i with
  | zero => rfl
  | succ k ih => simp only [all,ih,template_eq,List.range'_succ,List.map_cons]

def prepare (K : Nat) := all 0 K

/-- Finite setup charge depending only on the fixed short-row cutoff. -/
def cost (K : Nat) := (prepare K).2

theorem prepare_eq (K : Nat) : (prepare K).1=patterns K := by
  simpa only [prepare,patterns,←List.range_eq_range'] using all_eq 0 K

end OrdinaryTemplateSetup
#print axioms OrdinaryTemplateSetup.prepare_eq
