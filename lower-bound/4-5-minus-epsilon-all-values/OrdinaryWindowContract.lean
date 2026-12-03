import OrdinaryHeavyWindow
import OrdinaryParity

/-! Contract a guessed path of four consecutive edges into its first city.
Only the two guessed external attachments receive their original prices.
One of the two orientations of the path can always restore the charged edges. -/
namespace OrdinaryWindowContract
open PathSplice TourAlgorithm OrdinaryParity

structure Guess where
  a : Nat
  b : Nat
  c : Nat
  d : Nat
  e : Nat
  left : Nat
  right : Nat

namespace Guess

def block (g : Guess) := [g.a,g.b,g.c,g.d,g.e]
def insideBill (g : Guess) (w : Weights) := w g.a g.b + w g.b g.c + w g.c g.d + w g.d g.e
def reduced (g : Guess) (w : Weights) := contracted w g.e g.a g.left g.right
def labels (g : Guess) (xs : List Nat) := g.a :: xs.filter (fun v => !(g.block.contains v))

def restore (g : Guess) (w : Weights) (tour : List Nat) :=
  let rest := around g.a tour
  better w (g.block ++ rest) (g.block.reverse ++ rest)

end Guess
open Guess

private theorem full_score (w : Weights) (g : Guess) (first last : Nat) (mid : List Nat) :
    cycleCost w (g.block ++ first::(mid++[last])) =
      g.insideBill w + w g.e first + walk w first mid last + w last g.a := by
  change walk w g.a (g.b::g.c::g.d::g.e::first::(mid++[last])) g.a = _
  rw [walk,walk,walk,walk,walk,walk_split,walk]
  unfold insideBill; omega

private theorem reverse_score (w : Weights) (sym : ∀ i j, w i j=w j i) (g : Guess)
    (first last : Nat) (mid : List Nat) :
    cycleCost w (g.block.reverse ++ first::(mid++[last])) =
      g.insideBill w + w g.a first + walk w first mid last + w last g.e := by
  change walk w g.e (g.d::g.c::g.b::g.a::first::(mid++[last])) g.e = _
  rw [walk,walk,walk,walk,walk,walk_split,walk]
  unfold insideBill
  rw [sym g.e g.d,sym g.d g.c,sym g.c g.b,sym g.b g.a]; omega

private theorem folded_score (w : Weights) (g : Guess) (first last : Nat) (mid : List Nat)
    (away : ∀ v ∈ first::(mid++[last]), v ≠ g.a) :
    cycleCost (g.reduced w) (g.a::first::(mid++[last])) =
      (g.reduced w) g.a first + walk w first mid last + (g.reduced w) last g.a := by
  change walk (g.reduced w) g.a (first::(mid++[last])) g.a = _
  rw [walk,walk_split,walk]
  change _ + (walk (contracted w g.e g.a g.left g.right) first mid last + _) = _
  rw [middle_eq w g.e g.a g.left g.right first last mid away]; omega

theorem restore_spec (w : Weights) (sym : ∀ i j,w i j = w j i) (nn : ∀ i j,0 ≤ w i j)
    (g : Guess) (rest ts : List Nat) (order : ts.Perm (g.a::rest))
    (distinct : (g.a::rest).Nodup) (size : 2 ≤ rest.length) :
    (g.restore w ts).Perm (g.block++rest) ∧
    g.insideBill w + cycleCost (g.reduced w) ts ≤ cycleCost w (g.restore w ts) := by
  have mem := order.mem_iff.mpr (List.mem_cons_self ..)
  obtain ⟨perm,score⟩ := around_spec g.a ts mem
  let tail := around g.a ts
  have pm : tail.Perm rest := (perm.trans order).cons_inv
  obtain ⟨first,mid,last,repr⟩ := splitEnds tail (by have := pm.length_eq; omega)
  have cut := better_spec w (g.block++tail) (g.block.reverse++tail)
  change (better w (g.block++tail) (g.block.reverse++tail)).Perm _ ∧
    _ ≤ cycleCost w (better w (g.block++tail) (g.block.reverse++tail))
  constructor
  · rcases cut.1 with h|h
    · rw [h]; exact (List.Perm.refl _).append pm
    · rw [h]; exact (List.reverse_perm g.block).append pm
  · have nd : (g.a::tail).Nodup := (perm.trans order).symm.nodup distinct
    rw [repr] at nd
    have no := (List.nodup_cons.mp nd).1
    have away (v) (mem : v ∈ first::(mid++[last])) : v ≠ g.a := fun eq => no (eq ▸ mem)
    have lastAway := away last (by simp)
    have differ : first ≠ last := by
      have := (List.nodup_cons.mp (List.nodup_cons.mp nd).2).1
      intro eq; apply this; simp [eq]
    have choose1 := cut.2.1
    have choose2 := cut.2.2
    rw [show g.block++tail = g.block++first::(mid++[last]) from congrArg _ repr,full_score] at choose1
    rw [show g.block.reverse++tail = g.block.reverse++first::(mid++[last]) from congrArg _ repr,
      reverse_score _ sym] at choose2
    rw [←score (g.reduced w)]
    change _ + cycleCost (g.reduced w) (g.a::tail) ≤ _
    rw [repr,folded_score _ _ _ _ _ away]
    simp only [repr] at choose1 choose2 ⊢
    have af := nn g.a first; have bf := nn g.e first
    have al := nn last g.a; have bl := nn last g.e
    have hx := sym g.a last; have hy := sym g.e last
    simp only [reduced,contracted,if_pos rfl,if_neg lastAway]
    (repeat' split) <;> first | omega | (exfalso; exact (show ¬True by assumption) trivial)

structure Witness (w : Weights) (vs : List Nat) (g : Guess) where
  outside : List Nat
  perm : (g.block ++ outside).Perm vs
  active : (g.a::outside).Perm (g.labels vs)
  size : 2 ≤ outside.length
  disjoint : (g.a::outside).Nodup
  present : ∀ i ∈ [g.a,g.b,g.c,g.d,g.e,g.left,g.right], i ∈ vs
  heavy : 4*cycleCost w (exact w vs).val ≤ (vs.length:Int)*g.insideBill w
  preserved : cycleCost w (exact w vs).val = g.insideBill w + cycleCost (g.reduced w) (g.a::outside)

/-- One of the seven-city guesses agrees with a heaviest four-edge window of
an optimal tour and with both of its outside neighbors. -/
theorem witness (w : Weights) (sym : ∀ i j,w i j = w j i) (vs : List Nat)
    (distinct : vs.Nodup) (large : 7 ≤ vs.length) : ∃ g, Nonempty (Witness w vs g) := by
  let t := exact w vs
  have len : t.val.length=vs.length := t.property.length_eq
  obtain ⟨a,b,c,d,e,out,ordered,score,bound⟩ := OrdinaryHeavyWindow.heavy w t.val (by omega)
  have joined := ordered.trans t.property
  have l := joined.length_eq
  simp only [List.length_cons] at l
  obtain ⟨r,mid,lft,rfl⟩ := splitEnds out (by omega)
  let g : Guess := ⟨a,b,c,d,e,lft,r⟩
  let rest := r::(mid++[lft])
  have pm : (g.block++rest).Perm vs := joined
  have nd := pm.symm.nodup distinct
  obtain ⟨_,ndRest,cross⟩ := List.pairwise_append.mp nd
  have away (v) (mem : v ∈ rest) : v ∉ g.block :=
    fun h => cross v h v mem rfl
  have active : (a::rest).Perm (g.labels vs) := by
    apply List.Perm.cons
    have eq := pm.filter (fun v => !(g.block.contains v))
    rw [List.filter_append,List.filter_eq_nil_iff.mpr (by simp),
      List.filter_eq_self.mpr (by simpa using away)] at eq
    simpa using eq
  have no (v) (mem : v ∈ rest) : v ≠ a := fun h => away v mem (by simp [g,block,h])
  have diff : r ≠ lft := by
    intro eq; have no := (List.nodup_cons.mp ndRest).1; apply no; simp [eq]
  refine ⟨g,⟨⟨rest,pm,active,?_,List.nodup_cons.mpr ⟨fun h => no a h rfl,ndRest⟩,?_,?_,?_⟩⟩⟩
  · dsimp [rest]; simp
  · intro i hi
    apply pm.mem_iff.mp
    simp only [g,block,rest,List.mem_cons,List.mem_nil_iff,false_or,List.mem_append,List.mem_singleton] at hi ⊢
    tauto
  · rw [←len]; exact bound
  · change cycleCost w t.val = g.insideBill w + cycleCost (g.reduced w) (g.a::r::(mid++[lft]))
    rw [←score,folded_score w g _ _ _ no]
    change cycleCost w (g.block++r::(mid++[lft])) = _
    rw [full_score]
    have la := no lft (by simp [rest])
    have ra := no r (by simp [rest])
    simp [reduced,contracted,g,diff,la,ra,sym a lft,Int.add_assoc]

/-- The opposite orientation preserves both units charged on the contracted
edges in this seven-city example. -/
example :
    let g : Guess := ⟨0,1,2,3,4,5,6⟩
    let edges : List (Nat × Nat) := [(0,1),(1,2),(2,3),(3,4),(4,6),(5,6),(0,5)]
    let w : Weights := fun i j => if (min i j,max i j) ∈ edges then 1 else 0
    let t := g.restore w [0,5,6]
    t = [4,3,2,1,0,5,6] ∧ cycleCost w t = 7 ∧ cycleCost (g.reduced w) [0,5,6] = 3 := by decide

end OrdinaryWindowContract
#print axioms OrdinaryWindowContract.restore_spec
#print axioms OrdinaryWindowContract.witness
