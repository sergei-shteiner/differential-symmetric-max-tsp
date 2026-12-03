import OrdinaryColors
import Mathlib.Data.List.Rotate
import Mathlib.Algebra.BigOperators.Group.List

/-! Four consecutive edges of some rotation of any tour carry at least
four times its mean edge price. The rotations serve only as witnesses. -/
namespace OrdinaryHeavyWindow
open PathSplice TourAlgorithm
private def edges (w : Weights) (xs : List Nat) := List.zipWith w xs (xs.rotate 1)
private def first (w : Weights) (xs : List Nat) := ((edges w xs).head?).getD 0
private def bill (w : Weights) (xs : List Nat) := first w xs + first w (xs.rotate 1) +
  first w (xs.rotate 2) + first w (xs.rotate 3)

private theorem edge_sum (w : Weights) (xs : List Nat) :
    (edges w xs).sum = cycleCost w xs := by
  have aux (a b : Nat) (ys : List Nat) : (List.zipWith w (a::ys) (ys++[b])).sum = walk w a ys b := by
    induction ys generalizing a with
    | nil => simp [walk]
    | cons h t ih => simpa [walk] using congrArg (w a h + ·) (ih h)
  cases xs with
  | nil => rfl
  | cons a xs =>
    change (List.zipWith w (a::xs) ((a::xs).rotate (0+1))).sum = walk w a xs a
    rw [List.rotate_cons_succ,List.rotate_zero]
    exact aux a a xs

private theorem edge_rotate (w : Weights) (xs : List Nat) (k : Nat) :
    edges w (xs.rotate k) = (edges w xs).rotate k := by
  simp only [edges,List.zipWith_rotate_distrib _ _ _ _ (List.length_rotate _ _).symm,
    List.rotate_rotate,Nat.add_comm k 1]

private theorem first_sum (w : Weights) (xs : List Nat) (ne : xs ≠ []) (k : Nat) :
    ((xs.cyclicPermutations.map fun s => first w (s.rotate k))).sum = cycleCost w xs := by
  have len : (edges w xs).length = xs.length := by simp [edges]
  have equal : (xs.cyclicPermutations.map fun s => first w (s.rotate k)) = (edges w xs).rotate k := by
    apply List.ext_getElem
    · simp [List.length_cyclicPermutations_of_ne_nil xs ne,len]
    · intro i hi hj
      simp only [List.getElem_map,List.getElem_cyclicPermutations,first]
      rw [List.rotate_rotate,Nat.add_comm i k,←List.rotate_rotate,edge_rotate]
      have h := List.head?_rotate (l:=edges w (xs.rotate k)) (n:=i) (by
        rw [edge_rotate,List.length_rotate]; simpa using hj)
      rw [h,edge_rotate,List.getElem?_eq_getElem hj]; rfl
  rw [equal,(List.rotate_perm (edges w xs) k).sum_eq,edge_sum]

private theorem four_sum (w : Weights) (xs : List Nat) (ne : xs ≠ []) :
    total (bill w) xs.cyclicPermutations = 4*cycleCost w xs := by
  have h0 := first_sum w xs ne 0
  simp only [List.rotate_zero] at h0
  have h1 := first_sum w xs ne 1
  have h2 := first_sum w xs ne 2
  have h3 := first_sum w xs ne 3
  have total_map_sum (ss : List (List Nat)) : total (bill w) ss = (ss.map (bill w)).sum := by
    induction ss with
    | nil => rfl
    | cons h t ih => simp [total,ih]
  rw [total_map_sum]
  have sums (ss : List (List Nat)) : (ss.map (bill w)).sum =
      (ss.map (first w)).sum + (ss.map fun x => first w (x.rotate 1)).sum +
      (ss.map fun x => first w (x.rotate 2)).sum + (ss.map fun x => first w (x.rotate 3)).sum := by
    induction ss with
    | nil => rfl
    | cons h t ih =>
      simp only [List.map_cons,List.sum_cons,ih]
      unfold bill
      omega
  rw [sums,h0,h1,h2,h3]
  omega

private theorem head_edge (w : Weights) (a b : Nat) (xs : List Nat) :
    first w (a::b::xs) = w a b := by
  simp [first,edges,List.zipWith_rotate_one]

theorem heavy (w : Weights) (xs : List Nat) (size : 5 ≤ xs.length) :
    ∃ a b c d e tail, (a::b::c::d::e::tail).Perm xs ∧
      cycleCost w (a::b::c::d::e::tail) = cycleCost w xs ∧
      4*cycleCost w xs ≤ (xs.length : Int)*(w a b + w b c + w c d + w d e) := by
  let ps := xs.cyclicPermutations
  let s := selectBest (bill w) [] ps
  have nonempty : xs ≠ [] := by rintro rfl; simp at size
  obtain ⟨mem,mean⟩ := select_spec (bill w) [] ps (List.cyclicPermutations_ne_nil _)
  change s ∈ xs.cyclicPermutations at mem
  obtain ⟨i,repr⟩ := List.mem_iff_get.mp mem
  rw [List.get_cyclicPermutations] at repr
  have perm : s.Perm xs := repr ▸ xs.rotate_perm i
  have sum : cycleCost w s = cycleCost w xs := by
    rw [←repr,←edge_sum,edge_rotate,(List.rotate_perm _ _).sum_eq,edge_sum]
  change total (bill w) xs.cyclicPermutations ≤ (xs.cyclicPermutations.length : Int)*bill w s at mean
  rw [four_sum w xs nonempty,List.length_cyclicPermutations_of_ne_nil xs nonempty] at mean
  have len := perm.length_eq
  generalize hs : s = out at perm sum mean len
  rcases out with _|⟨a,_|⟨b,_|⟨c,_|⟨d,_|⟨e,tail⟩⟩⟩⟩⟩ <;> simp only [List.length_cons,List.length_nil] at len <;> try omega
  refine ⟨a,b,c,d,e,tail,perm,sum,?_⟩
  have hb : bill w (a::b::c::d::e::tail) = w a b + w b c + w c d + w d e := by
    change first w _ + first w ((a::b::c::d::e::tail).rotate (0+1)) +
      first w ((a::b::c::d::e::tail).rotate ((0+1)+1)) +
      first w ((a::b::c::d::e::tail).rotate (((0+1)+1)+1)) = _
    simp only [List.rotate_cons_succ,List.rotate_zero,List.cons_append,head_edge]
  rwa [hb] at mean
end OrdinaryHeavyWindow
#print axioms OrdinaryHeavyWindow.heavy
