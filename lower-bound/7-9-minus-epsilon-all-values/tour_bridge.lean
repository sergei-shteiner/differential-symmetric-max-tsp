import DifferentialTSP
import path_splice

namespace TourBridge
open DifferentialTSP PathSplice
variable {V : Type}

theorem walk_eq (w : V → V → Int) (a d : V) (xs : List V) :
    PathSplice.walk w a xs d = DifferentialTSP.walkCost w a d xs := by
  induction xs generalizing a with
  | nil => rfl
  | cons x xs ih => simp only [walk, walkCost, ih]

theorem rotate_cost (w : V → V → Int) (xs ys : List V) :
    cycleCost w (xs ++ ys) = cycleCost w (ys ++ xs) := by
  cases xs with
  | nil => simp
  | cons a xs =>
    cases ys with
    | nil => simp
    | cons b ys =>
      change walk w a (xs ++ b :: ys) a = walk w b (ys ++ a :: xs) b
      rw [walk_split, walk_split]; omega

/-- Any unrooted cyclic output in the cut/forest development gives a
    depot-rooted Tour with exactly its original cost. -/
theorem root (w : V → V → Int) (d : V) (stops xs : List V) (h : xs.Perm (d :: stops)) :
    ∃ t : Tour stops, tourCost w d t = cycleCost w xs := by
  have hd := h.mem_iff.mpr (List.mem_cons_self d stops)
  obtain ⟨before, after, rfl⟩ := List.append_of_mem hd
  have perm := (List.perm_append_comm (l₁ := d :: after) (l₂ := before)).trans h
  let t : Tour stops := ⟨after ++ before, perm.cons_inv⟩
  refine ⟨t, ?_⟩
  rw [rotate_cost w before]
  exact (walk_eq w d d (after ++ before)).symm

theorem mean_tour (w : V → V → Int) (d b : V) (xs : List V) :
    ∃ t : Tour (xs ++ [b]), directedPairs w d b xs ≤
      ((xs.length : Int)+1) * tourCost w d t := by
  obtain ⟨ys, mem, cost⟩ := order_below_average (fun u v => -w u v) d b xs
  let t : Tour (xs ++ [b]) := ⟨ys, order_perm mem⟩
  refine ⟨t, ?_⟩
  rw [walk_neg, directedPairs_neg, Int.mul_neg, walk_eq] at cost
  change _ ≤ _ * walkCost w d d ys; omega

end TourBridge
