import DifferentialTSP
import path_splice

namespace ExactBranch
open DifferentialTSP
variable {V : Type}

/-- This simple bounded search is used only below a fixed size cutoff. -/
def words (alphabet : List V) : Nat → List (List V)
  | 0 => [[]]
  | k+1 => alphabet.flatMap fun x => (words alphabet k).map (x :: ·)

theorem covers (alphabet xs : List V) (h : ∀ x ∈ xs, x ∈ alphabet) :
    xs ∈ words alphabet xs.length := by
  induction xs with
  | nil => simp [words]
  | cons x xs ih =>
    apply List.mem_flatMap.mpr
    exact ⟨x, h x (by simp), List.mem_map.mpr
      ⟨xs, ih (fun y hy => h y (List.mem_cons_of_mem _ hy)), rfl⟩⟩

private theorem extensions_count (alphabet : List V) (xs : List (List V)) :
    (alphabet.flatMap (fun x => xs.map (x :: ·))).length = alphabet.length * xs.length := by
  induction alphabet with
  | nil => simp
  | cons x ys ih => simp [ih, Nat.succ_mul, Nat.add_comm]

theorem word_count (alphabet : List V) (k : Nat) :
    (words alphabet k).length = alphabet.length^k := by
  induction k with
  | zero => simp [words]
  | succ k ih => rw [words, extensions_count, ih, Nat.pow_succ, Nat.mul_comm]

variable [DecidableEq V]

def candidates (stops : List V) : List (List V) :=
  (words stops stops.length).filter (fun xs => xs.isPerm stops)

theorem listed {xs stops : List V} (p : xs.Perm stops) : xs ∈ candidates stops := by
  apply List.mem_filter.mpr
  exact ⟨p.length_eq ▸ covers stops xs (fun _ hx => p.mem_iff.mp hx), List.isPerm_iff.mpr p⟩

def exactTour (w : V → V → Int) (depot : V) (stops : List V) : Tour stops := by
  let score := walkCost w depot depot
  let order := PathSplice.best score stops (candidates stops)
  refine ⟨order, ?_⟩
  have hm := (PathSplice.best_spec score stops (candidates stops)).1
  rcases List.mem_cons.mp hm with h | h
  · exact h ▸ List.Perm.refl stops
  · exact List.isPerm_iff.mp (List.mem_filter.mp h).2

theorem maximizes (w : V → V → Int) (depot : V) {stops : List V} (t : Tour stops) :
    tourCost w depot t ≤ tourCost w depot (exactTour w depot stops) := by
  exact (PathSplice.best_spec _ stops (candidates stops)).2 t.order
    (List.mem_cons_of_mem _ (listed t.covers))

theorem guarantee77 (w : V → V → Int) (depot : V) {stops : List V} (lo hi : Tour stops) :
    77*tourCost w depot hi + 23*tourCost w depot lo ≤
      100*tourCost w depot (exactTour w depot stops) := by
  have := maximizes w depot lo
  have := maximizes w depot hi
  omega

end ExactBranch
