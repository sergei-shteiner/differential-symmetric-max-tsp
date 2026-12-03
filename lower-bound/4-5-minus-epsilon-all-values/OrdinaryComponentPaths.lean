import OrdinaryParity
import Mathlib.Data.List.Permutation

/-! An ordinary tour bound from exact Hamiltonian paths on proper parts of
the city set. An arbitrary number of parts can be used. -/
namespace OrdinaryComponentPaths
open TourAlgorithm PathSplice
abbrev Parts := List (List Nat)
abbrev Proper (vs : List Nat) (bs : Parts) := ∀ U∈bs, ∃z∈vs,z∉U

def entry (w : Weights) (last : Option Nat) (v : Nat) : Int :=
  match last with
  | none => 0
  | some a => w a v

def extendPath (w : Weights) (last : Option Nat) : List Nat → Int
  | [] => 0
  | v::xs => entry w last v + extendPath w (some v) xs

def pathScore (w : Weights) (xs : List Nat) := extendPath w none xs

/-- Only permutations of this block are enumerated. -/
def longest (w : Weights) (U : List Nat) := best (pathScore w) U U.permutations

theorem longest_spec (w : Weights) (U : List Nat) :
    (longest w U).Perm U ∧ ∀xs,xs.Perm U → pathScore w xs ≤ pathScore w (longest w U) := by
  obtain ⟨pick,score⟩ := best_spec (pathScore w) U U.permutations
  refine ⟨?_,fun xs h => score xs (List.mem_cons_of_mem _ (List.mem_permutations.mpr h))⟩
  rcases List.mem_cons.mp pick with a|b
  · rw [show longest w U=U from a]
  · exact List.mem_permutations.mp b

def tour (w : Weights) (bs : Parts) := bs.flatMap (longest w)

theorem tour_perm (w : Weights) (bs : Parts) : (tour w bs).Perm bs.flatten := by
  induction bs with
  | nil => exact .nil
  | cons U bs ih => exact (longest_spec w U).1.append ih

def within (U : List Nat) (w : Weights) (a b : Nat) : Int :=
  if a∈U ∧ b∈U then w a b else 0

private theorem extend_filtered (U : List Nat) (w : Weights) (nn : ∀u v, 0≤w u v)
    (z : Nat) (out : z∉U) (xs : List Nat) (a : Nat) (last : Option Nat)
    (kept : a∈U → last=some a) :
    walk (within U w) a xs z ≤ extendPath w last (xs.filter fun v => decide (v∈U)) := by
  induction xs generalizing a last with
  | nil => simp [walk,within,out,extendPath]
  | cons v xs ih =>
    by_cases vin : v∈U
    · have step := ih v (some v) (fun _ => rfl)
      have bound : within U w a v ≤ entry w last v := by
        by_cases ain : a∈U
        · simp [within,ain,vin,kept ain,entry]
        · cases last <;> simp [within,ain,entry,nn]
      simpa [walk,List.filter_cons,vin,extendPath] using Int.add_le_add bound step
    · have step := ih v last (fun vm => False.elim (vin vm))
      simpa [walk,within,vin] using step

theorem one_block (w : Weights) (nn : ∀ u v, 0≤w u v) (U xs : List Nat) (nd : xs.Nodup)
    (no : U.Nodup) (sub : ∀u∈U,u∈xs) (proper : ∃z∈xs,z∉U) :
    cycleCost (within U w) xs ≤ pathScore w (longest w U) := by
  obtain ⟨z,zs,out⟩ := proper
  obtain ⟨rot,score⟩ := OrdinaryParity.around_spec z xs zs
  let ys := OrdinaryParity.around z xs
  have ysn := (List.nodup_cons.mp (rot.symm.nodup nd)).2
  have good : (ys.filter (fun v => decide (v∈U))).Perm U := by
    refine (List.perm_ext_iff_of_nodup (ysn.filter _) no).mpr ?_
    intro x
    simp only [List.mem_filter,decide_eq_true_eq,and_iff_right_iff_imp]
    intro xu
    have := rot.mem_iff.mpr (sub x xu)
    exact (List.mem_cons.mp this).resolve_left (by rintro rfl; exact out xu)
  have cut := extend_filtered U w nn z out ys z none (fun m => False.elim (out m))
  rw [←score (within U w)]
  exact cut.trans ((longest_spec w U).2 _ good)

def internalPrices (bs : Parts) (w : Weights) (a b : Nat) :=
  total (fun U => within U w a b) bs

def pathTotal (w : Weights) (bs : Parts) := total (fun U => pathScore w (longest w U)) bs

private theorem add_walk (w z : Weights) (a b : Nat) (xs : List Nat) :
    walk (fun u v => w u v + z u v) a xs b = walk w a xs b + walk z a xs b := by
  induction xs generalizing a with
  | nil => rfl
  | cons v vs ih => simp only [walk,ih]; omega

private theorem zero_walk (a b : Nat) (xs : List Nat) : walk (fun _ _ => 0) a xs b=0 := by
  induction xs generalizing a with
  | nil => rfl
  | cons v vs ih => simp [walk,ih]

private theorem sum_within (w : Weights) (bs : Parts) (xs : List Nat) :
    cycleCost (internalPrices bs w) xs = total (fun U => cycleCost (within U w) xs) bs := by
  induction bs with
  | nil => cases xs with
           | nil => rfl
           | cons a xs => exact zero_walk a a xs
  | cons U bs ih =>
    change cycleCost (fun u v => within U w u v+internalPrices bs w u v) xs =
      cycleCost (within U w) xs + _
    rw [←ih]
    cases xs with
    | nil => rfl
    | cons a xs => exact add_walk _ _ a a xs

/-- The potential comparator applies to every tour, including tours that
visit the same part in arbitrarily many separated segments. -/
theorem internal_bound (w : Weights) (nn : ∀ u v, 0≤w u v) (bs : Parts) (xs : List Nat)
    (partition : bs.flatten.Perm xs) (nd : xs.Nodup) (proper : Proper xs bs) :
    cycleCost (internalPrices bs w) xs ≤ pathTotal w bs := by
  have nodups := List.nodup_flatten.mp (partition.symm.nodup nd)
  have each (U) (hu : U∈bs) := one_block w nn U xs nd (nodups.1 U hu) (fun u h => partition.mem_iff.mp
    (List.mem_flatten.mpr ⟨U,hu,h⟩)) (proper U hu)
  rw [sum_within]
  unfold pathTotal
  have compare (f g : List Nat → Int) (us : Parts) (h : ∀U∈us,f U ≤ g U) : total f us ≤ total g us := by
    induction us with
    | nil => rfl
    | cons U us ih => exact Int.add_le_add (h U (by simp)) (ih (fun V hv => h V (by simp [hv])))
  exact compare _ _ bs each

end OrdinaryComponentPaths
#print axioms OrdinaryComponentPaths.tour_perm
#print axioms OrdinaryComponentPaths.one_block
#print axioms OrdinaryComponentPaths.internal_bound
