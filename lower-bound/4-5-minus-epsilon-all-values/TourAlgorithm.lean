import exact_branch
import tour_bridge
import transfer

/-! The exact finite branch and the signed-to-original comparison on actual cyclic
city lists. The interface of the large branch exposes the two graph constructions
separately. A clipped optimum appears only in specifications. -/
namespace TourAlgorithm
open PathSplice
abbrev Weights := Nat → Nat → Int
abbrev Tour (vs : List Nat) := { xs : List Nat // xs.Perm vs }

def exact (w : Weights) (vs : List Nat) : Tour vs :=
  let score := cycleCost w
  let choices := ExactBranch.candidates vs
  ⟨best score vs choices, by
    rcases List.mem_cons.mp (best_spec score vs choices).1 with e | e
    · rw [e]
    · exact List.isPerm_iff.mp (List.mem_filter.mp e).2⟩

theorem exact_max (w : Weights) (vs : List Nat) (t : Tour vs) :
    cycleCost w t.val ≤ cycleCost w (exact w vs).val :=
  (best_spec _ vs _).2 t.val (List.mem_cons_of_mem _ (ExactBranch.listed t.property))

def low (w : Weights) (vs : List Nat) : Tour vs := exact (fun i j => -(w i j)) vs
theorem low_min (w : Weights) (vs : List Nat) (t : Tour vs) :
    cycleCost w (low w vs).val ≤ cycleCost w t.val := by
  have h := exact_max (fun i j => -(w i j)) vs t
  change _ ≤ cycleCost (fun i j => -(w i j)) (low w vs).val at h
  simp only [cycle_neg] at h
  omega

def clip (s : Weights) : Weights := fun i j => max 0 (s i j)

private theorem walk_mono (w z : Weights) (h : ∀ i j, w i j ≤ z i j)
    (a b : Nat) (xs : List Nat) : walk w a xs b ≤ walk z a xs b := by
  induction xs generalizing a with
  | nil => exact h a b
  | cons i xs ih => exact Int.add_le_add (h a i) (ih i)

theorem cycle_mono (w z : Weights) (h : ∀ i j, w i j ≤ z i j) (xs : List Nat) :
    cycleCost w xs ≤ cycleCost z xs := by
  cases xs with
  | nil => exact Int.le_refl 0
  | cons i xs => exact walk_mono w z h i i xs

private theorem walk_zero (xs : List Nat) (a b : Nat) :
    walk (fun _ _ => 0) a xs b = 0 := by
  induction xs generalizing a with
  | nil => rfl
  | cons i xs ih => simp [walk, ih]

theorem clip_nonneg (s : Weights) (xs : List Nat) : 0 ≤ cycleCost (clip s) xs := by
  have h := cycle_mono (fun _ _ => 0) (clip s) (fun i j => Int.le_max_left ..) xs
  cases xs with
  | nil => exact h
  | cons i is => simpa [cycleCost, walk_zero] using h

/-- All closed tours lose the same vertex-potential total, including when
the undirected centering algorithm doubles the original integer charges. -/
theorem center_cost (w : Weights) (p : Nat → Int) (vs : List Nat) (t : Tour vs) :
    cycleCost (DifferentialTSP.shifted w p) t.val =
      cycleCost w t.val - 2*DifferentialTSP.vertexSum p vs := by
  obtain ⟨xs, perm⟩ := t
  have same := DifferentialTSP.vertexSum_perm p perm
  cases xs with
  | nil =>
    change 0 = 0 - 2*DifferentialTSP.vertexSum p vs
    simp [DifferentialTSP.vertexSum] at same
    omega
  | cons i is =>
    simp only [DifferentialTSP.vertexSum] at same
    change walk (DifferentialTSP.shifted w p) i is i = walk w i is i - _
    rw [TourBridge.walk_eq, TourBridge.walk_eq, DifferentialTSP.shift_walk]
    omega

/-- For a requested ratio a/b below 4/5, 35b layers suffice since
4b−5a is a positive integer. No rounding of the requested ratio is needed. -/
def layers (b : Nat) : Nat := 35*b

def capacity (b : Nat) := 16 * (layers b)^5
def cutoff (b : Nat) := layers b * (8*capacity b + 12)

theorem layer_budget (a b : Nat) (lt : 5*a < 4*b) :
    4 ≤ layers b ∧ (35*b : Int) ≤ (layers b : Int) * (4*(b : Int)-5*a) := by
  have bpos : 0 < b := by omega
  have gap : (1 : Int) ≤ 4*(b : Int)-5*a := by omega
  have h := Int.mul_le_mul_of_nonneg_left gap (by omega : 0 ≤ 35*(b : Int))
  refine ⟨by unfold layers; omega, ?_⟩
  change 35*(b : Int) ≤ (↑(35*b) : Int) * _
  rw [Int.natCast_mul]
  simpa only [Int.mul_one] using h

private theorem combine (a b L H M m A : Int) (a0 : 0 ≤ a) (ab : a ≤ b)
    (lpos : 0 < L) (hn : 0 ≤ H) (hi : M ≤ H) (lo : L*m ≤ 6*H)
    (out : (4*L-5)*H ≤ 5*L*A) (budget : 35*b ≤ L*(4*b-5*a)) :
    a*M+(b-a)*m ≤ b*A := by
  have hm := Int.mul_le_mul_of_nonneg_left hi (Int.mul_nonneg (by omega : 0 ≤ 5*L) a0)
  have hl := Int.mul_le_mul_of_nonneg_left lo (by omega : 0 ≤ 5*(b-a))
  have ho := Int.mul_le_mul_of_nonneg_left out (by omega : 0 ≤ b)
  have hb := Int.mul_le_mul_of_nonneg_right budget hn
  have pa := Int.mul_nonneg a0 hn
  have norm (x y : Int) (k : Int) : x*(y*k) = k*(x*y) := by simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
  apply Int.le_of_mul_le_mul_left (a := 5*L) (h := by omega)
  simp only [Int.add_mul, Int.sub_mul, Int.mul_add, Int.mul_sub,
    Int.mul_assoc, Int.mul_left_comm, Int.mul_comm] at hm hl ho hb pa ⊢
  simp only [norm _ _ 5, norm _ _ 4, norm _ _ 35, norm _ _ (5*6), norm _ _ 30] at hm hl ho hb ⊢
  omega

/-- The algorithm executes only one branch. Exact enumeration is confined to
orders below the target-dependent constant. -/
def solve (b : Nat) (large : (vs : List Nat) → Weights → Tour vs)
    (vs : List Nat) (w : Weights) : Tour vs :=
  if vs.length < cutoff b then exact w vs else large vs w

/-- Tour-level fixed-target composition. The short witness is existential,
while the long tour must be the one returned by the supplied procedure. -/
theorem fixed_target (a b : Nat) (strict : 5*a < 4*b)
    (large : (vs : List Nat) → Weights → Tour vs) (vs : List Nat) (w : Weights)
    (large_spec : cutoff b ≤ vs.length →
      ∃ p : Nat → Int,
        let s := DifferentialTSP.shifted w p
        let h := clip s
        let H := cycleCost h (exact h vs).val
        (∃ t : Tour vs, (layers b : Int)*cycleCost s t.val ≤ 6*H) ∧
        (4*(layers b : Int)-5)*H ≤ 5*(layers b : Int)*cycleCost s (large vs w).val) :
    (a : Int)*cycleCost w (exact w vs).val +
      ((b : Int)-a)*cycleCost w (low w vs).val ≤
      (b : Int)*cycleCost w (solve b large vs w).val := by
  have ab : (a : Int) ≤ (b : Int) := by omega
  by_cases small : vs.length < cutoff b
  · simp only [solve, if_pos small]
    have h := Int.mul_le_mul_of_nonneg_left (exact_max w vs (low w vs))
      (show 0 ≤ (b : Int)-a by omega)
    simp only [Int.sub_mul] at h ⊢
    omega
  · simp only [solve, if_neg small]
    obtain ⟨p, ⟨t, ht⟩, hout⟩ := large_spec (by omega)
    let s := DifferentialTSP.shifted w p
    let h := clip s
    let H := cycleCost h (exact h vs).val
    have nonneg : 0 ≤ H := clip_nonneg s _
    have hi : cycleCost s (exact w vs).val ≤ H :=
      Int.le_trans (cycle_mono s h (fun i j => Int.le_max_right ..) _) (exact_max h vs _)
    have budget := layer_budget a b strict
    have lpos : 0 < (layers b : Int) := by omega
    have short := low_min w vs t
    have sm : cycleCost s (low w vs).val ≤ cycleCost s t.val := by
      dsimp only [s]; rw [center_cost, center_cost]; omega
    have lo := Int.le_trans (Int.mul_le_mul_of_nonneg_left sm (by omega : 0 ≤ (layers b : Int))) ht
    have result := combine a b (layers b) H _ _ _ (by omega) ab lpos nonneg hi lo hout budget.2
    dsimp only [s] at result
    simp only [center_cost, Int.mul_sub, Int.sub_mul] at result ⊢
    omega

end TourAlgorithm

#print axioms TourAlgorithm.exact_max
#print axioms TourAlgorithm.low_min
#print axioms TourAlgorithm.cycle_mono
#print axioms TourAlgorithm.clip_nonneg
#print axioms TourAlgorithm.center_cost
#print axioms TourAlgorithm.layer_budget
#print axioms TourAlgorithm.fixed_target
