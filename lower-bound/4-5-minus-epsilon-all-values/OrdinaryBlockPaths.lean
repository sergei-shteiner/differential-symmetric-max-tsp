import TourAlgorithm
import Mathlib.Tactic.Positivity
import Mathlib.Data.List.Permutation

/-! A tour induces a path forest in every proper block. On nonnegative
weights its contribution is bounded by the best open ordering of that
block. This gives both a tour and an additive optimality certificate when
edges between blocks are cheap. -/
namespace OrdinaryBlockPaths
open TourAlgorithm PathSplice

def tailPay (w : Weights) (a : Nat) : List Nat → Int
  | [] => 0
  | b :: bs => w a b + tailPay w b bs

def pathPay (w : Weights) : List Nat → Int
  | [] => 0
  | a :: xs => tailPay w a xs

def localBest (w : Weights) (b : List Nat) : Tour b :=
  ⟨best (pathPay w) b (b.permutations), by
    rcases List.mem_cons.mp (best_spec (pathPay w) b _).1 with e | e
    · rw [e]
    · exact List.mem_permutations.mp e⟩

theorem maximal (w : Weights) {b t : List Nat} (perm : t.Perm b) :
    pathPay w t ≤ pathPay w (localBest w b).val :=
  (best_spec (pathPay w) b _).2 t (List.mem_cons_of_mem _ (List.mem_permutations.mpr perm))

def mask (w : Weights) (b : List Nat) : Weights :=
  fun i j => if i ∈ b ∧ j ∈ b then w i j else 0

private theorem prefix_mono (w : Weights) (nn : ∀ i j, 0 ≤ w i j) (i : Nat) (xs : List Nat) :
    pathPay w xs ≤ pathPay w (i::xs) := by
  cases xs with
  | nil => exact le_rfl
  | cons j ys => change tailPay w j ys ≤ w i j + tailPay w j ys; have := nn i j; omega

private theorem filter_path (w : Weights) (nn : ∀ i j, 0 ≤ w i j) (b : List Nat) (xs : List Nat) :
    pathPay (mask w b) xs ≤ pathPay w (xs.filter (· ∈ b)) := by
  induction xs with
  | nil => exact le_rfl
  | cons i xs ih =>
    cases xs with
    | nil => by_cases hi : i ∈ b <;> simp [hi,pathPay,tailPay]
    | cons j js =>
      change mask w b i j + pathPay (mask w b) (j::js) ≤ _
      by_cases hi : i ∈ b
      · by_cases hj : j ∈ b
        · simp only [mask,hi,hj,and_self,if_true,decide_True,List.filter_cons_of_pos] at ih ⊢
          exact add_le_add_left ih _
        · have pref := prefix_mono w nn i ((j::js).filter (· ∈ b))
          simpa [hi,hj,mask] using (ih.trans pref)
      · simpa [hi,mask] using ih

private theorem walk_ends (w : Weights) (z : Nat) (zero : ∀ i, w i z = 0)
    (a : Nat) (xs : List Nat) : walk w a xs z = tailPay w a xs := by
  induction xs generalizing a with
  | nil => exact zero a
  | cons j js ih => rw [walk,tailPay,ih]

theorem block_ceiling (w : Weights) (nn : ∀ i j, 0 ≤ w i j)
    (vs b t : List Nat) (distinct : vs.Nodup) (bt : b.Nodup) (sub : b ⊆ vs)
    (proper : ∃ z ∈ vs, z ∉ b) (tour : t.Perm vs) :
    cycleCost (mask w b) t ≤ pathPay w (localBest w b).val := by
  obtain ⟨z,hz,out⟩ := proper
  obtain ⟨xs,ys,rfl⟩ := List.append_of_mem (tour.mem_iff.mpr hz)
  rw [TourBridge.rotate_cost]
  let r := (z::ys) ++ xs
  have perm : r.Perm vs := List.perm_append_comm.trans tour
  have filtered : (r.filter (· ∈ b)).Perm b := by
    apply (List.perm_ext_iff_of_nodup ((perm.nodup_iff.mpr distinct).filter _) bt).mpr
    intro a
    simp only [List.mem_filter,decide_eq_true_eq]
    exact ⟨And.right,fun h => ⟨perm.mem_iff.mpr (sub h),h⟩⟩
  have eq : cycleCost (mask w b) r = pathPay (mask w b) r :=
    walk_ends (mask w b) z (fun _ => by simp [mask,out]) z (ys++xs)
  exact eq.le.trans ((filter_path w nn b r).trans (maximal w filtered))

def assembled (w : Weights) (bs : List (List Nat)) := bs.flatMap (fun b => (localBest w b).val)
def credit (w : Weights) (bs : List (List Nat)) := total (fun b => pathPay w (localBest w b).val) bs

theorem spans (w : Weights) (bs : List (List Nat)) : (assembled w bs).Perm bs.flatten := by
  induction bs with
  | nil => exact .nil
  | cons b bs ih => exact (localBest w b).property.append ih

theorem path_append (w : Weights) (nn : ∀ i j, 0 ≤ w i j) (xs ys : List Nat) :
    pathPay w xs + pathPay w ys ≤ pathPay w (xs ++ ys) := by
  induction xs with
  | nil => simp [pathPay]
  | cons i xs ih =>
    cases xs with
    | nil => simpa [pathPay,tailPay] using prefix_mono w nn i ys
    | cons j js =>
      change w i j + pathPay w (j::js) + pathPay w ys ≤ w i j + pathPay w ((j::js)++ys)
      omega

theorem close_path (w : Weights) (nn : ∀ i j, 0 ≤ w i j) (t : List Nat) :
    pathPay w t ≤ cycleCost w t := by
  have aux (a z : Nat) (xs : List Nat) : tailPay w a xs ≤ walk w a xs z := by
    induction xs generalizing a with
    | nil => exact nn a z
    | cons b bs ih => exact add_le_add_left (ih b) _
  cases t with
  | nil => exact le_rfl
  | cons i xs => exact aux i i xs

theorem earns (w : Weights) (nn : ∀ i j, 0 ≤ w i j) (bs : List (List Nat)) :
    credit w bs ≤ cycleCost w (assembled w bs) := by
  apply le_trans _ (close_path w nn _)
  induction bs with
  | nil => exact le_rfl
  | cons b bs ih =>
    exact (add_le_add_left ih _).trans (path_append w nn _ _)

/-- The nonnegative part of an internal arc after charging its source a
fixed allowance. Source allowances may differ even for symmetric inputs. -/
def residual (w : Weights) (d : Nat → Int) : Weights := fun i j => max 0 (w i j - d i)

def allowance (w : Weights) (vs : List Nat) (bs : List (List Nat)) (i : Nat) : Int :=
  (vs.map (fun j => if bs.any (fun b => decide (i ∈ b ∧ j ∈ b)) then 0 else w i j)).foldr max 0

private theorem peak (f : Nat → Int) (xs : List Nat) :
    0 ≤ (xs.map f).foldr max 0 ∧ ∀ j ∈ xs, f j ≤ (xs.map f).foldr max 0 := by
  induction xs with
  | nil => simp
  | cons i xs ih =>
    simp only [List.map_cons,List.foldr_cons]
    refine ⟨ih.1.trans (le_max_right ..),?_⟩
    intro j h
    rcases List.mem_cons.mp h with rfl | hj
    · exact le_max_left ..
    · exact (ih.2 _ hj).trans (le_max_right ..)

private theorem add_cycle (f g : Weights) (t : List Nat) :
    cycleCost (fun i j => f i j + g i j) t = cycleCost f t + cycleCost g t := by
  have aux (a z : Nat) (xs : List Nat) :
      walk (fun i j => f i j + g i j) a xs z = walk f a xs z + walk g a xs z := by
    induction xs generalizing a with
    | nil => rfl
    | cons j js ih => simp only [walk,ih]; omega
  cases t with
  | nil => rfl
  | cons i xs => exact aux i i xs

private theorem source_cycle (d : Nat → Int) (t : List Nat) :
    cycleCost (fun i _ => d i) t = total d t := by
  have aux (a z : Nat) (xs : List Nat) : walk (fun i _ => d i) a xs z = d a + total d xs := by
    induction xs generalizing a with
    | nil => simp [total,walk]
    | cons j js ih => simp only [walk,ih,total]
  cases t with
  | nil => rfl
  | cons i xs => exact aux i i xs

private theorem restriction_sum (w : Weights) (bs : List (List Nat)) (t : List Nat) :
    cycleCost (fun i j => total (fun b => mask w b i j) bs) t =
      total (fun b => cycleCost (mask w b) t) bs := by
  induction bs with
  | nil =>
    have z : total (fun _ => 0) t = 0 := by induction t with
      | nil => rfl
      | cons i xs ih => simp [total,ih]
    exact (source_cycle (fun _ => 0) t).trans z
  | cons b bs ih =>
    exact (add_cycle (mask w b) (fun i j => total (fun c => mask w c i j) bs) t).trans
      (congrArg (cycleCost (mask w b) t + ·) ih)

private theorem masks_nonneg (w : Weights) (nn : ∀ i j, 0 ≤ w i j) (bs : List (List Nat)) (i j : Nat) :
    0 ≤ total (fun b => mask w b i j) bs := by
  induction bs with
  | nil => exact le_rfl
  | cons b bs ih => exact add_nonneg (by change 0 ≤ mask w b i j; unfold mask; split <;> first | apply nn | exact le_rfl) ih

/-- Per-city departure allowances plus the best open ordering of residual
arc prices inside each block. This number can be evaluated on the input. -/
def upper (w : Weights) (vs : List Nat) (bs : List (List Nat)) : Int :=
  let d := allowance w vs bs
  total d vs + credit (residual w d) bs

/-- Any valid source allowance may be used, for example zero when all
positive arcs of the instance are internal to the proposed blocks. -/
theorem ceiling_with (w : Weights) (vs : List Nat) (bs : List (List Nat)) (distinct : vs.Nodup)
    (blocks : ∀ b ∈ bs, b.Nodup ∧ b ⊆ vs ∧ ∃ z ∈ vs, z ∉ b)
    (d : Nat → Int) (cross : ∀ i ∈ vs, ∀ j ∈ vs, (¬ ∃ b ∈ bs, i ∈ b ∧ j ∈ b) → w i j ≤ d i)
    (t : List Nat) (tour : t.Perm vs) :
    cycleCost w t ≤ total d vs + credit (residual w d) bs := by
  let h := residual w d
  let z : Weights := fun i j => d i + total (fun b => mask h b i j) bs
  have hn (i j : Nat) : 0 ≤ h i j := le_max_left ..
  have bound (i j : Nat) (hi : i ∈ vs) (hj : j ∈ vs) : w i j ≤ z i j := by
    change w i j ≤ d i + total (fun b => mask h b i j) bs
    by_cases hits : ∃ b ∈ bs, i ∈ b ∧ j ∈ b
    · obtain ⟨b,hb,ib,jb⟩ := hits
      obtain ⟨l,r,eq⟩ := List.append_of_mem hb
      rw [eq,total_append]
      change _ ≤ d i + (total _ l + (mask h b i j + total _ r))
      rw [show mask h b i j = h i j by simp [mask,ib,jb]]
      have := masks_nonneg h hn l i j
      have := masks_nonneg h hn r i j
      have residual_arc : w i j - d i ≤ h i j := le_max_right ..
      omega
    · have top := cross i hi j hj hits
      have := masks_nonneg h hn bs i j
      omega
  have mono (a q : Nat) (xs : List Nat) (ha : a ∈ vs) (hq : q ∈ vs) (sub : xs ⊆ vs) :
      walk w a xs q ≤ walk z a xs q := by
    induction xs generalizing a with
    | nil => exact bound a q ha hq
    | cons j js ih => exact add_le_add (bound a j ha (sub (by simp))) (ih j (sub (by simp)) (fun _ hj => sub (by simp [hj])))
  have cert : cycleCost w t ≤ cycleCost z t := by
    cases t with
    | nil => exact le_rfl
    | cons i xs => exact mono _ _ _ (tour.mem_iff.mp (by simp)) (tour.mem_iff.mp (by simp)) (fun _ hx => tour.mem_iff.mp (by simp [hx]))
  have rowBound : total (fun b => cycleCost (mask h b) t) bs ≤ credit h bs := by
    have aux (ds : List (List Nat)) (ok : ∀ b ∈ ds, b ∈ bs) :
        total (fun b => cycleCost (mask h b) t) ds ≤ credit h ds := by
      induction ds with
      | nil => exact le_rfl
      | cons b ds ih =>
        have here := blocks b (ok b (by simp))
        exact add_le_add (block_ceiling h hn vs b t distinct here.1 here.2.1 here.2.2 tour)
          (ih (fun c hc => ok c (by simp [hc])))
    exact aux bs (fun _ hc => hc)
  have eq := add_cycle (fun i _ => d i) (fun i j => total (fun b => mask h b i j) bs) t
  change cycleCost z t = _ at eq
  rw [source_cycle,total_perm d tour,restriction_sum] at eq
  change _ ≤ total d vs + credit h bs
  omega

theorem tour_le (w : Weights) (vs : List Nat) (bs : List (List Nat)) (distinct : vs.Nodup)
    (blocks : ∀ b ∈ bs, b.Nodup ∧ b ⊆ vs ∧ ∃ z ∈ vs, z ∉ b)
    (t : List Nat) (tour : t.Perm vs) : cycleCost w t ≤ upper w vs bs := by
  apply ceiling_with w vs bs distinct blocks _ _ t tour
  intro i _ j hj hits
  let f := fun j => if bs.any (fun b => decide (i ∈ b ∧ j ∈ b)) then 0 else w i j
  have q : f j ≤ allowance w vs bs i := (peak f vs).2 j hj
  rwa [show f j = w i j by simp [f,hits]] at q

/-- Each ordering is enumerated only inside one block. For a partition
with zero inter-block prices the assembled tour is globally optimal. -/
theorem exact_on_blocks (w : Weights) (nn : ∀ i j, 0 ≤ w i j)
    (vs : List Nat) (bs : List (List Nat)) (distinct : vs.Nodup)
    (blocks : ∀ b ∈ bs, b.Nodup ∧ b ⊆ vs ∧ ∃ z ∈ vs, z ∉ b)
    (partition : bs.flatten.Perm vs)
    (cross : ∀ i ∈ vs, ∀ j ∈ vs, (¬ ∃ b ∈ bs, i ∈ b ∧ j ∈ b) → w i j ≤ 0) :
    (assembled w bs).Perm vs ∧ cycleCost w (assembled w bs) = cycleCost w (exact w vs).val := by
  have pt := (spans w bs).trans partition
  refine ⟨pt,le_antisymm (exact_max w vs ⟨_,pt⟩) ?_⟩
  have bound := ceiling_with w vs bs distinct blocks _ cross _ (exact w vs).property
  have erased : residual w (fun _ => 0) = w := by
    funext i j; simp [residual,max_eq_right (nn i j)]
  have sum0 : total (fun _ => 0) vs = 0 := by
    clear bound partition blocks cross pt distinct
    induction vs with
    | nil => rfl
    | cons i xs ih => simp [total,ih]
  rw [erased,sum0,zero_add] at bound
  exact bound.trans (earns w nn bs)

end OrdinaryBlockPaths
#print axioms OrdinaryBlockPaths.block_ceiling
#print axioms OrdinaryBlockPaths.spans
#print axioms OrdinaryBlockPaths.earns

#print axioms OrdinaryBlockPaths.tour_le
#print axioms OrdinaryBlockPaths.exact_on_blocks
