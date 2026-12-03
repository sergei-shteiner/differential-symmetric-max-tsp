import Solver

/-! Any nonnegative matrix with a zero-price directed factor survives the
implemented centering, up to doubling. Spacing the original cities among
zero-price dummy cities realizes any nonnegative matrix on an induced subset. -/
namespace CenteredQueryPadding

open CenterFactor CenterOptimal CenterDistances FourFifthsSolver PathSplice TourAlgorithm

private theorem sum_nonneg {V : Type} (xs : List V) (f : V → Int)
    (nn : ∀ i ∈ xs, 0 ≤ f i) : 0 ≤ CenterFactor.total xs f := by
  induction xs with
  | nil => exact Int.le_refl _
  | cons i xs ih => exact Int.add_nonneg (nn i (by simp)) (ih (fun j hj => nn j (by simp [hj])))

private theorem entry_le {V : Type} (xs : List V) (f : V → Int)
    (nn : ∀ i ∈ xs, 0 ≤ f i) (j : V) (hj : j ∈ xs) : f j ≤ CenterFactor.total xs f := by
  induction xs with
  | nil => simp at hj
  | cons i xs ih =>
    have tail (k) (hk : k ∈ xs) := nn k (by simp [hk])
    change f j ≤ f i + CenterFactor.total xs f
    rcases List.mem_cons.mp hj with h | h
    · subst j; have := sum_nonneg xs f tail; omega
    · have := ih tail h; have := nn i (by simp); omega

private theorem total_zero {V : Type} (xs : List V) : CenterFactor.total xs (fun _ => 0) = 0 := by
  induction xs with
  | nil => rfl
  | cons _ xs ih => simpa [CenterFactor.total] using ih

private theorem zero_distances {V : Type} (vs : List V) (arc : V → V → Bool)
    (w : V → V → Int) (nn : ∀ i j, arc i j = true → 0 ≤ w i j) (k : Nat) :
    distances vs arc w k = fun _ => 0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [distances,ih]
    funext u
    clear ih
    induction vs with
    | nil => rfl
    | cons v vs inner =>
      change (if arc u v then min (w u v + 0) (relax vs arc w (fun _ => 0) u)
               else relax vs arc w (fun _ => 0) u) = 0
      cases h : arc u v with
      | false => simp [h,inner]
      | true => simp [h,inner,Int.min_def]; have := nn u v h; omega

/-- All residual arcs of the minimizing factor have nonnegative cost when
a feasible factor of price zero exists. Bellman--Ford then returns zero at
each of its vertices, whichever minimizing factor the implementation chose. -/
theorem center_zero {n d : Nat} (hd : d < n) (w : Fin n → Fin n → Int)
    (nn : ∀ i j, 0 ≤ w i j) (z : Fin n → Fin n → Int)
    (feasible : Factor (vertices n) d z) (free : objective (vertices n) w z = 0) (i : Fin n) :
    (CenterAlgorithm.center n d (vertices n) vertex_mem w).1 i = 0 := by
  let vs := vertices n
  let y := CenterAlgorithm.optimalFactor n d vs vertex_mem w
  obtain ⟨fy,oy⟩ := CenterAlgorithm.optimalFactor_correct n d hd vs (vertices_nodup n) vertex_mem w
  have bound : objective vs w y ≤ 0 := free ▸ oy z feasible
  have nnterm (a b : Fin n) : 0 ≤ w a b * y a b := by
    have unit := fy.unit a (vertex_mem a) b (vertex_mem b)
    change y a b = 0 ∨ y a b = 1 at unit
    exact Int.mul_nonneg (nn a b) (by omega)
  have weight_zero (a b : Fin n) (sel : y a b = 1) : w a b = 0 := by
    have part := entry_le vs (fun j => w a j * y a j) (fun j _ => nnterm a j) b (vertex_mem b)
    have whole := entry_le vs (fun v => CenterFactor.total vs (fun j => w v j * y v j))
      (fun v _ => sum_nonneg vs _ (fun j _ => nnterm v j)) a (vertex_mem a)
    change CenterFactor.total vs (fun j => w a j * y a j) ≤ objective vs w y at whole
    change w a b * y a b ≤ _ at part
    rw [sel,Int.mul_one] at part
    have := nn a b
    omega
  have nonneg (a b : Node (Fin n)) (yes : arc y a b = true) : 0 ≤ edgePrice w a b := by
    cases a with
    | inl a =>
      cases b with
      | inl b => cases yes
      | inr b => exact nn a b
    | inr a =>
      cases b with
      | inr b => cases yes
      | inl b =>
        have take := (of_decide_eq_true yes : b ≠ a ∧ y b a = 1)
        change 0 ≤ -w b a
        simp [weight_zero b a take.2]
  rw [CenterAlgorithm.price_as_distance]
  rw [zero_distances _ (arc y) (edgePrice w) nonneg]
  rfl

/-- Original city i is stored at (d+1)*i; all other labels have only zero edges. -/
def pad (d : Nat) (w : Weights) : Weights := fun i j =>
  if (d+1) ∣ i ∧ (d+1) ∣ j then w (i/(d+1)) (j/(d+1)) else 0

private theorem seed_zero {m d : Nat} (w : Weights)
    (i j : Fin ((d+1)*m)) : pad d w i j * CenterComplete.seedMatrix ((d+1)*m) d i j = 0 := by
  by_cases both : d+1 ∣ i.val ∧ d+1 ∣ j.val
  · have noHit (k : Nat) (hk : k ∈ List.range d) :
        CenterComplete.shift ((d+1)*m) i.val (k+1) ≠ j.val := by
      intro bad
      have hk' := List.mem_range.mp hk
      have divn := Nat.dvd_mul_right (d+1) m
      have divsum : d+1 ∣ i.val+(k+1) := by
        unfold CenterComplete.shift at bad
        split at bad
        · rw [bad]; exact both.2
        · have e : i.val + (k+1) = j.val + (d+1)*m := by omega
          rw [e]; exact Nat.dvd_add both.2 divn
      have divk := (Nat.dvd_add_iff_right both.1).mpr divsum
      have := Nat.le_of_dvd (show 0 < k+1 by omega) divk
      omega
    have seed : CenterComplete.seedMatrix ((d+1)*m) d i j = 0 := by
      unfold CenterComplete.seedMatrix
      rw [CenterFactor.total_eq _ _ (fun _ => 0) (fun k hk => if_neg (noHit k hk)),total_zero]
    simp [seed]
  · simp [pad,both]

/-- At every padded order, the actual clipped oracle input agrees with
twice the padded matrix, including all of its arbitrary original prices. -/
theorem padded_query (m d : Nat) (hd : d < (d+1)*m) (w : Weights)
    (nn : ∀ i j, 0 ≤ w i j) :
    TourAlgorithm.clip (residual (pad d w) (cappedCenter ((d+1)*m) d (pad d w))) = double (pad d w) := by
  let n := (d+1)*m
  let W := pad d w
  let vs := vertices n
  have nonneg (i j : Nat) : 0 ≤ W i j := by dsimp [W,pad]; split; exact nn _ _; omega
  have free : objective vs (fun (i j : Fin n) => W i j) (CenterComplete.seedMatrix n d) = 0 := by
    unfold objective
    rw [CenterFactor.total_eq _ _ (fun _ => 0) (fun i _ => ?_),total_zero]
    rw [CenterFactor.total_eq _ _ (fun _ => 0) (fun j _ => seed_zero w i j),total_zero]
  have zero (i : Fin n) : (cappedCenter n d W).potential i = 0 :=
    center_zero hd _ (fun a b => nonneg a b) _ (CenterComplete.seed_factor _ _ hd vs (vertices_nodup _) vertex_mem) free i
  have ext (i : Nat) : extend (cappedCenter n d W).potential i = 0 := by
    unfold extend; split; exact zero _; rfl
  funext i j
  change max 0 (double W i j - extend (cappedCenter n d W).potential i -
    extend (cappedCenter n d W).potential j) = double W i j
  rw [ext,ext]
  have := nonneg i j
  dsimp [double]; omega

theorem original_prices (m d : Nat) (hd : d < (d+1)*m) (w : Weights) (nn : ∀ i j, 0 ≤ w i j)
    (i j : Fin m) :
    TourAlgorithm.clip (residual (pad d w) (cappedCenter ((d+1)*m) d (pad d w)))
      ((d+1)*i.val) ((d+1)*j.val) = 2*w i j := by
  rw [padded_query m d hd w nn]
  simp [double,pad,Nat.mul_div_cancel_left,Nat.dvd_mul_right]

end CenteredQueryPadding
#print axioms CenteredQueryPadding.center_zero
#print axioms CenteredQueryPadding.padded_query
#print axioms CenteredQueryPadding.original_prices
