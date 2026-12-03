import OrdinaryTransferFallback

/-! Magnitude reduction for the ordinary query used to obtain 75.1%.
Round the whole nonnegative instance once, before solving it. This keeps
one optimum throughout and lets the inner solver optimize its factors
exactly on polynomially bounded integer weights. -/
namespace OrdinaryMatchingRounding
open TourAlgorithm PathSplice FourFifthsSolver RationalInput OrdinaryColors
open OrdinaryInitialOptimization
open private closed_strict endpoint_mem from OrdinaryInitialOptimizationFactor
open private walk_edge_score circuit_length from OrdinaryColors

/-- Diagonal and out-of-range entries are not edges of the city graph. -/
def entry (n : Nat) (w : Weights) (i j : Nat) : Nat :=
  if i<n ∧ j<n ∧ i≠j then (w i j).toNat else 0

def maximum (n : Nat) (w : Weights) : Nat :=
  (Finset.range n).sup fun i => (Finset.range n).sup fun j => entry n w i j

def precision (n : Nat) := 1000000*n

def rounded (n : Nat) (w : Weights) : Weights :=
  let d := maximum n w
  fun i j => ((precision n * entry n w i j / d : Nat) : Int)

private theorem below_maximum (n : Nat) (w : Weights) (i j : Nat) :
    entry n w i j ≤ maximum n w := by
  by_cases h : i<n ∧ j<n ∧ i≠j
  · exact (Finset.le_sup (f:=fun a => entry n w i a) (Finset.mem_range.mpr h.2.1)).trans
      (Finset.le_sup (f:=fun a => (Finset.range n).sup (entry n w a)) (Finset.mem_range.mpr h.1))
  · simp [entry,h]

theorem bounded (n : Nat) (w : Weights) (i j : Nat) :
    0 ≤ rounded n w i j ∧ rounded n w i j ≤ precision n := by
  constructor
  · exact Int.ofNat_zero_le _
  · apply Int.ofNat_le.mpr
    apply Nat.div_le_of_le_mul
    rw [Nat.mul_comm (maximum n w)]
    exact Nat.mul_le_mul_left _ (below_maximum n w i j)

theorem symmetric {n : Nat} {w : Weights} (sym : ∀u v,w u v=w v u) (i j : Nat) :
    rounded n w i j = rounded n w j i := by
  have eq : entry n w i j = entry n w j i := by
    by_cases h : i<n ∧ j<n ∧ i≠j
    · simp [entry,h,show j<n ∧ i<n ∧ j≠i from ⟨h.2.1,h.1,Ne.symm h.2.2⟩,sym i j]
    · simp [entry,h,show ¬(j<n ∧ i<n ∧ j≠i) by tauto]
  simp [rounded,eq]

private theorem walk_nn {w : Weights} (nn : ∀i j,0 ≤ w i j) (a b : Nat) (xs : List Nat) :
    0 ≤ walk w a xs b := by
  induction xs generalizing a with
  | nil => exact nn a b
  | cons x xs ih => exact add_nonneg (nn a x) (ih x)

private theorem cycle_nn {w : Weights} (nn : ∀i j,0 ≤ w i j) (xs : List Nat) :
    0 ≤ cycleCost w xs := by
  cases xs with | nil => rfl | cons a xs => exact walk_nn nn a a xs

/-- For nonnegative prices each actual edge extends to a tour of at least
its weight. This avoids paying for arbitrary diagonal entries in the scale. -/
theorem maximum_le_optimum (n : Nat) (w : Weights) (nn : ∀i j,0 ≤ w i j) :
    (maximum n w : Int) ≤ cycleCost w (exact w (List.range n)).val := by
  let opt := cycleCost w (exact w (List.range n)).val
  have pos : 0 ≤ opt := cycle_nn nn _
  suffices maximum n w ≤ opt.toNat by omega
  apply Finset.sup_le; intro i _; apply Finset.sup_le; intro j _
  by_cases h : i<n ∧ j<n ∧ i≠j
  · have pi := List.perm_cons_erase (List.mem_range.mpr h.1)
    have hj : j ∈ (List.range n).erase i := (List.mem_cons.mp (pi.mem_iff.mp (List.mem_range.mpr h.2.1))).resolve_left (Ne.symm h.2.2)
    have pj := List.perm_cons_erase hj
    let rest := ((List.range n).erase i).erase j
    have p : (i::j::rest).Perm (List.range n) := (pi.trans (pj.cons i)).symm
    have bound := exact_max w (List.range n) ⟨_,p⟩
    change w i j + walk w j rest i ≤ opt at bound
    have rest_nn := walk_nn nn j i rest
    simp only [entry,if_pos h]
    omega
  · simp [entry,h]

private theorem weighted_circuit (w : Weights) (sym : ∀i j,w i j=w j i) (xs : List Nat) :
    edgeWeight w (circuit xs) = cycleCost w xs := by
  cases xs with | nil => rfl | cons i xs => exact walk_edge_score w sym i i xs

private theorem legal_edges {n : Nat} (sz : 3≤n) (t : Tour (List.range n)) {e : Edge}
    (he : e ∈ circuit t.val) : e.1<n ∧ e.2<n ∧ e.1≠e.2 := by
  have len := t.property.length_eq.trans (List.length_range n)
  have order := closed_strict t.val (t.property.nodup_iff.mpr (List.nodup_range n)) (by omega) e he
  have found := List.count_pos_iff.mpr (endpoint_mem he).2
  have cnt := cover_incidence [t.val] e.2
  simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil,List.flatten_cons,List.flatten_nil] at cnt
  have mem : e.2 ∈ t.val := List.count_pos_iff.mp (by omega)
  have hi := List.mem_range.mp (t.property.mem_iff.mp mem)
  omega

private theorem edge_error (n : Nat) (w : Weights) (nn : ∀i j,0≤w i j) {i j : Nat}
    (h : i<n ∧ j<n ∧ i≠j) :
    (maximum n w : Int)*rounded n w i j ≤ (precision n : Int)*w i j ∧
    (precision n : Int)*w i j ≤ (maximum n w : Int)*rounded n w i j + maximum n w := by
  let a := entry n w i j
  let d := maximum n w
  let s := precision n
  have base : (a:Int) = w i j := by simp [a,entry,h,Int.toNat_of_nonneg (nn i j)]
  have lower : d * (s*a/d) ≤ s*a := by rw [Nat.mul_comm d]; apply Nat.div_mul_le_self
  have upper : s*a ≤ d*(s*a/d) + d := by
    by_cases hd : d=0
    · have ha : a≤d := below_maximum n w i j
      have az : a=0 := by omega
      simp [hd,az]
    · have lt := Nat.lt_mul_div_succ (s*a) (Nat.pos_of_ne_zero hd)
      rw [Nat.mul_succ] at lt
      exact lt.le
  rw [←base]
  change (d:Int)*((s*a/d : Nat):Int) ≤ (s:Int)*(a:Int) ∧
    (s:Int)*(a:Int) ≤ (d:Int)*((s*a/d : Nat):Int) + (d:Int)
  exact ⟨by exact_mod_cast lower,by exact_mod_cast upper⟩

/-- A tour has exactly n rounded entries, each losing less than one unit
when the scale is positive. Both inequalities also cover the zero scale. -/
theorem tour_error {n : Nat} (sz : 3≤n) (w : Weights) (sym : ∀i j,w i j=w j i)
    (nn : ∀i j,0≤w i j) (t : Tour (List.range n)) :
    (maximum n w : Int)*cycleCost (rounded n w) t.val ≤ (precision n : Int)*cycleCost w t.val ∧
    (precision n : Int)*cycleCost w t.val ≤ (maximum n w : Int)*cycleCost (rounded n w) t.val + (n:Int)*maximum n w := by
  let d : Int := maximum n w
  let s : Int := precision n
  let q := rounded n w
  have addRows (es : List Edge) (ok : ∀ e∈es, e.1<n ∧ e.2<n ∧ e.1≠e.2) :
      d*edgeWeight q es ≤ s*edgeWeight w es ∧
      s*edgeWeight w es ≤ d*edgeWeight q es + (es.length:Int)*d := by
    induction es with
    | nil => simp [edgeWeight,total]
    | cons e es ih =>
      have head := edge_error n w nn (ok e (by simp))
      have tail := ih (fun f hf => ok f (by simp [hf]))
      change d*(q e.1 e.2+edgeWeight q es) ≤ s*(w e.1 e.2+edgeWeight w es) ∧
        s*(w e.1 e.2+edgeWeight w es) ≤ d*(q e.1 e.2+edgeWeight q es)+((e::es).length:Int)*d
      change d*q e.1 e.2 ≤ s*w e.1 e.2 ∧ s*w e.1 e.2 ≤ d*q e.1 e.2+d at head
      simp only [mul_add,List.length_cons,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
      constructor <;> omega
  have H := addRows (circuit t.val) (fun _ he => legal_edges sz t he)
  rw [weighted_circuit w sym,weighted_circuit q (symmetric sym),circuit_length,
      t.property.length_eq,List.length_range] at H
  exact H

/-- The inner algorithm is only asked about nonnegative integer entries
at most one million times the number of cities. -/
def BoundedRatio (p q : Nat) (inner : Ordinary) : Prop :=
  ∀ (n : Nat) (w : Weights), 3≤n → (∀i j,w i j = w j i) →
    (∀i j,0≤w i j ∧ w i j ≤ (precision n : Int)) →
    (p:Int)*cycleCost w (exact w (List.range n)).val ≤
      (q:Int)*cycleCost w (inner (List.range n) w).val

def preRound (inner : Ordinary) : Ordinary := fun vs w => inner vs (rounded vs.length w)

private theorem accounting (n d H A R Q : Int) (n0 : 0<n) (d0 : 0≤d) (dH : d≤H)
    (costH : (1000000*n)*H ≤ d*R+n*d) (ratio : 2416*R≤3217*Q)
    (costA : d*Q ≤ (1000000*n)*A) : 187*H ≤ 249*A := by
  have br := mul_le_mul_of_nonneg_left ratio d0
  have nd := mul_le_mul_of_nonneg_left dH n0.le
  have main : (2416*999999)*(n*H) ≤ (3217*1000000)*(n*A) := by
    nlinarith only [br,nd,costH,costA]
  have nh := mul_nonneg n0.le (d0.trans dH)
  have last : n*(187*H) ≤ n*(249*A) := by nlinarith only [main,nh]
  exact (mul_le_mul_left n0).mp last

/-- Rounding preserves an ordinary ratio of 187/249, strictly above
751/1000. The comparison uses a heaviest tour for the original weights. -/
theorem ordinary (inner : Ordinary) (hr : BoundedRatio 2416 3217 inner) :
    CenteredQueryConverse.OrdinaryRatio 187 249 (preRound inner) := by
  intro n w size sym nn
  let vs := List.range n
  let q := rounded n w
  let t := exact w vs
  let u := inner vs q
  have costH := (tour_error size w sym nn t).2
  have costA := (tour_error size w sym nn u).1
  have br := hr n q size (symmetric sym) (bounded n w)
  have comp := exact_max q vs t
  have rat : 2416*cycleCost q t.val ≤ 3217*cycleCost q u.val := by
    change 2416*cycleCost q (exact q vs).val ≤ 3217*cycleCost q u.val at br
    omega
  change (precision n : Int)*cycleCost w t.val ≤ (maximum n w : Int)*cycleCost q t.val + (n:Int)*maximum n w at costH
  change (maximum n w : Int)*cycleCost q u.val ≤ (precision n : Int)*cycleCost w u.val at costA
  simp only [precision,Nat.cast_mul,Nat.cast_ofNat] at costH costA
  have result := accounting n (maximum n w) _ _ _ _ (by omega) (by positivity)
    (maximum_le_optimum n w nn) costH rat costA
  simpa only [preRound,List.length_range] using result

/-- The differential reduction needs only a bounded-price ordinary solver. -/
theorem differential (inner : Ordinary) (hr : BoundedRatio 2416 3217 inner)
    {n : Nat} (w : Instance n) (sym : ∀ i j,w i j=w j i) :
    score w (shortest w).val + (751/1000 : ℚ)*(score w (longest w).val - score w (shortest w).val) ≤
      score w (DifferentialMaxTSP.solveRational (1000*249) (preRound inner) w).val :=
  TransferAnyOrdinary.rational_transfer 751 1000 187 249 (by decide) (by decide) (by decide)
    _ (ordinary inner hr) w sym

/-- The existing exact-factor construction supplies the bounded-price premise.
Its concrete reference backend still enumerates edge subsets. -/
theorem from_factors (backend : OrdinaryTransferFactors.Backend) (ok : OrdinaryTransferFactors.Correct backend) :
    BoundedRatio 2416 3217 (OrdinaryTransferFallback.solverAt 17 backend) := by
  intro n w size sym hb
  exact OrdinaryTransferFallback.ordinary 17 (by decide) backend ok n w size sym (fun i j => (hb i j).1)

end OrdinaryMatchingRounding
#print axioms OrdinaryMatchingRounding.bounded
#print axioms OrdinaryMatchingRounding.maximum_le_optimum
#print axioms OrdinaryMatchingRounding.tour_error
#print axioms OrdinaryMatchingRounding.ordinary
#print axioms OrdinaryMatchingRounding.differential
#print axioms OrdinaryMatchingRounding.from_factors
