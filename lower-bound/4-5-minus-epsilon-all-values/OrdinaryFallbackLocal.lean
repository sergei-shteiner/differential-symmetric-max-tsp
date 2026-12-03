import OrdinaryFactorCompletion
import OrdinaryFactorPortComparison
import OrdinaryFactorLocalSearch
import OrdinaryFallbackApproximate
import OrdinaryMatchingRounding

/-! From bounded local exchanges to a factor optimized within OPT/10000 in
original prices. The optional exact branch covers a fixed number of cities.
On the other branch, rounded profits are bounded by a fixed multiple of n. -/
namespace OrdinaryFallbackLocal
set_option maxRecDepth 600
set_option maxHeartbeats 1500000
attribute [local irreducible] OrdinaryFactorLocalSearch.solve OrdinaryFactorCompletion.completeTwo OrdinaryFactorCompletion.completeOne
open TourAlgorithm PathSplice OrdinaryColors OrdinaryInitialOptimization OrdinaryDual OrdinaryFactor
open OrdinaryFactorLocalSearch OrdinaryFallbackApproximate OrdinaryTransferFactors
open OrdinaryFactorCompletion (completeOne completeTwo)
open OrdinaryMatchingRounding (maximum precision)
open private decoded_valid decoded_cap from OrdinaryFactorCompletion
open private rounded from TransferCycleClasses
open private edge_error from OrdinaryMatchingRounding
open private cost from OrdinaryInitialOptimizationFactor

abbrev radius : Nat := 1000000

def roundedEdge (w : Weights) (e : EdgeId n) : Nat :=
  precision n * OrdinaryMatchingRounding.entry n w (label e).1 (label e).2 / maximum n w

private theorem rounded_bound (w : Weights) (e : EdgeId n) : roundedEdge w e ≤ precision n :=
  Int.ofNat_le.mp (OrdinaryMatchingRounding.bounded n w (label e).1 (label e).2).2

/-- The factor backend returns a full factor using original prices to decide
which edge, if any, to lose when completing the partial degree-two factor. -/
def backend (n k : Nat) (w : Weights) : Finset (EdgeId n) :=
  if n<radius then reference n k w
  else
    let a := (solve radius k (roundedEdge (n:=n) w)).1
    if k=1 then completeOne a else completeTwo w a

/-- The factor approximation proof may use any program that reaches local
optimality on the rounded prices. Ties between exchanges may be broken freely. -/
abbrev PartialSearch := (n cap : Nat) → (EdgeId n → Nat) → EdgeSet n

def SearchCorrect (search : PartialSearch) : Prop :=
  ∀ n k (u : EdgeId n → Nat), (∀ e, u e ≤ precision n) →
    Partial k (search n k u) ∧ LocallyOptimal radius k u (search n k u)

def withSearch (search : PartialSearch) (n k : Nat) (w : Weights) : Finset (EdgeId n) :=
  if n<radius then reference n k w
  else let a := search n k (roundedEdge w)
       if k=1 then completeOne a else completeTwo w a

/-- The bounded-exchange comparison needed for the search. -/
def ExchangeBound : Prop := ∀ n k (u : EdgeId n → Nat) (a f : EdgeSet n),
  (k=1 ∨ k=2) → Partial k a → LocallyOptimal radius k u a →
  Feasible (complete n) (fun _ => k) f → radius * profit u f ≤ (radius+1)*profit u a

private theorem partial_size {n : Nat} {x : EdgeSet n} (h : Partial 2 x) : x.card ≤ n := by
  have twice : (∑v : Fin n,∑e∈x,degreeAt (complete n) v e) = 2*x.card := by
    rw [Finset.sum_comm]
    simp [degreeAt,Finset.sum_add_distrib,Nat.mul_comm]
  have cap := Finset.sum_le_sum (s:=Finset.univ) (fun (v : Fin n) _ => h v)
  rw [twice] at cap
  simp at cap
  omega

private theorem integer_value (w : Weights) (x : Finset (EdgeId n)) :
    edgeWeight w (edgeList x) = ∑e∈x, w (label e).1 (label e).2 := by
  have h := cost x w
  simp only [OrdinaryInitialOptimization.price] at h
  exact_mod_cast h

private theorem factor_error (w : Weights) (nn : ∀i j,0≤w i j) (x : EdgeSet n)
    (cap : Partial 2 x) :
    (maximum n w:Int)*profit (roundedEdge w) x ≤ (precision n:Int)*edgeWeight w (edgeList x) ∧
    (precision n:Int)*edgeWeight w (edgeList x) ≤ (maximum n w:Int)*profit (roundedEdge w) x + (n:Int)*maximum n w := by
  let d : Int := maximum n w
  let s : Int := precision n
  have each (e : EdgeId n) :
      d*(roundedEdge w e : Int) ≤ s*w (label e).1 (label e).2 ∧
      s*w (label e).1 (label e).2 ≤ d*(roundedEdge w e : Int)+d := by
    apply edge_error n w nn
    exact ⟨((complete n).left e).isLt, ((complete n).right e).isLt, Nat.ne_of_lt e.property⟩
  have lo := Finset.sum_le_sum (s:=x) (fun e _ => (each e).1)
  have hi := Finset.sum_le_sum (s:=x) (fun e _ => (each e).2)
  rw [integer_value]
  simp only [←Finset.mul_sum, Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul] at lo hi
  have num := mul_le_mul_of_nonneg_right (show (x.card:Int) ≤ n by exact_mod_cast partial_size cap) (show 0≤d by dsimp [d]; positivity)
  simp only [profit,Nat.cast_sum]
  exact ⟨lo, by change s*_ ≤ d*_ + (n:Int)*d; omega⟩

/-- Even a partial degree-two factor costs at most 3/2 of the longest tour:
open each cycle at its cheapest edge and connect the resulting paths. -/
private theorem partial_bound {n : Nat} (w : Weights) (sym : ∀i j,w i j=w j i)
    (nn : ∀i j,0≤w i j) (x : EdgeSet n) (cap : Partial 2 x) :
    2*edgeWeight w (edgeList x) ≤ 3*optimum n w := by
  let c := OrdinaryDegreeTwoDecode.decode n (edgeList x)
  have valid (e) (he : e ∈ edgeList x) := decoded_valid x he
  obtain ⟨span,per,long⟩ := OrdinaryDegreeTwoDecode.decode_spec n _ (unique_list x) valid (fun v => by
    rw [OrdinaryDegreeTwoDecode.row_eq _ (fun e he => (valid e he).1)]; exact decoded_cap x cap v)
  obtain ⟨perm,weight⟩ := rounded w sym nn 3 (by decide) c long
  let t : Tour (List.range n) := ⟨_,perm.trans span⟩
  have dominates := exact_max w (List.range n) t
  have eq := total_perm (fun e : Edge => w e.1 e.2) per
  change edgeWeight w (TransferCycleClasses.edges c) = edgeWeight w (edgeList x) at eq
  change 2*edgeWeight w (TransferCycleClasses.edges c) ≤ 3*cycleCost w t.val at weight
  rw [eq] at weight
  change cycleCost w t.val ≤ optimum n w at dominates
  omega

private theorem account (n d H A B Y QA QY : Int) (large : 1000000≤n)
    (dp : 0≤d) (dH : d≤H) (cap : 2*A≤3*H)
    (lo : d*QA ≤ (1000000*n)*A) (hi : (1000000*n)*Y ≤ d*QY + n*d)
    (ex : 1000000*QY ≤ 1000001*QA) (finish : (n-3)*A ≤ (n-2)*B) :
    Y ≤ B + H / 10000 := by
  have exchange := mul_le_mul_of_nonneg_left ex dp
  have common : n*(1000000*Y) ≤ n*(1000001*A+d) := by nlinarith only [lo,hi,exchange]
  have error := (mul_le_mul_left (show 0<n by omega)).mp common
  by_cases improves : B ≤ A
  · have c := mul_le_mul_of_nonneg_right (show 500000≤n-2 by omega) (sub_nonneg.mpr improves)
    have b : 500000*(A-B)≤A := by nlinarith only [c,finish]
    omega
  · omega

/-- Using the exchange ratio, all queried degree factors satisfy the
original-price additive contract. -/
theorem approximateWith (search : PartialSearch) (hs : SearchCorrect search)
    (exchange : ExchangeBound) : ApproxFactors (withSearch search) := by
  intro n k w size even hk sym nn
  by_cases small : n<radius
  · have available : ∃ x,Feasible (complete n) (fun _ => k) x := by
      rcases hk with rfl|rfl
      · exact matching_feasible n even
      · exact cover_feasible n size
    obtain ⟨feas,bound⟩ := reference_correct n k w available
    simp only [withSearch,if_pos small]
    have dH := OrdinaryMatchingRounding.maximum_le_optimum n w nn
    change (maximum n w:Int) ≤ optimum n w at dH
    refine ⟨feas,fun f hf => ?_⟩
    have zero := Int.ofNat_zero_le (maximum n w)
    have h := bound f hf
    omega
  · have large : 1000000≤n := Nat.le_of_not_gt small
    simp only [withSearch,if_neg small]
    let u : EdgeId n → Nat := roundedEdge w
    let a := search n k u
    obtain ⟨partialA,localA⟩ := hs n k u (rounded_bound w)
    have cap : Partial 2 a := fun v => (partialA v).trans (by omega)
    have result :
        Feasible (complete n) (fun _ => k) (if k=1 then completeOne a else completeTwo w a) ∧
        ((n:Int)-3)*edgeWeight w (edgeList a) ≤ ((n:Int)-2)*edgeWeight w (edgeList (if k=1 then completeOne a else completeTwo w a)) := by
      rcases hk with rfl|rfl
      · simp only [if_true]
        obtain ⟨feas,ge⟩ := OrdinaryFactorCompletion.completeOne_spec even w sym nn a partialA
        have nonneg : 0 ≤ edgeWeight w (edgeList a) := by
          rw [integer_value]; exact Finset.sum_nonneg (fun _ _ => nn _ _)
        have prod := mul_le_mul_of_nonneg_left ge (show (0:Int) ≤ n-2 by omega)
        exact ⟨feas,by linarith only [prod,nonneg]⟩
      · simpa only [reduceCtorEq,if_false] using OrdinaryFactorCompletion.completeTwo_spec (by omega) w sym nn a partialA
    refine ⟨result.1,fun f hf => ?_⟩
    have cf : Partial 2 f := fun v => (hf v).le.trans (show k≤2 by omega)
    have bound := exchange n k u a f hk partialA localA hf
    have ex : 1000000*(profit u f:Int) ≤ 1000001*(profit u a:Int) := by exact_mod_cast bound
    have lo := (factor_error w nn a cap).1
    have hi := (factor_error w nn f cf).2
    simp only [precision,Nat.cast_mul,Nat.cast_ofNat] at lo hi
    exact account n (maximum n w) (optimum n w) (edgeWeight w (edgeList a))
      (edgeWeight w (edgeList (if k=1 then completeOne a else completeTwo w a)))
      (edgeWeight w (edgeList f)) (profit u a) (profit u f) (Int.ofNat_le.mpr large) (Int.ofNat_zero_le _)
      (OrdinaryMatchingRounding.maximum_le_optimum n w nn) (partial_bound w sym nn a cap) lo hi ex result.2

theorem approximate (exchange : ExchangeBound) : ApproxFactors backend := by
  apply approximateWith (fun _ k u => (solve radius k u).1) _ exchange
  intro n k u hu
  have h := solve_spec radius k u (precision n) hu
  exact ⟨h.1,h.2.1⟩

/-- The window-exchange comparison applies to the actual neighborhood
exhausted by the integer local search. -/
theorem exchange_bound : ExchangeBound := by
  intro n k u a f _ pa terminal full
  have h := OrdinaryFactorPortComparison.comparison (complete n) a f (fun _ => k)
    (fun e => (u e : ℚ)) (fun e => by positivity) pa full radius (by
      intro add drop ha hd admissible
      have gain := terminal add drop ha hd admissible
      unfold profit at gain
      exact_mod_cast gain)
  unfold profit
  exact_mod_cast h

/-- The explicit local-search backend meets the original-price bound without
assuming an optimization routine for weighted matchings. -/
theorem backend_approximate : ApproxFactors backend := approximate exchange_bound

/-- A closed differential 75.1% score theorem using local search on large
factor queries. -/
theorem seventy_five_point_one {n : Nat} (w : RationalInput.Instance n) (sym : ∀ i j,w i j = w j i) :
    RationalInput.score w (RationalInput.shortest w).val + (751/1000 : ℚ)*
      (RationalInput.score w (RationalInput.longest w).val - RationalInput.score w (RationalInput.shortest w).val) ≤
      RationalInput.score w (DifferentialMaxTSP.solveRational (1000*10000)
        (OrdinaryTransferFallback.solverAt 100 backend) w).val :=
  differential backend backend_approximate w sym

/-- The measured quantity counts the original edge subsets generated below
the fixed cutoff; above it, it counts the actual generated exchange trials.
Predicate evaluation and integer arithmetic require additional work. -/
def generated (n k : Nat) (w : Weights) : Nat :=
  if n<radius then ((labels n).sublists).length
  else (solve radius k (roundedEdge (n:=n) w)).2

private theorem small_work {a b : Nat} (c : Nat) (hab : a≤b) : 2^a ≤ 2^b+c :=
  (Nat.pow_le_pow_right (by decide : 0<2) hab).trans (Nat.le_add_right (2^b) c)

theorem generated_bound (n k : Nat) (w : Weights) :
    generated n k w ≤ 2^(radius^2) + (n^2*(1000000*n))*(n^2+1)^(2*radius+1) := by
  by_cases small : n<radius
  · rw [generated,if_pos small,List.length_sublists]
    have ex := (labels_size n).trans (Nat.pow_le_pow_left small.le 2)
    exact small_work _ ex
  · rw [generated,if_neg small]
    have h := (solve_spec radius k (roundedEdge (n:=n) w) (precision n) (rounded_bound w)).2.2
    exact h.trans (Nat.le_add_left ..)

/-- Execute one factor call, returning the selected edge set and its
candidate count. The small branch records the exact size of the powerset
without constructing a second copy, and the large branch shares one run. -/
def measured (n k : Nat) (w : Weights) : Finset (EdgeId n) × Nat :=
  if n<radius then (reference n k w,2^(labels n).length)
  else
    let run := solve radius k (roundedEdge (n:=n) w)
    (if k=1 then completeOne run.1 else completeTwo w run.1,run.2)

def trialBound (n : Nat) : Nat :=
  2^(radius^2) + (n^2*(1000000*n))*(n^2+1)^(2*radius+1)

theorem measured_spec (n k : Nat) (w : Weights) :
    (measured n k w).1 = backend n k w ∧ (measured n k w).2 = generated n k w := by
  by_cases small : n<radius <;> simp only [measured,backend,generated,small,if_true,if_false,
    List.length_sublists,and_self]

theorem measured_bound (n k : Nat) (w : Weights) : (measured n k w).2 ≤ trialBound n :=
  (measured_spec n k w).2 ▸ generated_bound n k w

end OrdinaryFallbackLocal
#print axioms OrdinaryFallbackLocal.approximate

#print axioms OrdinaryFallbackLocal.seventy_five_point_one

#print axioms OrdinaryFallbackLocal.generated_bound

#print axioms OrdinaryFallbackLocal.measured_spec
#print axioms OrdinaryFallbackLocal.measured_bound
