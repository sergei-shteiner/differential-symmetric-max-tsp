import OrdinaryTransferTours
import OrdinaryTransferInternal
import OrdinaryTransferFactors
import TransferAnyOrdinary

/-! A five-choice variant of the ordinary Hassin–Rubinstein construction
and its differential transfer. It uses three optimal degree factors. The
included reference implementation finds them by exhaustive enumeration;
the same score theorem applies to a polynomial matching backend. -/
namespace OrdinaryTransferFallback
open OrdinaryFactor OrdinaryInitialOptimization OrdinaryInitialPipeline OrdinaryColors
open TourAlgorithm PathSplice FourFifthsSolver RationalInput OrdinaryTransferFactors
open OrdinaryTransferMatchings (rows masked outside)
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
attribute [local irreducible] OrdinaryTransferTours.raw OrdinaryTransferInternal.candidateAt circuits

private def selectTour (w : Weights) (first second : List Nat) :=
  if cycleCost w first ≤ cycleCost w second then second else first

def numerator (K : Nat) := 151*(K-1)
def denominator (K : Nat) := 201*K-200

def fromEdges (K : Nat) (w : Weights) (rs : List (List Nat)) (mat ext : List Edge) :=
  selectTour w (OrdinaryTransferInternal.candidateAt K w rs) (OrdinaryTransferTours.raw w rs mat ext)

/-- Both matching comparisons and the internal-edge comparison hold on
the same tour, in particular on an optimum for the original weights. -/
theorem from_factors {n : Nat} (K : Nat) (room : 5≤K) (w : Weights) (c : First n 2) (m x : First n 1)
    (co : OptimalFirst w c) (mo : OptimalFirst w m) (xo : OptimalFirst (masked (rows c) w) x)
    (size : 3≤n) (even : n%2=0) (sym : ∀u v,w u v=w v u) (nn : ∀u v,0≤w u v)
    (t : Tour (List.range n)) :
    let rs := rows c
    let out := fromEdges K w rs (edgeList (chosen m)) (outside rs (edgeList (chosen x)))
    out.Perm (List.range n) ∧ (numerator K:Int)*cycleCost w t.val ≤ (denominator K:Int)*cycleCost w out := by
  let rs := rows c
  let f := OrdinaryTransferInternal.candidateAt K w rs
  let g := OrdinaryTransferTours.tour w c m x
  have ⟨ft,first⟩ := OrdinaryTransferInternal.at_cover_scaled K room w c co sym nn t
  change ((K:Int)-1)*cycleCost (OrdinaryComponentPaths.internalPrices rs w) t.val ≤ K*cycleCost w f at first
  have ⟨gt,second⟩ := OrdinaryTransferTours.bound w c m x sym nn
  change 100*(edgeWeight w (rs.flatMap circuit) + edgeWeight w (edgeList (chosen m))) +
    2*edgeWeight w (outside rs (edgeList (chosen x))) ≤ 200*cycleCost w g at second
  have ca := OrdinaryTransferMatchings.cover_bound w sym size c co t
  rw [OrdinaryEulerianSwap.score_cycles w sym] at ca
  have ma := OrdinaryTransferMatchings.matching_half w sym (by omega) even m mo t
  have ea := OrdinaryTransferMatchings.external_half rs (OrdinaryTransferMatchings.rows_perm c) w sym (by omega) even x xo t
  change cycleCost w t.val ≤ edgeWeight w (rs.flatMap circuit) at ca
  have trade := OrdinaryTransferInternal.scale_trade K room (cycleCost w t.val)
    (cycleCost (OrdinaryComponentPaths.internalPrices rs w) t.val) (cycleCost w f) (cycleCost w g) first (by omega)
  have np : (numerator K : Int) = 151*((K:Int)-1) := by unfold numerator; rw [Nat.cast_mul,Nat.cast_sub (by omega)]; rfl
  have dp : (denominator K : Int) = 201*(K:Int)-200 := by unfold denominator; rw [Nat.cast_sub (by omega),Nat.cast_mul]; rfl
  change (selectTour w f g).Perm (List.range n) ∧ (numerator K:Int)*cycleCost w t.val ≤ (denominator K:Int)*cycleCost w (selectTour w f g)
  rw [np,dp]
  unfold selectTour
  split
  · rename_i le; exact ⟨gt,by rwa [max_eq_right le] at trade⟩
  · rename_i gt'; exact ⟨ft,by rwa [max_eq_left (le_of_not_ge gt')] at trade⟩

def compute (K : Nat) (backend : Backend) (n : Nat) (w : Weights) : List Nat :=
  let rs := circuits (edgeList (backend n 2 w))
  let mat := edgeList (backend n 1 w)
  let ext := outside rs (edgeList (backend n 1 (masked rs w)))
  fromEdges K w rs mat ext

def evenSolver (K : Nat) (backend : Backend) (vs : List Nat) (w : Weights) : Tour vs :=
  let out := compute K backend vs.length w
  if ok : out.isPerm vs then ⟨out,List.isPerm_iff.mp ok⟩ else ⟨vs,.refl _⟩

theorem even_ratio (K : Nat) (room : 5≤K) (backend : Backend) (ok : Correct backend) : OrdinaryParity.EvenRatio (numerator K) (denominator K) (evenSolver K backend) := by
  intro n w size even sym nn
  obtain ⟨c,hc,co⟩ := realize w _ (ok n 2 w (cover_feasible n size))
  obtain ⟨m,hm,mo⟩ := realize w _ (ok n 1 w (matching_feasible n even))
  let rs := rows c
  obtain ⟨x,hx,xo⟩ := realize (masked rs w) _ (ok n 1 _ (matching_feasible n even))
  have eq : compute K backend n w = fromEdges K w rs (edgeList (chosen m)) (outside rs (edgeList (chosen x))) := by
    have row : circuits (edgeList (backend n 2 w)) = rs := hc ▸ (cyclesOf_labels c).symm
    rw [compute,row,hm,hx]
  obtain ⟨perm,ratio⟩ := from_factors K room w c m x co mo xo size even sym nn (exact w (List.range n))
  change (fromEdges K w rs _ _).Perm _ at perm
  have p : (compute K backend n w).isPerm (List.range n) := List.isPerm_iff.mpr (eq ▸ perm)
  simp only [evenSolver,List.length_range,dif_pos p]
  rw [eq]
  exact ratio

def solverAt (K : Nat) (backend : Backend) := OrdinaryParity.fromEven (evenSolver K backend)
def solver := solverAt 5

theorem ordinary (K : Nat) (room : 5≤K) (backend : Backend) (ok : Correct backend) :
    CenteredQueryConverse.OrdinaryRatio (numerator K) (denominator K) (solverAt K backend) :=
  OrdinaryParity.fromEven_ratio _ _ (by unfold numerator denominator; omega) _ (even_ratio K room backend ok)

theorem differential (K : Nat) (room : 5≤K) (backend : Backend) (ok : Correct backend)
    (a b : Nat) (lt : a*denominator K < b*numerator K) {n : Nat} (w : Instance n) (sym : ∀ i j,w i j = w j i) :
    score w (shortest w).val + (a:ℚ)/b * (score w (longest w).val - score w (shortest w).val) ≤
      score w (DifferentialMaxTSP.solveRational (b*denominator K) (solverAt K backend) w).val :=
  TransferAnyOrdinary.rational_transfer a b _ _ lt (by unfold denominator; omega)
    (by unfold numerator denominator; omega) _ (ordinary K room backend ok) w sym

/-- A fixed target below 151/201 selects a fixed local enumeration cutoff
and makes the ordinary ratio strictly larger than the differential target. -/
theorem parameter (a b : Nat) (lt : 201*a<151*b) :
    a * denominator (151*b+5) < b * numerator (151*b+5) := by
  let K := 151*b+5
  have gap : (201*a:Int)+1≤151*b := by omega
  have br := mul_le_mul_of_nonneg_right gap (show (0:Int)≤K by positivity)
  have n : (numerator K : Int) = 151*((K:Int)-1) := by unfold numerator; rw [Nat.cast_mul,Nat.cast_sub (by dsimp [K]; omega)]; rfl
  have d : (denominator K : Int) = 201*(K:Int)-200 := by unfold denominator; rw [Nat.cast_sub (by dsimp [K]; omega),Nat.cast_mul]; rfl
  change a * denominator K < b * numerator K
  apply Int.ofNat_lt.mp
  rw [Nat.cast_mul,Nat.cast_mul,n,d]
  have room : (151*b:Int)<K := by dsimp [K]; omega
  nlinarith only [br,room,show (0:Int)≤a by positivity]

theorem below_limit (backend : Backend) (ok : Correct backend) (a b : Nat) (lt : 201*a<151*b)
    {n : Nat} (w : Instance n) (sym : ∀i j,w i j=w j i) :
    let K := 151*b+5
    score w (shortest w).val + (a:ℚ)/b * (score w (longest w).val - score w (shortest w).val) ≤
      score w (DifferentialMaxTSP.solveRational (b*denominator K) (solverAt K backend) w).val :=
  differential (151*b+5) (by omega) backend ok a b (parameter a b lt) w sym

/-- The complete score statement for the finite reference implementation
has no hypothesis about matching optimality or a TSP approximation. -/
theorem reference_below_limit (a b : Nat) (lt : 201*a<151*b) {n : Nat}
    (w : Instance n) (sym : ∀i j,w i j=w j i) :
    let K := 151*b+5
    score w (shortest w).val + (a:ℚ)/b * (score w (longest w).val - score w (shortest w).val) ≤
      score w (DifferentialMaxTSP.solveRational (b*denominator K) (solverAt K reference) w).val :=
  below_limit reference reference_correct a b lt w sym

/-- A closed score theorem for a concrete executable. The reference's
factor-selection running time is exponential. -/
theorem reference_above_three_quarters {n : Nat} (w : Instance n) (sym : ∀ i j, w i j = w j i) :
    score w (shortest w).val + (7501/10000 : ℚ)*(score w (longest w).val - score w (shortest w).val) ≤
      score w (DifferentialMaxTSP.solveRational (10000*805) (solver reference) w).val :=
  differential 5 (by decide) reference reference_correct 7501 10000 (by decide) w sym

/-- At cutoff 17 the ordinary ratio is 2416/3217, enough to transfer
exactly 751/1000 on arbitrary signed rational input. -/
theorem reference_seventy_five_point_one {n : Nat} (w : Instance n) (sym : ∀i j,w i j=w j i) :
    score w (shortest w).val + (751/1000 : ℚ)*(score w (longest w).val-score w (shortest w).val) ≤
      score w (DifferentialMaxTSP.solveRational (1000*3217) (solverAt 17 reference) w).val :=
  differential 17 (by decide) reference reference_correct 751 1000 (by decide) w sym

end OrdinaryTransferFallback
#print axioms OrdinaryTransferFallback.from_factors
#print axioms OrdinaryTransferFallback.even_ratio
#print axioms OrdinaryTransferFallback.ordinary
#print axioms OrdinaryTransferFallback.differential
#print axioms OrdinaryTransferFallback.parameter
#print axioms OrdinaryTransferFallback.below_limit
#print axioms OrdinaryTransferFallback.reference_below_limit
#print axioms OrdinaryTransferFallback.reference_above_three_quarters
#print axioms OrdinaryTransferFallback.reference_seventy_five_point_one
