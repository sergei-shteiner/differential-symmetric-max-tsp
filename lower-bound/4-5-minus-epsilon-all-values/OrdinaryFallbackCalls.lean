import OrdinaryTransferFallback
import Mathlib.Tactic.Ring

/-! The exact number of degree-factor queries in the differential solver.
An instrumented evaluation materializes the three factor answers on each
even trial and all odd-trial tours before choosing the best one. -/

namespace OrdinaryFallbackCalls
open OrdinaryFactor OrdinaryInitialOptimization OrdinaryInitialPipeline OrdinaryColors
open TourAlgorithm PathSplice FourFifthsSolver RationalInput OrdinaryTransferFactors
open OrdinaryTransferMatchings (masked outside)
open OrdinaryTransferFallback (fromEdges)
open private choices attempt odd from OrdinaryParity

/-- Issue one call at the interface where a factor implementation is plugged in. -/
def query (b : Backend) (n k : Nat) (w : Weights) : Finset (EdgeId n) × Nat :=
  (b n k w, 1)

def checked (vs out : List Nat) : Tour vs :=
  if ok : out.isPerm vs then ⟨out, List.isPerm_iff.mp ok⟩ else ⟨vs, .refl _⟩

def even (K : Nat) (b : Backend) (vs : List Nat) (w : Weights) : Tour vs × Nat :=
  let n := vs.length
  let c := query b n 2 w
  let rs := circuits (edgeList c.1)
  let m := query b n 1 w
  let x := query b n 1 (masked rs w)
  let out := fromEdges K w rs (edgeList m.1) (outside rs (edgeList x.1))
  (checked vs out, c.2+m.2+x.2)

theorem even_spec (K : Nat) (b : Backend) (vs : List Nat) (w : Weights) :
    even K b vs w = (OrdinaryTransferFallback.evenSolver K b vs w, 3) := by rfl

/-- Evaluate each list entry once, retaining its answer while adding the costs. -/
def gather {α β : Type} (f : α → β × Nat) : List α → List β × Nat
  | [] => ([], 0)
  | x :: xs =>
    let p := f x
    let tail := gather f xs
    (p.1 :: tail.1, p.2 + tail.2)

theorem gather_spec {α β : Type} (f : α → β × Nat) (g : α → β) (c : Nat)
    (same : ∀ a, f a = (g a,c)) (xs : List α) :
    gather f xs = (xs.map g, xs.length*c) := by
  induction xs with
  | nil => simp [gather]
  | cons x xs ih => simp [gather, same, ih, Nat.add_mul, Nat.add_comm]

/-- Collect the even tours for each ordered triple of guesses. -/
def guesses (K : Nat) (b : Backend) (w : Weights) (n : Nat) : List (List Nat) × Nat :=
  let ids := List.range n
  let atGuess := fun h l r =>
    let t := even K b ids (OrdinaryParity.contracted w n h l r)
    (OrdinaryParity.expanded w n h t.1.val,t.2)
  let atH := fun h =>
    let g := gather (fun l => gather (atGuess h l) ids) ids
    (g.1.flatten,g.2)
  let outer := gather atH ids
  (outer.1.flatten,outer.2)

theorem guesses_spec (K : Nat) (b : Backend) (w : Weights) (n : Nat) :
    guesses K b w n = (choices (OrdinaryTransferFallback.evenSolver K b) w n, 3*n^3) := by
  let oracle := OrdinaryTransferFallback.evenSolver K b
  let ids := List.range n
  let f := attempt oracle w n
  let a := fun h l r =>
    let t := even K b ids (OrdinaryParity.contracted w n h l r)
    (OrdinaryParity.expanded w n h t.1.val,t.2)
  have one (h l r) : a h l r = (f h l r,3) := rfl
  have two (h l) : gather (a h l) ids = (ids.map (f h l), n*3) := by
    simpa [ids] using gather_spec _ _ 3 (one h l) ids
  have three (h) : gather (fun l => gather (a h l) ids) ids =
      (ids.map (fun l => ids.map (f h l)), n*(n*3)) := by
    simpa [ids] using gather_spec _ _ (n*3) (two h) ids
  let g := fun h =>
    let middle := gather (fun l => gather (a h l) ids) ids
    (middle.1.flatten,middle.2)
  have level (h) : g h = (ids.flatMap (fun l => ids.map (f h l)),n*(n*3)) := by
    simp [g, three, List.flatMap_def]
  have last := gather_spec _ _ (n*(n*3)) level ids
  change ((gather g ids).1.flatten,(gather g ids).2) = _
  rw [last]
  change ((ids.map _).flatten, ids.length*(n*(n*3))) = _
  simp only [choices, ids, List.length_range, List.flatMap_def, f, oracle]
  congr 1
  ring

def callCount (n : Nat) :=
  if n%2=0 then 3 else if n<5 then 0 else 3*(n-1)^3

def ordinary (K : Nat) (b : Backend) (vs : List Nat) (w : Weights) : Tour vs × Nat :=
  if vs.length%2=0 then even K b vs w
  else if vs.length<5 then (exact w vs,0)
  else
    let g := guesses K b w (vs.length-1)
    let out := best (cycleCost w) (List.range (vs.length-1+1)) g.1
    (checked vs out,g.2)

theorem ordinary_spec (K : Nat) (b : Backend) (vs : List Nat) (w : Weights) :
    ordinary K b vs w = (OrdinaryTransferFallback.solverAt K b vs w,callCount vs.length) := by
  by_cases e : vs.length%2=0
  · simp [ordinary, OrdinaryTransferFallback.solverAt, OrdinaryParity.fromEven, callCount, e, even_spec]
  · by_cases s : vs.length<5
    · simp [ordinary, OrdinaryTransferFallback.solverAt, OrdinaryParity.fromEven, callCount, e, s]
    · simp [ordinary, OrdinaryTransferFallback.solverAt, OrdinaryParity.fromEven, callCount,
        e, s, guesses_spec, checked, odd]


open TransferComplexity

/-- The transfer's small exact search uses no degree-factor queries. For a
large input it calls the measured ordinary solver once, then repairs its tour. -/
def execute {n : Nat} (K : Nat) (b : Backend) : Plan n → Tour (List.range n) × Nat
  | .exactBranch w =>
    ((evaluate (OrdinaryTransferFallback.solverAt K b) (.exactBranch w)).answer, 0)
  | .askOrdinary s =>
    let vs := List.range n
    let t := ordinary K b vs (clip s)
    let pair := SignedTourRepair.measuredRepair s t.1.val
    let result : Tour vs :=
      if h : pair.1.isPerm vs then ⟨pair.1,List.isPerm_iff.mp h⟩ else t.1
    (result,t.2)

private theorem execute_spec {n : Nat} (K : Nat) (b : Backend) (p : Plan n) :
    execute K b p =
      ((evaluate (OrdinaryTransferFallback.solverAt K b) p).answer,
        match p with | .exactBranch _ => 0 | .askOrdinary _ => callCount n) := by
  cases p with
  | exactBranch w => rfl
  | askOrdinary s => simp only [execute, ordinary_spec, List.length_range, evaluate]

def full {n : Nat} (precision K : Nat) (b : Backend) (w : Instance n) :=
  execute K b (plan precision n (integerEdge w (denominator w)))

theorem full_spec {n : Nat} (precision K : Nat) (b : Backend) (w : Instance n) :
    full precision K b w =
      (DifferentialMaxTSP.solveRational precision (OrdinaryTransferFallback.solverAt K b) w,
        if n < cutoff precision then 0 else callCount n) := by
  unfold full
  rw [execute_spec, evaluation_returns]
  unfold DifferentialMaxTSP.solveRational
  congr 1
  by_cases h : n < cutoff precision <;> simp [plan, h]

theorem callCount_polynomial (n : Nat) : callCount n ≤ 3*(n+1)^3 := by
  unfold callCount
  split
  · have h : 1 ≤ (n+1)^3 := Nat.one_le_pow _ _ (by omega)
    omega
  · split
    · omega
    · exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)

/-- The closed 75.1% score and polynomial number of factor queries hold on
the very same execution. This does not price the work inside each query. -/
theorem reference_score_and_calls {n : Nat} (w : Instance n) (sym : ∀ i j, w i j = w j i) :
    let out := full (1000*3217) 17 reference w
    score w (shortest w).val + (751/1000 : ℚ)*(score w (longest w).val-score w (shortest w).val)
      ≤ score w out.1.val ∧ out.2 ≤ 3*(n+1)^3 := by
  dsimp only
  rw [full_spec]
  refine ⟨OrdinaryTransferFallback.reference_seventy_five_point_one w sym,?_⟩
  simp only
  split
  · exact Nat.zero_le _
  · exact callCount_polynomial n

end OrdinaryFallbackCalls
#print axioms OrdinaryFallbackCalls.even_spec
#print axioms OrdinaryFallbackCalls.gather_spec
#print axioms OrdinaryFallbackCalls.guesses_spec
#print axioms OrdinaryFallbackCalls.ordinary_spec
#print axioms OrdinaryFallbackCalls.full_spec
#print axioms OrdinaryFallbackCalls.callCount_polynomial
#print axioms OrdinaryFallbackCalls.reference_score_and_calls
