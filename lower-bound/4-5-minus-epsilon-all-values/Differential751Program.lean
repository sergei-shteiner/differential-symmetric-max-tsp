import CenterResidualGrids
import OrdinaryRepairLocality
import OrdinaryFiniteOracle

/-! Composition of the exact small branch and the signed-to-ordinary
branch at 751/1000. The backend supplies one metered ordinary tour at a
large input; its contract names the exact finite algorithm and the budget
at the physical word width of the clipped matrix. -/
namespace Differential751Program
open OrdinaryTourBitWork (Matrix weights Fits)
open OrdinaryRationalExactWork (Input Represents payload)
open TourAlgorithm (Tour Weights capacity cutoff)
open RationalInput (Instance score shortest longest integerEdge denominator)
open FourFifthsSolver (residual cappedCenter)
open CenterResidualGrids (wordBound)
open OrdinaryFiniteOracle (ordinary normal)

def parameter : Nat := 1000*10000

abbrev Backend := (n : Nat) → Matrix → Tour (List.range n) × Nat

def Correct (backend : Backend) (P : Nat → Nat → Nat) : Prop :=
  ∀ n, cutoff parameter≤n → ∀ (m : Matrix) B, Fits m n B →
    (∀ i j,weights m i j=weights m j i) → (∀ i j,0≤weights m i j) →
    (backend n m).1=ordinary (List.range n) (weights m) ∧ (backend n m).2≤P n B

private def below : Nat → Nat → Bool × Nat
  | _,0 => (false,1)
  | 0,_+1 => (true,2)
  | a+1,b+1 => let t := below a b; (t.1,t.2+3)

private theorem below_spec (n k : Nat) :
    (below n k).1=decide (n<k) ∧ (below n k).2≤3*n+2 := by
  induction n generalizing k with
  | zero => cases k <;> simp [below]
  | succ a ih =>
    cases k with
    | zero => simp [below]
    | succ k => simp only [below,ih k, Nat.succ_lt_succ_iff,true_and]; have := (ih k).2; omega

/-- Cutoff and capacity are fixed constants of the fixed target. All
run-dependent operations, including the comparison to the cutoff and the
permutation fallback in the large branch, are charged. -/
def runAt (parameter : Nat) (backend : Backend) {n : Nat} (data : Input n) : List Nat × Nat :=
  let check := below n (cutoff parameter)
  if check.1 then
    let tour := OrdinaryRationalExactWork.exact data
    (tour.1,check.2+tour.2+2)
  else
    let grid := CenterResidualGrids.program data (capacity parameter)
    let o := backend n grid.1.clipped
    let r := OrdinaryRepairBitWork.guarded grid.1.signed o.1
    (r.1.val,check.2+grid.2+o.2+r.2+4)

def budgetAt (parameter : Nat) (P : Nat → Nat → Nat) (n U : Nat) :=
  let B := wordBound n U+2
  (3*n+2) + OrdinaryRationalExactWork.exactBudget (cutoff parameter) U +
    CenterResidualGrids.budget n (capacity parameter) U + P n B + OrdinaryRepairBitWork.guardBudget n B+4

/-- The precision used by the independent 75.1% construction. -/
def program (backend : Backend) {n : Nat} (data : Input n) : List Nat × Nat :=
  runAt parameter backend data

def budget (P : Nat → Nat → Nat) (n U : Nat) := budgetAt parameter P n U

theorem program_spec (backend : Backend) (P : Nat → Nat → Nat) (correct : Correct backend P)
    {n : Nat} (data : Input n) (w : Instance n) (valid : Represents data w) (sym : ∀ i j,w i j=w j i) :
    (program backend data).1=(DifferentialMaxTSP.solveRational parameter ordinary w).val ∧
    (program backend data).2≤budget P n (payload data) := by
  obtain ⟨de,dc⟩ := below_spec n (cutoff parameter)
  by_cases small : n<cutoff parameter
  · have ⟨eq,c⟩ := OrdinaryRationalExactWork.exact_result data w valid parameter ordinary small
    simp only [program,runAt,de,decide_eq_true small,if_true]
    exact ⟨eq,by dsimp only [budget,budgetAt]; omega⟩
  have large := Nat.le_of_not_gt small
  have degree : capacity parameter<n := lt_of_lt_of_le (by norm_num [parameter,cutoff,capacity,TourAlgorithm.layers]) large
  let z := integerEdge w (denominator w)
  let d := capacity parameter
  let s := residual z (cappedCenter n d z)
  let g := CenterResidualGrids.program data d
  let B := wordBound n (payload data)+2
  obtain ⟨fitR,fitC,signed,clipped,_,gc⟩ := CenterResidualGrids.program_spec data w valid d degree
  have cm : weights g.1.clipped=normal n (TourAlgorithm.clip s) := funext fun i => funext (clipped i)
  have sw : ∀ i j,s i j=s j i := by
    intro i j
    have eq := RationalInput.symmetry w sym (denominator w) i j
    change z i j=z j i at eq
    simp only [s,residual,DifferentialTSP.shifted,FourFifthsSolver.double,eq]
    omega
  have symC : ∀ i j,weights g.1.clipped i j=weights g.1.clipped j i := by
    rw [cm]; apply OrdinaryFiniteOracle.symmetric; intro i j
    exact congrArg (max 0) (sw i j)
  have nnC : ∀ i j,0≤weights g.1.clipped i j := by
    rw [cm]; exact OrdinaryFiniteOracle.nonnegative n _ (fun i j => le_max_left ..)
  let tour := (backend n g.1.clipped).1
  obtain ⟨ce,cc⟩ := correct n large g.1.clipped B fitC symC nnC
  have oe : tour=ordinary (List.range n) (TourAlgorithm.clip s) := by
    rw [cm] at ce; refine ce.trans ?_
    simp only [ordinary,List.length_range,OrdinaryFiniteOracle.idempotent]
  obtain ⟨re,rc⟩ := OrdinaryRepairLocality.guarded_result g.1.signed fitR s tour
    (fun i hi j hj => (signed i j).trans (if_pos ⟨hi,hj⟩))
  have production := TransferComplexity.evaluation_returns parameter n z ordinary
  rw [TransferComplexity.plan,if_neg small] at production
  have out : (OrdinaryRepairBitWork.guarded g.1.signed tour).1.val =
      (DifferentialMaxTSP.solveRational parameter ordinary w).val := by
    rw [re,oe]
    exact congrArg Subtype.val production
  simp only [program,runAt,de,decide_eq_false small,Bool.false_eq_true,if_false]
  refine ⟨out,?_⟩
  change (below n (cutoff parameter)).2+g.2+(backend n g.1.clipped).2+(OrdinaryRepairBitWork.guarded g.1.signed tour).2+4≤_
  change g.2≤CenterResidualGrids.budget n (capacity parameter) (payload data) at gc
  change _≤OrdinaryRepairBitWork.guardBudget n B at rc
  change _≤(3*n+2)+_+_+P n B+OrdinaryRepairBitWork.guardBudget n B+4
  omega

theorem differential (backend : Backend) (P : Nat → Nat → Nat) (correct : Correct backend P)
    {n : Nat} (data : Input n) (w : Instance n) (valid : Represents data w) (sym : ∀ i j,w i j=w j i) :
    let t := program backend data
    t.1.Perm (List.range n) ∧
    score w (shortest w).val+(751/1000 : ℚ)*(score w (longest w).val-score w (shortest w).val)≤score w t.1 ∧
    t.2≤budget P n (payload data) := by
  obtain ⟨eq,c⟩ := program_spec backend P correct data w valid sym
  dsimp only
  rw [eq]
  exact ⟨(DifferentialMaxTSP.solveRational parameter ordinary w).property,OrdinaryFiniteOracle.rational w sym,c⟩

end Differential751Program
#print axioms Differential751Program.program_spec
#print axioms Differential751Program.differential
