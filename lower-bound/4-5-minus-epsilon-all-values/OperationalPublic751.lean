import Operational751Remaining
import OperationalRationalCenter
import OperationalOddParity

/-! Composition for arbitrary signed symmetric rational instances at the
fixed ratio 751/1000. An even tour constructor with an operational time
bound suffices; all rational centering and odd contractions are concrete. -/
namespace OperationalPublic751
open OperationalTrace (Within)
open OrdinaryTourBitWork (weights)
open OrdinaryRationalExactWork (Input Represents payload)
open TourAlgorithm (cutoff capacity)
open Differential751Program (parameter)
open RationalInput (Instance score shortest longest integerEdge denominator)
open FourFifthsSolver (residual cappedCenter)
open CenterResidualGrids (wordBound)
open Differential751Polynomial (Bounded)
open private below below_spec from Differential751Program

def center := OperationalRationalCenter.leaf (capacity parameter)

def parts (E : OperationalOddParity.Family) :=
  Operational751Remaining.parts center (OperationalOddParity.leaf E)

theorem from_even (E : OperationalOddParity.Family) (T : Nat → Nat → Nat)
    (algorithm : OperationalOddParity.EvenTime E OrdinaryLargeEven.program T) (poly : Bounded T) :
    ∃ K e : Nat, ∀ {n : Nat} (data : Input n) (w : Instance n),
      Represents data w → (∀ i j, w i j = w j i) →
      let out := (Differential751Verified.run data).1
      out.Perm (List.range n) ∧ score w (shortest w).val +
        (751/1000 : ℚ)*(score w (longest w).val-score w (shortest w).val) ≤ score w out ∧
      Within (Operational751Dispatch.step (parts E))
        (Operational751Dispatch.initial (parts E) data) (.done out) (K*(payload data+1)^e) := by
  let d := capacity parameter
  let width := fun n U => wordBound n U+2
  have wid : Bounded width := by dsimp only [width,wordBound]; checked_poly
  have cc := OperationalRationalCenter.polynomial d
  have oc := Differential751Polynomial.compose (OperationalOddParity.polynomial T poly) Differential751Polynomial.firstVar wid
  obtain ⟨A,k,budget⟩ := Differential751Polynomial.add cc oc
  apply Operational751Remaining.conditional_polynomial center (OperationalOddParity.leaf E) (A*2^k) k
  intro n data w valid sym big
  have test := (below_spec n (cutoff parameter)).1
  rw [big] at test
  have large : cutoff parameter ≤ n := by by_contra h; simp [show n<cutoff parameter by omega] at test
  have degree : d<n := lt_of_lt_of_le (by norm_num [d,parameter,cutoff,capacity,TourAlgorithm.layers]) large
  let U := payload data
  let z := integerEdge w (denominator w)
  let s := residual z (cappedCenter n d z)
  let grids := CenterResidualGrids.program data d
  obtain ⟨_,fit,_,clipped,_,_⟩ := CenterResidualGrids.program_spec data w valid d degree
  have cm : weights grids.1.clipped=OrdinaryFiniteOracle.normal n (TourAlgorithm.clip s) := funext fun i => funext (clipped i)
  have sw : ∀ i j,s i j=s j i := by
    intro i j
    have eq := RationalInput.symmetry w sym (denominator w) i j
    change z i j=z j i at eq
    simp only [s,residual,DifferentialTSP.shifted,FourFifthsSolver.double,eq]
    omega
  have symC : ∀ i j,weights grids.1.clipped i j=weights grids.1.clipped j i := by
    rw [cm]; apply OrdinaryFiniteOracle.symmetric; intro i j
    exact congrArg (max 0) (sw i j)
  have nnC : ∀ i j,0≤weights grids.1.clipped i j := by
    rw [cm]; exact OrdinaryFiniteOracle.nonnegative n _ (fun i j => le_max_left ..)
  have a := OperationalRationalCenter.call data w valid d degree
  have b := OperationalOddParity.production E T algorithm n (width n U) large grids.1.clipped fit symC nnC
  have small : n+U+1 ≤ 2*(U+1) := by have := Differential751Polynomial.city_count data w valid; dsimp [U]; omega
  have pay := (budget n U).trans (Nat.mul_le_mul_left A (Nat.pow_le_pow_left small k))
  change OperationalRationalCenter.budget d n U + OperationalOddParity.budget T n (width n U) ≤ _ at pay
  rw [mul_pow,←Nat.mul_assoc] at pay
  exact ⟨a.mono ((Nat.le_add_right _ _).trans pay),b.mono ((Nat.le_add_left _ _).trans pay)⟩
end OperationalPublic751
#print axioms OperationalPublic751.from_even
