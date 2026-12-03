import Differential751Polynomial

/-! A costed transfer from an ordinary nonnegative Max-TSP algorithm to
any strictly smaller differential ratio. The backend contract describes
exactly its finite binary input, tour score and execution cost. A
specification-only oracle in the proof replays the single returned tour. -/
namespace DifferentialRatioProgram
open TourAlgorithm PathSplice FourFifthsSolver
open OrdinaryTourBitWork (Matrix weights Fits)
open OrdinaryRationalExactWork (Input Represents payload)
open RationalInput (Instance score shortest longest integerEdge denominator)
open Differential751Program (Backend runAt budgetAt)
open Differential751Polynomial (Bounded)
open OrdinaryFiniteOracle (normal)
open private below below_spec from Differential751Program

abbrev run := @runAt

/-- On symmetric, nonnegative matrices of order at least three, the same
backend call returns the approximating tour and its bit/list charge. -/
def OrdinaryBound (p q : Nat) (backend : Backend) (P : Nat → Nat → Nat) : Prop :=
  ∀ n, 3≤n → ∀ (m : Matrix) B, Fits m n B →
    (∀ i j,weights m i j=weights m j i) → (∀ i j,0≤weights m i j) →
    let t := backend n m
    (p:Int)*cycleCost (weights m) (exact (weights m) (List.range n)).val ≤
      (q:Int)*cycleCost (weights m) t.1.val ∧ t.2≤P n B

private def replay {n : Nat} (t : Tour (List.range n)) : Ordinary := fun vs _ =>
  if ok : t.val.Perm vs then ⟨t.val,ok⟩ else ⟨vs,.refl _⟩

private theorem replay_eq {n : Nat} (t : Tour (List.range n)) (w : Weights) :
    replay t (List.range n) w=t := by
  apply Subtype.ext; simp [replay,t.property]

/-- End-to-end bound with an explicit tariff for a fixed target a/b. Each
large input makes one call on the clipped, centered binary matrix. -/
theorem scored_run (a b p q : Nat) (strict : a*q < b*p) (hq : 0<q) (pq : p≤q)
    (backend : Backend) (P : Nat → Nat → Nat) (ordinary : OrdinaryBound p q backend P)
    {n : Nat} (data : Input n) (w : Instance n) (valid : Represents data w) (sym : ∀ i j,w i j=w j i) :
    let t := run (b*q) backend data
    t.1.Perm (List.range n) ∧
    score w (shortest w).val+(a:ℚ)/b*(score w (longest w).val-score w (shortest w).val)≤score w t.1 ∧
    t.2≤budgetAt (b*q) P n (payload data) := by
  let k := b*q
  obtain ⟨de,dc⟩ := below_spec n (cutoff k)
  by_cases small : n<cutoff k
  · let oracle : Ordinary := fun vs _ => ⟨vs,.refl _⟩
    obtain ⟨eq,c⟩ := OrdinaryRationalExactWork.exact_result data w valid k oracle small
    have sc := TransferAnyOrdinary.on_query a b p q strict hq pq oracle w sym (fun large => by change cutoff k≤n at large; omega)
    simp only [run,runAt,←show k=b*q from rfl,de,decide_eq_true small,if_true]
    exact ⟨eq ▸ (DifferentialMaxTSP.solveRational k oracle w).property,eq ▸ sc,
      by dsimp only [budgetAt]; omega⟩
  have large := Nat.le_of_not_gt small
  have hb : 0<b := by cases b <;> simp_all
  have hk : 0<k := Nat.mul_pos hb hq
  have many : 4≤layers k := by unfold layers; omega
  have floor : 8*capacity k+12≤cutoff k := Nat.le_mul_of_pos_left _ (by omega : 0<layers k)
  have degree : capacity k<n := by omega
  let z := integerEdge w (denominator w)
  let d := capacity k
  let s := residual z (cappedCenter n d z)
  let h := clip s
  let g := CenterResidualGrids.program data d
  let B := CenterResidualGrids.wordBound n (payload data)+2
  obtain ⟨fitR,fitC,signed,clipped,_,gc⟩ := CenterResidualGrids.program_spec data w valid d degree
  have cm : weights g.1.clipped=normal n h := funext fun i => funext (clipped i)
  have sw : ∀ i j,s i j=s j i := by
    intro i j
    have eq := RationalInput.symmetry w sym (denominator w) i j
    change z i j=z j i at eq
    simp only [s,residual,DifferentialTSP.shifted,double,eq]
    omega
  have symC : ∀ i j,weights g.1.clipped i j=weights g.1.clipped j i := by
    rw [cm]; apply OrdinaryFiniteOracle.symmetric; intro i j
    exact congrArg (max 0) (sw i j)
  have nnC : ∀ i j,0≤weights g.1.clipped i j := by
    rw [cm]; exact OrdinaryFiniteOracle.nonnegative n _ (fun i j => le_max_left ..)
  let t := (backend n g.1.clipped).1
  obtain ⟨ratio,cc⟩ := ordinary n (by omega) g.1.clipped B fitC symC nnC
  change _ ≤ (q:Int)*cycleCost (weights g.1.clipped) t.val at ratio
  rw [cm,OrdinaryFiniteOracle.score_eq n h t] at ratio
  have top := exact_max (normal n h) _ (exact h (List.range n))
  rw [OrdinaryFiniteOracle.score_eq n h (exact h _)] at top
  have sc := TransferAnyOrdinary.on_query a b p q strict hq pq (replay t) w sym (fun _ => by
    change (p:Int)*cycleCost h (exact h _).val ≤ (q:Int)*cycleCost h (replay t _ h).val
    rw [replay_eq]
    exact (mul_le_mul_of_nonneg_left top (Int.natCast_nonneg p)).trans ratio)
  obtain ⟨re,rc⟩ := OrdinaryRepairLocality.guarded_result g.1.signed fitR s t
    (fun i hi j hj => (signed i j).trans (if_pos ⟨hi,hj⟩))
  have production := TransferComplexity.evaluation_returns k n z (replay t)
  rw [TransferComplexity.plan,if_neg small] at production
  have out : (OrdinaryRepairBitWork.guarded g.1.signed t).1.val =
      (DifferentialMaxTSP.solveRational k (replay t) w).val := by
    rw [re]
    have same := congrArg Subtype.val production
    simpa only [TransferComplexity.evaluate,replay_eq] using same
  simp only [run,runAt,←show k=b*q from rfl,de,decide_eq_false small,Bool.false_eq_true,if_false]
  refine ⟨(OrdinaryRepairBitWork.guarded g.1.signed t).1.property,out ▸ sc,?_⟩
  change (below n (cutoff k)).2+g.2+(backend n g.1.clipped).2+(OrdinaryRepairBitWork.guarded g.1.signed t).2+4≤_
  change g.2≤CenterResidualGrids.budget n (capacity k) (payload data) at gc
  change _≤OrdinaryRepairBitWork.guardBudget n B at rc
  change _≤(3*n+2)+_+_+P n B+OrdinaryRepairBitWork.guardBudget n B+4
  omega

/-- Polynomial ordinary cost transfers to polynomial differential cost in
the size of the original rational encoding, for each fixed target. -/
theorem full_bound (a b p q : Nat) (strict : a*q < b*p) (hq : 0<q) (pq : p≤q)
    (backend : Backend) (P : Nat → Nat → Nat) (ordinary : OrdinaryBound p q backend P) (poly : Bounded P) :
    ∃ A k : Nat, ∀ {n : Nat} (data : Input n) (w : Instance n), Represents data w → (∀ i j,w i j=w j i) →
    let t := run (b*q) backend data
    t.1.Perm (List.range n) ∧
    score w (shortest w).val+(a:ℚ)/b*(score w (longest w).val-score w (shortest w).val)≤score w t.1 ∧
    t.2≤A*(payload data+1)^k := by
  obtain ⟨A,k,tariff⟩ := Differential751Polynomial.fixed_budget (b*q) poly
  refine ⟨A*2^k,k,?_⟩
  intro n data w valid sym
  obtain ⟨perm,ratio,c⟩ := scored_run a b p q strict hq pq backend P ordinary data w valid sym
  have size := Differential751Polynomial.city_count data w valid
  have l : n+payload data+1≤2*(payload data+1) := by omega
  have bound := (c.trans (tariff n (payload data))).trans (Nat.mul_le_mul_left A (Nat.pow_le_pow_left l k))
  exact ⟨perm,ratio,by simpa only [mul_pow,←Nat.mul_assoc] using bound⟩

end DifferentialRatioProgram
#print axioms DifferentialRatioProgram.scored_run
#print axioms DifferentialRatioProgram.full_bound
