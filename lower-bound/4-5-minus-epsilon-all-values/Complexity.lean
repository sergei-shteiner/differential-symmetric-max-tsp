import BitBounds

/-! A one-query semantics for the fixed-target reduction. Small instances
generate, check and score candidate words. Large instances issue one explicit
finite matrix query and repair its answer using the measured implementation. -/
namespace TransferComplexity
open TourAlgorithm FourFifthsSolver RationalInput TransferBitBounds PathSplice
open scoped BigOperators

/-- A stopped computation or one ordinary query with no further oracle in
its continuation. The signed matrix determines both the query and repair. -/
inductive Plan (n : ℕ) where
  | exactBranch (w : Weights)
  | askOrdinary (s : Weights)

def plan (b n : ℕ) (w : Weights) : Plan n :=
  if n < cutoff b then .exactBranch (double w)
  else .askOrdinary (residual w (cappedCenter n (capacity b) w))

/-- The accounting units distinguish generated exact-search words, calls
to the external ordinary oracle, and signed-price reads during repair. -/
structure Run (n : ℕ) where
  answer : Tour (List.range n)
  words : ℕ
  calls : ℕ
  repairReads : ℕ

private def smallRun (n : ℕ) (w : Weights) : Run n :=
  let vs := List.range n
  let ws := ExactBranch.words vs vs.length
  let viable := ws.filter (fun t => t.isPerm vs)
  let t := best (cycleCost w) vs viable
  have covers : t.Perm vs := by
    rcases List.mem_cons.mp (best_spec _ vs viable).1 with eq | inside
    · rw [show t = vs from eq]
    · exact List.isPerm_iff.mp (List.mem_filter.mp inside).2
  ⟨⟨t,covers⟩,ws.length,0,0⟩

def evaluate {n : ℕ} (ordinary : Ordinary) : Plan n → Run n
  | .exactBranch w => smallRun n w
  | .askOrdinary s =>
    let vs := List.range n
    let tour := ordinary vs (clip s)
    let pair := SignedTourRepair.measuredRepair s tour.val
    let result : Tour vs := if h : pair.1.isPerm vs then ⟨pair.1,List.isPerm_iff.mp h⟩ else tour
    ⟨result,0,1,pair.2⟩

/-- The instrumented run computes the production solver's actual tour
for every oracle, including oracles with no approximation guarantee. -/
theorem evaluation_returns (b n : ℕ) (w : Weights) (ordinary : Ordinary) :
    (evaluate ordinary (plan b n w)).answer = solveWithOrdinary b ordinary n w := by
  by_cases small : n < cutoff b
  · simp only [plan,if_pos small,solveWithOrdinary,algorithm,solve,List.length_range,small,if_true]
    rfl
  · simp only [plan,if_neg small,solveWithOrdinary,algorithm,solve,List.length_range,small,if_false]
    unfold large; simp only [List.length_range]
    let s := residual w (cappedCenter n (capacity b) w)
    let t := ordinary (List.range n) (clip s)
    have h := (SignedTourRepair.repair_price_queries s t.val).1
    unfold evaluate
    change (if ok : (SignedTourRepair.measuredRepair s t.val).1.isPerm (List.range n) then
      (⟨(SignedTourRepair.measuredRepair s t.val).1,List.isPerm_iff.mp ok⟩ : Tour _) else t) = _
    simp only [h]
    have align : residual w (cappedCenter (List.range n).length (capacity b) w) = s :=
      congrArg (fun m => residual w (cappedCenter m (capacity b) w)) (List.length_range n)
    rw [align]; rfl

/-- The exact branch may be very large for a near-endpoint target. Its
word count is bounded by the same target-dependent constant for all inputs. -/
theorem branch_counts (b n : ℕ) (w : Weights) (ordinary : Ordinary) :
    let run := evaluate ordinary (plan b n w)
    run.words ≤ (cutoff b)^(cutoff b) ∧
    run.words = (if n < cutoff b then n^n else 0) ∧
    run.calls = (if n < cutoff b then 0 else 1) ∧ run.repairReads ≤ 6*n*n := by
  by_cases small : n < cutoff b
  · have c : 0 < cutoff b := by omega
    have le : n^n ≤ (cutoff b)^(cutoff b) :=
      (Nat.pow_le_pow_left (Nat.le_of_lt small) n).trans
        (Nat.pow_le_pow_right c (Nat.le_of_lt small))
    simpa [plan,small,evaluate,smallRun,ExactBranch.word_count] using le
  · let s := residual w (cappedCenter n (capacity b) w)
    let t := ordinary (List.range n) (clip s)
    have size : t.val.length = n := by simpa using t.property.length_eq
    have k := (SignedTourRepair.repair_price_queries s t.val).2
    rw [size] at k
    simpa [plan,small,evaluate,s,t] using k

/-- Number of bits in the n×n array of nonnegative oracle price magnitudes.
Its dimension is fixed by the catalogue supplied alongside the array. -/
def queryBits {n : ℕ} : Plan n → ℕ
  | .exactBranch _ => 0
  | .askOrdinary s => ∑ e : Fin n × Fin n, digits ((clip s e.1 e.2).natAbs)

private theorem dimension_le {n : ℕ} (w : Instance n) : n*n ≤ inputBits w := by
  let u := fun e : Fin n × Fin n => digits (w e.1 e.2).num.natAbs
  have each (e : Fin n × Fin n) : 1 ≤ u e := by simp [u,digits]
  have z := Finset.sum_le_sum (s := Finset.univ) (fun e _ => each e)
  have size : n*n ≤ ∑ e, u e := by simpa using z
  exact size.trans (Nat.le_add_right ..)

private theorem digits_le (k : ℕ) : digits k ≤ k+1 := Nat.succ_le_succ (Nat.log2_le_self k)

/-- Full ordinary query encoding is at most a quadratic polynomial in the
total input magnitude bits. Input signs and dimension metadata are optional
extra input size and only strengthen the comparison. -/
theorem query_size_polynomial {n : ℕ} (w : Instance n) (b : ℕ) :
    queryBits (plan b n (integerEdge w (denominator w))) ≤ inputBits w * (5*inputBits w+3) := by
  let S := inputBits w
  have dim : n*n ≤ S := dimension_le w
  have dim' : n ≤ S := by nlinarith only [dim, Nat.le_mul_self n]
  have digs : digits (4*n+2) ≤ 4*S+3 := (digits_le _).trans (by omega)
  by_cases small : n < cutoff b
  · simp [queryBits,plan,small]
  · have sum := Finset.sum_le_sum (s := Finset.univ)
      (fun e _ => oracle_digits w (capacity b) (e : Fin n × Fin n).1 e.2)
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_prod,Fintype.card_fin,nsmul_eq_mul] at sum
    change queryBits (plan b n (integerEdge w (denominator w))) ≤ S * (5*S+3)
    rw [plan,if_neg small]
    apply sum.trans
    exact Nat.mul_le_mul dim (by omega)

/-- Fixed-target workload for the exact branch, the external query and
the repair stage, evaluated on the same returned tour as the reduction. -/
theorem wrapper_budget {n : ℕ} (w : Instance n) (b : ℕ) (ordinary : Ordinary) :
    let p := plan b n (integerEdge w (denominator w))
    let run := evaluate ordinary p
    run.answer = solveWithOrdinary b ordinary n (integerEdge w (denominator w)) ∧
      run.words ≤ cutoff b ^ cutoff b ∧ run.calls = (if n < cutoff b then 0 else 1) ∧
      queryBits p ≤ inputBits w*(5*inputBits w+3) ∧ run.repairReads ≤ 6*inputBits w := by
  have h := branch_counts b n (integerEdge w (denominator w)) ordinary
  refine ⟨evaluation_returns ..,h.1,h.2.2.1,query_size_polynomial w b,?_⟩
  have r := Nat.mul_le_mul_left 6 (dimension_le w)
  simpa only [Nat.mul_assoc] using h.2.2.2.trans (by simpa only [Nat.mul_assoc] using r)

/-- Generate the oracle request from the measured center and retain its cost.
On small instances the center is never evaluated. -/
def prepare (b n : ℕ) (w : Weights) : Plan n × ℕ :=
  if n < cutoff b then (.exactBranch (double w), 0)
  else
    let measured := CenterAlgorithm.measuredCenter n (capacity b) (vertices n) vertex_mem (fun i j => w i j)
    let c : Data n := ⟨measured.result.1,measured.result.2⟩
    (.askOrdinary (residual w c),measured.inspections)

theorem prepare_agrees (b n : ℕ) (w : Weights) : (prepare b n w).1 = plan b n w := by
  by_cases small : n < cutoff b
  · simp [prepare,plan,small]
  · simp only [plan,prepare,small,if_false]
    rfl

private theorem peak_bound {A : Type*} (xs : List A) (f : A → ℕ) (B : ℕ)
    (bound : ∀ i, f i ≤ B) : xs.foldr (fun i a => max (f i) a) 0 ≤ B := by
  induction xs with
  | nil => exact Nat.zero_le _
  | cons i xs ih => exact max_le (bound i) ih

private theorem magnitude_bits {n : ℕ} (w : Instance n) :
    let z := integerEdge w (denominator w)
    (2 * CenterAlgorithm.radius (vertices n) (fun i j => z i j)).log2 + 1 ≤ inputBits w+2 := by
  let z := integerEdge w (denominator w)
  let r := CenterAlgorithm.radius (vertices n) (fun i j => z i j)
  let S := inputBits w
  have mag : r ≤ 2^S := by
    change (vertices n).foldr (fun (i : Fin n) a => max
      ((vertices n).foldr (fun (j : Fin n) a => max (z i j).natAbs a) 0) a) 0 ≤ _
    exact peak_bound _ _ _ (fun i => peak_bound _ _ _ (fun j =>
      by simpa only [z,S,inputBits,Nat.add_comm] using (integer_size w i j).le))
  change (2*r).log2+1 ≤ S+2
  by_cases zero : 2*r=0
  · rw [zero]; simp
  · apply Nat.succ_le_of_lt ((Nat.log2_lt zero).mpr ?_)
    rw [pow_add]
    nlinarith only [mag,pow_pos (show 0 < (2:ℕ) by decide) S]

/-- At fixed target this is a polynomial in S. The displayed budget counts
measured table entries and residual adjacency tests in the centering stage. -/
theorem center_budget {n : ℕ} (w : Instance n) (b : ℕ) :
    (prepare b n (integerEdge w (denominator w))).2 ≤
      CenterAlgorithm.centerBudget (inputBits w) (capacity b) (inputBits w+2) := by
  by_cases small : n < cutoff b
  · simp [prepare,small]
  · let z := integerEdge w (denominator w)
    let vs := vertices n
    let W := fun (i j : Fin n) => z i j
    let B := (2 * CenterAlgorithm.radius vs W).log2 + 1
    have lengthN : vs.length = n := by simpa [vs] using congrArg List.length (vertex_values n)
    have bb : B ≤ inputBits w + 2 := magnitude_bits w
    have dim : n ≤ inputBits w := (Nat.le_mul_self n).trans (dimension_le w)
    have work := CenterAlgorithm.center_work_bound n (capacity b) vs vertex_mem W
    change (prepare b n z).2 ≤ _
    rw [prepare,if_neg small]
    apply work.trans
    change CenterAlgorithm.centerBudget vs.length _ B ≤ _
    rw [lengthN]
    unfold CenterAlgorithm.centerBudget CenterAlgorithm.factorBudget CenterAlgorithm.scanUnit
    gcongr

/-- Resource certificate for the actual rational reduction. The bound fixes
the number of exact-search candidate words, bounds internal instrumented
operations by an explicit polynomial and bounds the bits in the external query. -/
theorem reduction_work {n : ℕ} (w : Instance n) (b : ℕ) (ordinary : Ordinary) :
    let prep := prepare b n (integerEdge w (denominator w))
    let run := evaluate ordinary prep.1
    let S := inputBits w
    run.answer = solveWithOrdinary b ordinary n (integerEdge w (denominator w)) ∧
      run.words ≤ cutoff b ^ cutoff b ∧ run.calls = (if n < cutoff b then 0 else 1) ∧
      queryBits prep.1 ≤ S*(5*S+3) ∧
      prep.2 + run.repairReads ≤ CenterAlgorithm.centerBudget S (capacity b) (S+2) + 6*S := by
  have wspec := wrapper_budget w b ordinary
  dsimp only
  rw [prepare_agrees]
  exact ⟨wspec.1,wspec.2.1,wspec.2.2.1,wspec.2.2.2.1,
    Nat.add_le_add (center_budget w b) wspec.2.2.2.2⟩

/-- A single polynomial in the rational input length S for the combined
resource units. The constant exact-search term depends only on the target.
One unit is one generated word, query bit, oracle request, counted centering
operation or signed-price read in repair, respectively. -/
theorem fixed_target_polynomial {n : ℕ} (w : Instance n) (b : ℕ) (ordinary : Ordinary) :
    let prep := prepare b n (integerEdge w (denominator w))
    let run := evaluate ordinary prep.1
    let S := inputBits w
    run.words + run.calls + queryBits prep.1 + (prep.2 + run.repairReads) ≤
      cutoff b ^ cutoff b + 100*(capacity b+1)*(S+1)^5 := by
  obtain ⟨_,words,calls,bits,work⟩ := reduction_work w b ordinary
  let S := inputBits w
  have one : (if n < cutoff b then 0 else 1) ≤ 1 := by split <;> decide
  have coarse : 1+ S*(5*S+3) + (CenterAlgorithm.centerBudget S (capacity b) (S+2) + 6*S)
      ≤ 100*(capacity b+1)*(S+1)^5 := by
    unfold CenterAlgorithm.centerBudget CenterAlgorithm.factorBudget CenterAlgorithm.scanUnit
    ring_nf
    omega
  dsimp only
  rw [calls]
  dsimp only [S] at coarse
  omega

end TransferComplexity
#print axioms TransferComplexity.evaluation_returns
#print axioms TransferComplexity.branch_counts
#print axioms TransferComplexity.query_size_polynomial
#print axioms TransferComplexity.wrapper_budget
#print axioms TransferComplexity.prepare_agrees
#print axioms TransferComplexity.center_budget
#print axioms TransferComplexity.reduction_work
#print axioms TransferComplexity.fixed_target_polynomial
