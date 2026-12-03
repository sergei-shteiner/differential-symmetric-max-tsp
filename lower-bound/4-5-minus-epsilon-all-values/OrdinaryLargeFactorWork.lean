import OrdinaryFactorCompletionFull
import OrdinaryFallbackStreamed
import OrdinaryRoundedTableWork

/-! One complete reachable degree-factor query. The original signed matrix
is rounded once, the streamed search reads the materialized table, and the
answer is the actual sorted list consumed by ordinary tour construction.
The cost field charges binary price operations, structural city comparisons
and copies. Search operations are conservatively charged a word width and
a worst-case lookup tariff. -/
namespace OrdinaryLargeFactorWork
open OrdinaryInitialOptimization PathSplice OrdinaryColors
open OrdinaryFactorLocalSearch (Partial)
open OrdinaryTourBitWork (Matrix Fits weights)
open OrdinaryFactorLocalInput (alphabet alphabet_spec)
open OrdinaryFactorCompletion (completeOne completeTwo)
open OrdinaryFactorCompletionFull (collectBudget twoBudget)
open OrdinaryFallbackLocal (radius roundedEdge withSearch)
open OrdinaryFactorLocalComplexity (solve selected selected_eq wordBudget magnitude)
open OrdinaryMatchingRounding (precision)
open OrdinaryRoundedTableWork (prepare prepareBudget prepared getUnary getUnary_spec prepare_spec)
open private rangeFrom from OrdinaryRepairBitWork
open private findFree filterEdges filtered from OrdinaryMatchingCompletionBits
open private reconstruct built_set from OrdinaryFactorCompletionFull
open private search from OrdinaryFallbackStreamed
open private rounded_bound from OrdinaryFallbackLocal
set_option maxHeartbeats 1500000
variable {n : Nat}

private def oneList (old : List (EdgeId n)) : List (EdgeId n) × Nat :=
  let vs := rangeFrom 0 n
  let free := findFree old vs.1
  let ids := alphabet n
  let kept := filterEdges old free.1 ids.1
  (kept.1,vs.2+free.2+ids.2*(2*n+2)+kept.2+5)

private theorem one_list (old : List (EdgeId n)) (unique : old.Nodup) :
    (oneList old).1.Nodup ∧ (oneList old).1.toFinset=completeOne old.toFinset ∧
    (oneList old).2≤OrdinaryMatchingCompletionBits.budget n := by
  have h := OrdinaryMatchingCompletionBits.one_spec old unique
  have nd : (oneList old).1.Nodup := (filtered old _ (alphabet n).1).1 ▸ (alphabet_spec n).1.filter _
  refine ⟨nd,?_,h.2⟩
  rw [←h.1]; ext e; simp [oneList,OrdinaryMatchingCompletionBits.one]

private def twoList (m : Matrix) (old : List (EdgeId n)) : List (EdgeId n) × Nat :=
  let es := OrdinaryFactorEdgeListBits.edgeListBits old
  let c := OrdinaryFactorDecodeBits.decodeBits n es.1
  let rs := OrdinaryFactorCompletionBits.rows m c.1
  let ids := alphabet n
  let t := reconstruct rs.1 ids.1
  (t.1,es.2+c.2+rs.2+(ids.2*(2*n+2)+t.2+3)+5)

private theorem two_list {B : Nat} (large : 4≤n) (m : Matrix) (fit : Fits m n B) (old : List (EdgeId n))
    (unique : old.Nodup) (cap : Partial 2 old.toFinset) :
    (twoList m old).1.Nodup ∧ (twoList m old).1.toFinset=completeTwo (weights m) old.toFinset ∧
    (twoList m old).2≤twoBudget n B := by
  have h := OrdinaryFactorCompletionFull.two_spec large m fit old unique cap
  have nd : (twoList m old).1.Nodup := (built_set _ (alphabet n).1).1 ▸ (alphabet_spec n).1.filter _
  refine ⟨nd,?_,h.2⟩
  rw [←h.1]; ext e
  change e∈(twoList m old).1.toFinset ↔ e∈(twoList m old).1
  exact List.mem_toFinset

def lookupBudget (n : Nat) := n^2*(8*n+11)+1

/-- Polynomial upper bound for both the search word width and a full
nonunit indexed lookup. This tariff is charged even on search steps
that only inspect a single list cell. -/
def searchRate (n : Nat) := magnitude n radius 2 (precision n)+1+lookupBudget n

def factor (n k : Nat) (m : Matrix) : List Edge × Nat :=
  let table := prepare n (precision n) m
  let found := solve radius k (fun e => (getUnary table.1 e).1)
  let f := if k=1 then oneList found.1.1 else twoList m found.1.1
  let out := OrdinaryFactorEdgeListBits.edgeListBits f.1
  (out.1,table.2*(2*n+precision n+4)+found.2*searchRate n+f.2+out.2+6)

def budget (n B : Nat) := prepareBudget n (precision n) B*(2*n+precision n+4)+
  wordBudget n radius (precision n)*searchRate n+OrdinaryMatchingCompletionBits.budget n+
  twoBudget n B+OrdinaryFactorEdgeListBits.budget n+6

theorem factor_spec (n k B : Nat) (large : radius≤n) (hk : k=1 ∨ k=2) (m : Matrix) (fit : Fits m n B) :
    (factor n k m).1=edgeList (OrdinaryFallbackStreamed.backend n k (weights m)) ∧ (factor n k m).2≤budget n B := by
  let t := prepare n (precision n) m
  let u := fun e : EdgeId n => (getUnary t.1 e).1
  let xs := (solve radius k u).1.1
  obtain ⟨tab,bc⟩ := prepared n B m fit
  have same : u=roundedEdge (weights m) := funext (fun e => ((getUnary_spec t.1 e).1).trans (tab e).1)
  have bound : ∀e,u e≤precision n := by rw [same]; exact rounded_bound _
  obtain ⟨valid,_,work⟩ := OrdinaryFactorLocalComplexity.solve_spec radius k u (precision n) bound
  have nd : xs.Nodup := valid.1
  have cap : Partial k xs.toFinset := valid.2.1
  have picked : search n k (roundedEdge (weights m))=xs.toFinset := by rw [←same]; exact selected_eq radius k u
  have fac : OrdinaryFallbackStreamed.backend n k (weights m) =
      if k=1 then completeOne xs.toFinset else completeTwo (weights m) xs.toFinset := by
    simp only [OrdinaryFallbackStreamed.backend,if_pos hk,withSearch,if_neg (Nat.not_lt.mpr large),picked]
  let result := if k=1 then oneList xs else twoList m xs
  have done : result.1.Nodup ∧ result.1.toFinset=OrdinaryFallbackStreamed.backend n k (weights m) ∧
      result.2≤OrdinaryMatchingCompletionBits.budget n+twoBudget n B := by
    rw [fac]
    rcases hk with rfl|rfl
    · obtain ⟨a,b,c⟩ := one_list xs nd
      exact ⟨a,b,c.trans (Nat.le_add_right ..)⟩
    · have big : 4≤n := by have v : 1000000≤n := large; omega
      obtain ⟨a,b,c⟩ := two_list big m fit xs nd cap
      exact ⟨a,b,c.trans (Nat.le_add_left ..)⟩
  obtain ⟨er,cost⟩ := OrdinaryFactorEdgeListBits.edge_list result.1 done.1
  change (OrdinaryFactorEdgeListBits.edgeListBits result.1).1=_ ∧
    t.2*(2*n+precision n+4)+(solve radius k u).2*searchRate n+result.2+
      (OrdinaryFactorEdgeListBits.edgeListBits result.1).2+6≤_
  refine ⟨er.trans (congrArg edgeList done.2.1),?_⟩
  have cc := Nat.mul_le_mul_right (2*n+precision n+4) bc
  have sc := Nat.mul_le_mul_right (searchRate n) work
  change t.2*(2*n+precision n+4)≤_ at cc
  unfold budget
  omega

theorem lookup_charge (n B : Nat) (m : Matrix) (fit : Fits m n B) (e : EdgeId n) :
    (getUnary (prepare n (precision n) m).1 e).2≤lookupBudget n := by
  have h := (prepare_spec n (precision n) B m fit).2.1
  exact (getUnary_spec _ e).2.trans (Nat.add_le_add_right (Nat.mul_le_mul_right (8*n+11) h) 1)

end OrdinaryLargeFactorWork
#print axioms OrdinaryLargeFactorWork.factor_spec
#print axioms OrdinaryLargeFactorWork.lookup_charge
