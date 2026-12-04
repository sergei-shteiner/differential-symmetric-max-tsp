import OrdinaryLargeFactorPolynomial

/-! Size bound for the production two-factor completion, including n < 4.
In the only exceptional branch the path has one or two cities and the cycle
list is empty. The default cut is the singleton [0], so allowing one extra
city also bounds these out-of-domain completions. -/
namespace OperationalTwoSize
open TourAlgorithm PathSplice OrdinaryInitialOptimization OrdinaryColors TransferCycleClasses
open OrdinaryFactorLocalSearch (Partial)
open OrdinaryFactorCompletion (completeRows)
open OrdinaryTourBitWork (weights Fits Matrix)
open OrdinaryDegreeTwoDecode (decode)
open OrdinaryFactorCompletionBits (rows rowsBudget)
open OrdinaryFactorLocalInput (alphabet alphabet_spec)
open private reconstruct built_set from OrdinaryFactorCompletionFull
open private twoList from OrdinaryLargeFactorWork
open private decoded_cap decoded_valid join least least_spec from OrdinaryFactorCompletion
open private rows_fit bag_size from OrdinaryFactorCompletionWork

private theorem shape {n : Nat} (w : Weights) (c : Class)
    (span : (vertices c).Perm (List.range n)) (long : ∀ s∈c.cycles,3≤s.length) :
    (completeRows w c).flatten.length≤n+1 ∧ (completeRows w c).length≤n+1 := by
  have total := span.length_eq.trans (List.length_range n)
  change (cities c.paths++c.cycles.flatten).length=n at total
  rw [List.length_append] at total
  have count := (rows_fit c.cycles long).1
  unfold completeRows
  split
  · exact ⟨by omega,by omega⟩
  · split
    · simp only [List.flatten_cons,List.length_append,List.length_cons]; omega
    · let r := least w c.cycles
      let ps := OrdinaryKiteFree.chooseCut w r
      let rest := @List.erase (List Nat) instBEqOfDecidableEq c.cycles r
      have tail : rest.length≤c.cycles.length := by
        letI : BEq (List Nat) := instBEqOfDecidableEq
        exact List.length_erase_le ..
      change (cities (c.paths++[ps])::rest).flatten.length≤_ ∧ _
      refine ⟨?_,by change rest.length+1≤n+1; omega⟩
      rw [List.flatten_cons,List.length_append,show cities (c.paths++[ps]) = cities c.paths++ps.vertices by simp [cities],List.length_append]
      by_cases empty : c.cycles=[]
      · have how : ps=.single 0 := by dsimp only [ps,r]; rw [empty]; rfl
        have none : rest=[] := by dsimp only [rest,r]; rw [empty]; rfl
        rw [how,none]; change (cities c.paths).length+1+0≤n+1; omega
      · have member : r∈c.cycles := (least_spec w c.cycles empty).1
        have enough := long r member
        have perm := (OrdinaryKiteFree.choose_spec w r (by rintro eq; simp [eq] at enough)).1.length_eq
        have order : c.cycles.Perm (r::rest) := List.perm_cons_erase member
        have size := order.flatten.length_eq
        simp only [List.flatten_cons,List.length_append] at size
        change ps.vertices.length=r.length at perm
        omega

def tariff (n B : Nat) := OrdinaryFactorEdgeListBits.budget n +
  (6*n+3+n^2*(OrdinaryFactorDecodeBits.insertBudget n+3)) + rowsBudget n B n +
  ((n*(12*n+8)+6*n+5)*(2*n+2) + (1+n^2*(5+(n+1)*(8*n+21)+6*(n+1))) +3)+5

theorem bounded_output {n B : Nat} (m : Matrix) (fit : Fits m n B) (old : List (EdgeId n))
    (nd : old.Nodup) (degree : Partial 2 old.toFinset) :
    (twoList m old).1.Nodup ∧ (twoList m old).2≤tariff n B := by
  let x := old.toFinset
  let c := decode n (edgeList x)
  let rs := completeRows (weights m) c
  have valid (e) (he : e∈edgeList x) := decoded_valid x he
  obtain ⟨span,_,long⟩ := OrdinaryDegreeTwoDecode.decode_spec n (edgeList x) (unique_list _) valid (fun v => by
    rw [OrdinaryDegreeTwoDecode.row_eq _ (fun e he => (valid e he).1)]; exact decoded_cap x degree v)
  obtain ⟨len,cnt⟩ := shape (weights m) c span long
  change rs.flatten.length≤n+1 at len
  change rs.length≤n+1 at cnt
  have ⟨eo,co⟩ := OrdinaryFactorEdgeListBits.edge_list old nd
  have ⟨ed,cd⟩ := OrdinaryFactorDecodeBits.partial_two x degree
  have ⟨er,cr⟩ := OrdinaryFactorCompletionBits.partial_two m fit x degree
  have hc := (built_set rs (alphabet n).1).2
  have alg := alphabet_spec n
  have ec := Nat.mul_le_mul_right (2*n+2) alg.2.2.2
  have wc : (alphabet n).1.length*(5+rs.flatten.length*(8*n+21)+6*rs.length) ≤
      n^2*(5+(n+1)*(8*n+21)+6*(n+1)) := by gcongr; exact alg.2.2.1
  have dc := Nat.mul_le_mul_right (OrdinaryFactorDecodeBits.insertBudget n+3) (bag_size x)
  change (rows m c).2≤rowsBudget n B n at cr
  simp only [twoList,eo,show old.toFinset=x from rfl,ed,er]
  change (reconstruct rs (alphabet n).1).1.Nodup ∧ _
  refine ⟨(built_set rs _).1 ▸ alg.1.filter _,?_⟩
  change (OrdinaryFactorEdgeListBits.edgeListBits old).2+(OrdinaryFactorDecodeBits.decodeBits n (edgeList x)).2+
    (rows m c).2+((alphabet n).2*(2*n+2)+(reconstruct rs (alphabet n).1).2+3)+5≤_
  unfold tariff; omega

set_option maxHeartbeats 1500000 in
theorem polynomial : Differential751Polynomial.Bounded tariff := by
  change Differential751Polynomial.Bounded (fun n B => tariff n B)
  dsimp only [tariff,OrdinaryFactorEdgeListBits.budget,OrdinaryFactorDecodeBits.insertBudget,
    OrdinaryFactorCompletionBits.rowsBudget,OrdinaryFactorCompletionBits.choiceBudget,
    OrdinaryFactorCompletionBits.rimBudget,OrdinaryCycleCutBitWork.cutBound]; checked_poly
end OperationalTwoSize
#print axioms OperationalTwoSize.bounded_output
#print axioms OperationalTwoSize.polynomial
