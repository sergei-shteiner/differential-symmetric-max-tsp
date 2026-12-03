import OrdinaryFactorEdgeListBits
import OrdinaryMatchingCompletionBits

/-! End-to-end factor completion from the list supplied by the streamed
local search. Read each undirected circuit in either direction when building
the final subset, including its closing edge. -/
namespace OrdinaryFactorCompletionFull
open OrdinaryInitialOptimization PathSplice OrdinaryColors OrdinaryFactorLocalSearch
open OrdinaryFactorCompletion OrdinaryDegreeTwoDecode OrdinaryTourBitWork TransferCycleClasses
open OrdinaryFactorLocalInput (alphabet alphabet_spec)
open OrdinaryFactorCompletionBits (rows rowsBudget)
open private cityEq cityEq_spec from OrdinaryTourBitWork
open private eq_cost from OrdinaryParityBitWork
open private pair_cond from OrdinaryMatchingCompletionBits
open private decoded_cap decoded_valid join from OrdinaryFactorCompletion
open private rows_fit span_only bag_size from OrdinaryFactorCompletionWork
set_option maxHeartbeats 850000
variable {n : Nat}

private def sameEdge (e : EdgeId n) (a b : Nat) : Bool × Nat :=
  let l := (label e).1
  let h := (label e).2
  let la := cityEq l a
  let hb := cityEq h b
  let lb := cityEq l b
  let ha := cityEq h a
  ((la.1 && hb.1) || (lb.1 && ha.1),la.2+hb.2+lb.2+ha.2+9)

private theorem matched (e : EdgeId n) (a b : Nat) :
    ((sameEdge e a b).1=true ↔ label e=edge a b) ∧ (sameEdge e a b).2≤8*n+17 := by
  have f := eq_cost (label e).1 a
  have g := eq_cost (label e).2 b
  have h := eq_cost (label e).1 b
  have k := eq_cost (label e).2 a
  have l : (label e).1<n := (complete n).left e |>.isLt
  have r : (label e).2<n := (complete n).right e |>.isLt
  exact ⟨pair_cond e a b,by unfold sameEdge; dsimp only; omega⟩

private def walk (e : EdgeId n) (a z : Nat) : List Nat → Bool × Nat
  | [] => let v := sameEdge e a z; (v.1,v.2+2)
  | b::bs =>
    let l := sameEdge e a b
    let t := walk e b z bs
    (l.1||t.1,l.2+t.2+4)

private theorem walked (e : EdgeId n) (a z : Nat) (xs : List Nat) :
    ((walk e a z xs).1=true ↔ label e∈walkEdges a xs z) ∧
    (walk e a z xs).2≤(xs.length+1)*(8*n+21) := by
  induction xs generalizing a with
  | nil => have h := matched e a z; simp [walk,walkEdges,h.1]; omega
  | cons b bs ih =>
    have v := matched e a b
    have t := ih b
    simp only [walk,Bool.or_eq_true,v.1,t.1,walkEdges,List.mem_cons,List.length_cons,
      Nat.succ_mul (bs.length+1)]
    exact ⟨True.intro,by omega⟩

private def onCycle (e : EdgeId n) : List Nat → Bool × Nat
  | [] => (false,1)
  | a::xs => let t := walk e a a xs; (t.1,t.2+2)

private theorem on_cycle (e : EdgeId n) (r : List Nat) :
    ((onCycle e r).1=true ↔ label e∈circuit r) ∧ (onCycle e r).2≤2+r.length*(8*n+21) := by
  cases r with
  | nil => simp [onCycle,circuit]
  | cons a xs =>
    have h := walked e a a xs
    exact ⟨h.1,by simpa only [onCycle,List.length_cons,Nat.add_comm 2] using Nat.add_le_add_right h.2 2⟩

private def onRows (e : EdgeId n) : List (List Nat) → Bool × Nat
  | [] => (false,1)
  | r::rs =>
    let a := onCycle e r
    let t := onRows e rs
    (a.1||t.1,t.2+a.2+4)

private theorem on_rows (e : EdgeId n) (rs : List (List Nat)) :
    ((onRows e rs).1=true ↔ label e∈rs.flatMap circuit) ∧
    (onRows e rs).2≤1+rs.flatten.length*(8*n+21)+6*rs.length := by
  induction rs with
  | nil => simp [onRows]
  | cons r rs ih =>
    obtain ⟨ok,cost⟩ := on_cycle e r
    simp only [onRows,Bool.or_eq_true,ok,ih.1,List.flatMap_cons,List.mem_append,List.flatten_cons,
      List.length_append,List.length_cons,Nat.add_mul,Nat.mul_succ 6 rs.length]
    exact ⟨True.intro,by omega⟩

private def reconstruct (rs : List (List Nat)) : List (EdgeId n) → List (EdgeId n) × Nat
  | [] => ([],1)
  | e::es =>
    let hit := onRows e rs
    let t := reconstruct rs es
    (if hit.1 then e::t.1 else t.1,t.2+hit.2+4)

private theorem built_set (rs : List (List Nat)) (xs : List (EdgeId n)) :
    (reconstruct rs xs).1 = xs.filter (fun e => decide (label e∈rs.flatMap circuit)) ∧
    (reconstruct rs xs).2 ≤ 1+xs.length*(5+rs.flatten.length*(8*n+21)+6*rs.length) := by
  induction xs with
  | nil => simp [reconstruct]
  | cons e es ih =>
    have h := on_rows e rs
    have eq : (onRows e rs).1 = decide (label e∈rs.flatMap circuit) := Bool.eq_iff_iff.mpr (by simpa using h.1)
    simp only [reconstruct,eq,ih.1,List.filter_cons,List.length_cons,Nat.succ_mul es.length]
    exact ⟨True.intro,by omega⟩

private def collect (n : Nat) (rs : List (List Nat)) : Finset (EdgeId n) × Nat :=
  let ids := alphabet n
  let t := reconstruct rs ids.1
  let unique : t.1.Nodup := (built_set rs ids.1).1 ▸ (alphabet_spec n).1.filter _
  (⟨t.1,unique⟩,ids.2*(2*n+2)+t.2+3)

def collectBudget (n : Nat) := (n*(12*n+8)+6*n+5)*(2*n+2)+1+n^2*(5+n*(8*n+21)+6*(n+1))+3

private theorem collected (n : Nat) (rs : List (List Nat)) (len : rs.flatten.length≤n) (cnt : rs.length≤n+1) :
    (collect n rs).1 = asSet n (rs.flatMap circuit) ∧ (collect n rs).2≤collectBudget n := by
  have h := built_set rs (alphabet n).1
  have a := alphabet_spec n
  constructor
  · ext e
    change e∈(reconstruct rs (alphabet n).1).1 ↔ e∈_
    simp [h.1,asSet,a.2.1 e]
  · have c := Nat.mul_le_mul_right (2*n+2) a.2.2.2
    have cap : (alphabet n).1.length*(5+rs.flatten.length*(8*n+21)+6*rs.length) ≤
        n^2*(5+n*(8*n+21)+6*(n+1)) := by gcongr; exact a.2.2.1
    change (alphabet n).2*(2*n+2)+(reconstruct rs (alphabet n).1).2+3 ≤ _
    unfold collectBudget
    omega

def two (n : Nat) (m : Matrix) (old : List (EdgeId n)) : Finset (EdgeId n) × Nat :=
  let es := OrdinaryFactorEdgeListBits.edgeListBits old
  let c := OrdinaryFactorDecodeBits.decodeBits n es.1
  let rs := rows m c.1
  let out := collect n rs.1
  (out.1,es.2+c.2+rs.2+out.2+5)

def twoBudget (n B : Nat) := OrdinaryFactorEdgeListBits.budget n+
  (6*n+3+n^2*(OrdinaryFactorDecodeBits.insertBudget n+3))+rowsBudget n B n+collectBudget n+5

theorem two_spec {n B : Nat} (large : 4≤n) (m : Matrix) (fit : Fits m n B) (old : List (EdgeId n))
    (unique : old.Nodup) (cap : Partial 2 old.toFinset) :
    (two n m old).1=completeTwo (weights m) old.toFinset ∧ (two n m old).2≤twoBudget n B := by
  let x := old.toFinset
  let c := decode n (edgeList x)
  let rs := completeRows (weights m) c
  have v (e) (he : e∈edgeList x) := decoded_valid x he
  obtain ⟨span,_,long⟩ := OrdinaryDegreeTwoDecode.decode_spec n (edgeList x) (unique_list _) v (fun a => by
    rw [OrdinaryDegreeTwoDecode.row_eq _ (fun e he => (v e he).1)]; exact decoded_cap x cap a)
  have total := span.length_eq.trans (List.length_range n)
  change (cities c.paths++c.cycles.flatten).length=n at total
  rw [List.length_append] at total
  have cycount : c.cycles.length≤n := (rows_fit c.cycles long).1.trans (by omega)
  have len := (span_only large (weights m) c span long).length_eq.trans (List.length_range n)
  have cnt : rs.length≤n+1 := by
    unfold rs completeRows
    split
    · omega
    · split
      · simpa only [List.length_cons,Nat.add_le_add_iff_right] using cycount
      · unfold join
        simp only [List.length_cons,Nat.add_le_add_iff_right]
        letI : BEq (List Nat) := instBEqOfDecidableEq
        exact (List.length_erase_le ..).trans cycount
  obtain ⟨ee,ce⟩ := OrdinaryFactorEdgeListBits.edge_list old unique
  obtain ⟨ed,cd⟩ := OrdinaryFactorDecodeBits.partial_two x cap
  obtain ⟨er,cr⟩ := OrdinaryFactorCompletionBits.partial_two m fit x cap
  change (rows m c).2≤rowsBudget n B n at cr
  obtain ⟨eo,co⟩ := collected n rs len.le cnt
  have bl := Nat.mul_le_mul_right (OrdinaryFactorDecodeBits.insertBudget n+3) (bag_size x)
  simp only [two,ee,show old.toFinset=x from rfl,ed,er]
  change (collect n rs).1=asSet n (rs.flatMap circuit) ∧
    (OrdinaryFactorEdgeListBits.edgeListBits old).2+(OrdinaryFactorDecodeBits.decodeBits n (edgeList x)).2+
      (rows m c).2+(collect n rs).2+5 ≤ _
  exact ⟨eo,by unfold twoBudget; omega⟩

end OrdinaryFactorCompletionFull
#print axioms OrdinaryFactorCompletionFull.two_spec
