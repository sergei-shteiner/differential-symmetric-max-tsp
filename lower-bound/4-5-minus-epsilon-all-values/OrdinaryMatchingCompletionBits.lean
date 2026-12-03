import OrdinaryFactorCompletionBits
import OrdinaryFactorLocalComplexity

/-! Complete a degree-one factor directly from the selected, duplicate-free
list returned by the streamed search. The order of that list is immaterial.
City number comparisons charge structural steps, bounded using the graph
dimension. No sorting or duplicate elimination is required. -/
namespace OrdinaryMatchingCompletionBits
open OrdinaryFactorLocalSearch OrdinaryInitialOptimization OrdinaryColors PathSplice
open OrdinaryFactorLocalInput (alphabet alphabet_spec)
open OrdinaryFactorCompletion (completeOne asSet)
open private uncovered together mem_list from OrdinaryFactorCompletion
open private canonical from OrdinaryInitialOptimizationFactor
open private cityEq cityEq_spec from OrdinaryTourBitWork
open private eq_cost from OrdinaryParityBitWork
open private rangeFrom rangeFrom_spec from OrdinaryRepairBitWork
set_option maxHeartbeats 900000
variable {n : Nat}

private def occupied (v : Nat) : List (EdgeId n) → Bool × Nat
  | [] => (false,1)
  | e::es =>
    let a := cityEq v (label e).1
    let b := cityEq v (label e).2
    if a.1 || b.1 then (true,a.2+b.2+6)
    else let t := occupied v es; (t.1,t.2+a.2+b.2+7)

private def visits (v : Nat) (e : EdgeId n) := v=(label e).1 ∨ v=(label e).2

private theorem occupied_spec (v : Nat) (es : List (EdgeId n)) :
    ((occupied v es).1=true ↔ ∃ e∈es,visits v e) ∧ (occupied v es).2≤1+es.length*(4*v+11) := by
  induction es with
  | nil => simp [occupied]
  | cons e es ih =>
    have a := eq_cost v (label e).1
    have b := eq_cost v (label e).2
    have cond : ((cityEq v (label e).1).1 || (cityEq v (label e).2).1)=true ↔ visits v e := by
      simp [visits,cityEq_spec]
    by_cases hit : visits v e
    · simp only [occupied,cond.mpr hit,if_true,List.length_cons,Nat.succ_mul es.length]
      exact ⟨by simp [hit],by omega⟩
    · have no := Bool.eq_false_iff.mpr (fun z => hit (cond.mp z))
      simp only [occupied,no,Bool.false_eq_true,if_false,List.length_cons,Nat.succ_mul es.length]
      exact ⟨by simpa [hit] using ih.1,by omega⟩

private theorem endpoint_iff (v : Nat) (es : List (EdgeId n)) :
    v ∈ endpoints (edgeList es.toFinset) ↔ ∃ e∈es,visits v e := by
  constructor
  · intro h
    obtain ⟨z,hz,hv⟩ := List.mem_flatMap.mp h
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hz
    exact ⟨e,by simpa using he,by simpa [visits] using hv⟩
  · rintro ⟨e,he,hv⟩
    exact List.mem_flatMap.mpr ⟨label e,List.mem_map.mpr ⟨e,by simpa using he,rfl⟩,
      by simpa [visits] using hv⟩

private def findFree (es : List (EdgeId n)) : List Nat → List Nat × Nat
  | [] => ([],1)
  | v::vs =>
    let t := findFree es vs
    let c := occupied v es
    (if c.1 then t.1 else v::t.1, t.2+c.2+4)

private theorem free_spec (es : List (EdgeId n)) (vs : List Nat) (H : Nat) (room : ∀v∈vs,v≤H) :
    (findFree es vs).1 = vs.filter (fun v => decide (v∉endpoints (edgeList es.toFinset))) ∧
    (findFree es vs).2 ≤ 1+vs.length*(es.length*(4*H+11)+5) := by
  induction vs with
  | nil => simp [findFree]
  | cons v vs ih =>
    have o := occupied_spec v es
    have eq : (occupied v es).1=true ↔ v∈endpoints (edgeList es.toFinset) :=
      o.1.trans (endpoint_iff v es).symm
    have t := ih (fun z hz => room z (.tail _ hz))
    have vb := room v (.head _)
    have b : es.length*(4*v+11)≤es.length*(4*H+11) := by gcongr
    by_cases h : v∈endpoints (edgeList es.toFinset)
    · simp [findFree,eq.mpr h,h,t.1]
      rw [Nat.succ_mul];omega
    · have no := Bool.eq_false_iff.mpr (fun z => h (eq.mp z))
      simp [findFree,no,h,t.1]
      rw [Nat.succ_mul];omega

/-- Recognize the new matching edge in either orientation, in one pass
over the successive pairs of free cities. -/
private def paired (e : EdgeId n) : List Nat → Bool × Nat
  | a::b::xs =>
    let l := (label e).1
    let h := (label e).2
    let la := cityEq l a
    let hb := cityEq h b
    let lb := cityEq l b
    let ha := cityEq h a
    let cost := la.2+hb.2+lb.2+ha.2+9
    if (la.1 && hb.1) || (lb.1 && ha.1) then (true,cost)
    else let t := paired e xs; (t.1,t.2+cost)
  | _ => (false,2)

private theorem pair_cond (e : EdgeId n) (a b : Nat) :
    (((cityEq (label e).1 a).1 && (cityEq (label e).2 b).1) ||
      ((cityEq (label e).1 b).1 && (cityEq (label e).2 a).1)) = true ↔ label e = edge a b := by
  have lt : (label e).1 < (label e).2 := e.property
  simp only [Bool.or_eq_true,Bool.and_eq_true,cityEq_spec,decide_eq_true_eq]
  by_cases order : a≤b
  · simp only [edge,Nat.min_eq_left order,Nat.max_eq_right order,Prod.ext_iff]
    omega
  · have rev : b≤a := by omega
    simp only [edge,Nat.min_eq_right rev,Nat.max_eq_left rev,Prod.ext_iff]
    omega

private theorem paired_spec (e : EdgeId n) (vs : List Nat) :
    ((paired e vs).1=true ↔ label e∈pairs vs) ∧ (paired e vs).2≤2+vs.length*(8*n+17) := by
  induction vs using pairs.induct with
  | case1 a b xs ih =>
    have al := eq_cost (label e).1 a
    have br := eq_cost (label e).2 b
    have bl := eq_cost (label e).1 b
    have ar := eq_cost (label e).2 a
    have l : (label e).1<n := (OrdinaryInitialOptimization.complete n).left e |>.isLt
    have h : (label e).2<n := (OrdinaryInitialOptimization.complete n).right e |>.isLt
    have eq := pair_cond e a b
    by_cases same : label e=edge a b
    · simp only [paired,eq.mpr same,if_true,pairs,List.mem_cons,List.length_cons,
        Nat.succ_mul (xs.length+1),Nat.succ_mul xs.length]
      exact ⟨by simp [same],by omega⟩
    · have no := Bool.eq_false_iff.mpr (fun z => same (eq.mp z))
      simp only [paired,no,Bool.false_eq_true,if_false,pairs,List.mem_cons,same,false_or,
        List.length_cons,Nat.succ_mul (xs.length+1),Nat.succ_mul xs.length]
      exact ⟨ih.1,by omega⟩
  | case2 xs h =>
    cases xs with
    | nil => simp [paired,pairs]
    | cons x xs =>
      cases xs with
      | nil => simp [paired,pairs]
      | cons y ys => exact False.elim (h x y ys rfl)

private def filterEdges (old : List (EdgeId n)) (free : List Nat) : List (EdgeId n) → List (EdgeId n) × Nat
  | [] => ([],1)
  | e::es =>
    let a := OrdinaryFactorLocalWork.member e old
    let b := paired e free
    let t := filterEdges old free es
    (if a.1 || b.1 then e::t.1 else t.1,t.2+a.2*(2*n+2)+b.2+5)

private theorem filtered (old : List (EdgeId n)) (free : List Nat) (ids : List (EdgeId n)) :
    (filterEdges old free ids).1=ids.filter (fun e => decide (e∈old ∨ label e∈pairs free)) ∧
    (filterEdges old free ids).2≤1+ids.length*((8*old.length+1)*(2*n+2)+free.length*(8*n+17)+7) := by
  induction ids with
  | nil => simp [filterEdges]
  | cons e es ih =>
    have a := OrdinaryFactorLocalWork.member_value e old
    have b := paired_spec e free
    have good : ((OrdinaryFactorLocalWork.member e old).1 || (paired e free).1) = decide (e∈old ∨ label e∈pairs free) := by
      apply Bool.eq_iff_iff.mpr
      simp [a,b.1]
    have c := Nat.mul_le_mul_right (2*n+2) (OrdinaryFactorLocalWork.member_cost e old)
    simp only [filterEdges,good,List.filter_cons,ih.1,List.length_cons,Nat.succ_mul es.length]
    exact ⟨True.intro,by omega⟩

/-- The final subset is constructed from a filtered duplicate-free edge
alphabet. Its certificate is erased, so packing it costs no duplicate scan. -/
def one {n : Nat} (old : List (EdgeId n)) : Finset (EdgeId n) × Nat :=
  let vs := rangeFrom 0 n
  let free := findFree old vs.1
  let ids := alphabet n
  let kept := filterEdges old free.1 ids.1
  let nodup : kept.1.Nodup := (filtered old free.1 ids.1).1 ▸ (alphabet_spec n).1.filter _
  (⟨kept.1,nodup⟩,vs.2+free.2+ids.2*(2*n+2)+kept.2+5)

def budget (n : Nat) :=
  (5*n+1)+(1+n*(n^2*(4*n+11)+5))+(n*(12*n+8)+6*n+5)*(2*n+2)+
    (1+n^2*((8*n^2+1)*(2*n+2)+n*(8*n+17)+7))+5

private theorem norm_pairs (vs : List Nat) : (pairs vs).map canonical = pairs vs := by
  induction vs using pairs.induct with
  | case1 a b xs ih => simp only [pairs,List.map_cons,ih]; simp [canonical,edge]
  | case2 xs h =>
    cases xs with
    | nil => rfl
    | cons x xs =>
      cases xs with
      | nil => rfl
      | cons y ys => exact False.elim (h x y ys rfl)

private theorem norm_old (x : Finset (EdgeId n)) : (edgeList x).map canonical = edgeList x := by
  calc
    _ = (edgeList x).map id := List.map_congr_left (fun e he => by
      have h := (edgeList_strict x e he).le
      exact Prod.ext (Nat.min_eq_left h) (Nat.max_eq_right h))
    _ = _ := List.map_id _

theorem one_spec {n : Nat} (old : List (EdgeId n)) (unique : old.Nodup) :
    (one old).1 = completeOne old.toFinset ∧ (one old).2≤budget n := by
  have r := rangeFrom_spec 0 n
  rw [←List.range_eq_range'] at r
  let vs := rangeFrom 0 n
  let f := findFree old vs.1
  have fs := free_spec old (List.range n) n (fun v hv => (List.mem_range.mp hv).le)
  have fv : f.1=uncovered n (edgeList old.toFinset) := by simpa [f,vs,r,uncovered] using fs.1
  have fl : f.1.length≤n := by rw [fv]; exact (List.length_filter_le ..).trans_eq (List.length_range _)
  have ac := alphabet_spec n
  have ol : old.length≤n^2 := by
    rw [← List.toFinset_card_of_nodup unique]
    have sub : old.toFinset ⊆ (alphabet n).1.toFinset := fun e _ => List.mem_toFinset.mpr (ac.2.1 e)
    exact (Finset.card_le_card sub).trans ((List.toFinset_card_of_nodup ac.1).symm ▸ ac.2.2.1)
  have eq := filtered old f.1 (alphabet n).1
  constructor
  · ext e
    change e∈(filterEdges old f.1 (alphabet n).1).1 ↔ e∈_
    rw [eq.1]
    simp only [completeOne,asSet,together,List.map_append,norm_old,norm_pairs,Finset.mem_filter,
      Finset.mem_univ,true_and,List.mem_append,List.mem_filter,ac.2.1 e,
      decide_eq_true_eq,fv,(mem_list old.toFinset e),List.mem_toFinset]
  · have fc : f.2≤1+n*(old.length*(4*n+11)+5) := by simpa [f,vs,r] using fs.2
    have fcb : 1+n*(old.length*(4*n+11)+5)≤1+n*(n^2*(4*n+11)+5) := by gcongr
    have cc : (alphabet n).1.length*((8*old.length+1)*(2*n+2)+f.1.length*(8*n+17)+7)≤
        n^2*((8*n^2+1)*(2*n+2)+n*(8*n+17)+7) := by gcongr; exact ac.2.2.1
    have aa := Nat.mul_le_mul_right (2*n+2) ac.2.2.2
    change vs.2+f.2+(alphabet n).2*(2*n+2)+(filterEdges old f.1 (alphabet n).1).2+5≤_
    have vc : vs.2=5*n+1 := congrArg Prod.snd r
    unfold budget
    omega

end OrdinaryMatchingCompletionBits
#print axioms OrdinaryMatchingCompletionBits.one_spec
