import OrdinaryTravelMoveBitWork
import OrdinaryFactorCompletionBits

/-! Measured decoding of an ordered list of partial degree-two edges.
The partial factor invariant bounds the total length of every intermediate
forest; a splice therefore copies at most polynomially many list cells. -/
namespace OrdinaryFactorDecodeBits
open TourAlgorithm PathSplice OrdinaryColors OrdinaryDegreeTwoDecode OrdinaryTwoColors TransferCycleClasses
open private cityEq cityEq_spec from OrdinaryTourBitWork
open private eq_cost from OrdinaryParityBitWork
open private path path_spec from OrdinaryForestFinishWork
open private takeBits taken finish finishRef finished jumpBound component_count from OrdinaryTravelMoveBitWork
open private atEnd from OrdinaryDegreeTwoDecode
open private take_sound from OrdinaryTwoColors

private def insertEdge (e : Edge) (c : Class) : Class × Nat :=
  let first := takeBits e.1 c.paths
  match first.1 with
  | none => (c,first.2+2)
  | some (p,ps) =>
    let a := cityEq e.2 p.first
    let b := cityEq e.2 p.last
    let init := first.2+a.2+b.2+7
    if a.1 || b.1 then let r := path p; (⟨ps,r.1::c.cycles⟩,init+r.2+3)
    else
      let step := finish e.1 e.2 p ps true
      (match step.1 with | none => c | some (_,f) => ⟨f,c.cycles⟩,init+step.2+3)

def insertBudget (n : Nat) := (1+n*(4*n+11))+4*n+20+(1+n*(4*n+11)+10*n+32)

private theorem insert_spec (e : Edge) (c : Class) (n : Nat) (left : e.1≤n) (right : e.2≤n)
    (cap : (cities c.paths).length≤n) :
    (insertEdge e c).1=add e c ∧ (insertEdge e c).2 ≤ insertBudget n := by
  obtain ⟨eq,b⟩ := taken e.1 c.paths
  have room := (component_count c.paths).trans cap
  have cost : (takeBits e.1 c.paths).2≤1+n*(4*n+11) := b.trans (by gcongr)
  cases h : takePath e.1 c.paths with
  | none => simp [insertEdge,eq,h,add,insertBudget]; omega
  | some pps =>
    obtain ⟨p,ps⟩ := pps
    obtain ⟨_,perm⟩ := take_sound _ _ _ _ h
    have len := (perm.flatMap_right Path.vertices).length_eq
    change (p.vertices++cities ps).length=(cities c.paths).length at len
    rw [List.length_append] at len
    have acc := eq_cost e.2 p.first
    have acd := eq_cost e.2 p.last
    have cmp : ((cityEq e.2 p.first).1||(cityEq e.2 p.last).1)=atEnd e.2 p := by
      apply Bool.eq_iff_iff.mpr; simp [cityEq_spec,atEnd]
    obtain ⟨ep,bp,_⟩ := path_spec p
    obtain ⟨ew,bw,_⟩ := finished e.1 e.2 n p ps true left right (by omega)
    cases hit : atEnd e.2 p with
    | true =>
      simp only [insertEdge,eq,h,cmp,hit,if_true,ep,add]
      exact ⟨True.intro,by unfold insertBudget; omega⟩
    | false =>
      simp only [insertEdge,eq,h,cmp,hit,Bool.false_eq_true,if_false,ew,finishRef,add]
      constructor
      · cases q : takePath e.2 ps with
        | none => rfl
        | some z => rcases z with ⟨q,rest⟩; rfl
      · unfold insertBudget jumpBound at *
        omega

private def singles (v : Nat) : Nat → Forest × Nat
  | 0 => ([],1)
  | k+1 => let t := singles (v+1) k; (.single v::t.1,t.2+6)

private theorem singles_spec (v k : Nat) :
    singles v k=((List.range' v k).map Path.single,6*k+1) := by
  induction k generalizing v with
  | zero => simp [singles]
  | succ k ih => simp [singles,ih,List.range'_succ]; omega

def decodeBits (n : Nat) : List Edge → Class × Nat
  | [] => let seed := singles 0 n; (⟨seed.1,[]⟩,seed.2+2)
  | e::es =>
    let t := decodeBits n es
    let a := insertEdge e t.1
    (a.1,t.2+a.2+3)

theorem decode_spec (n : Nat) (es : List Edge) (valid : ∀e∈es,e.1<e.2 ∧ e.2<n)
    (partialDegree : ∀ v,(endpoints es).count v≤2) :
    (decodeBits n es).1=decode n es ∧ (decodeBits n es).2≤6*n+3+es.length*(insertBudget n+3) := by
  induction es with
  | nil => simp [decodeBits,decode,singles_spec,←List.range_eq_range']
  | cons e es ih =>
    have tail (g) (hg : g∈es) := valid g (.tail e hg)
    have deg (v) : (endpoints es).count v ≤ 2 := by
      have h := partialDegree v
      change ([e.1,e.2] ++ endpoints es).count v≤2 at h
      rw [List.count_append] at h; omega
    obtain ⟨er,bc⟩ := ih tail deg
    obtain ⟨span,_,_⟩ := built n es tail deg
    have all := span.length_eq.trans (List.length_range n)
    change (cities (decode n es).paths++(decode n es).cycles.flatten).length=n at all
    rw [List.length_append] at all
    have ep := valid e (.head _)
    obtain ⟨ex,cc⟩ := insert_spec e (decode n es) n (by omega) ep.2.le (by omega)
    simp only [decodeBits,er,ex,decode,List.length_cons,Nat.succ_mul es.length]
    exact ⟨True.intro,by omega⟩

open OrdinaryInitialOptimization
open private decoded_valid decoded_cap from OrdinaryFactorCompletion

theorem partial_two {n : Nat} (x : Finset (EdgeId n)) (degree : OrdinaryFactorLocalSearch.Partial 2 x) :
    (decodeBits n (edgeList x)).1=decode n (edgeList x) ∧
    (decodeBits n (edgeList x)).2≤6*n+3+(edgeList x).length*(insertBudget n+3) :=
  decode_spec n (edgeList x) (fun _ h => decoded_valid x h) (decoded_cap x degree)

end OrdinaryFactorDecodeBits
#print axioms OrdinaryFactorDecodeBits.partial_two
