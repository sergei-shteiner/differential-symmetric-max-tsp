import OrdinaryTravelBitWork
import OrdinaryAbsorbBitWork
import OrdinaryAssignmentBitWork

/-! The exterior transfer candidate from its cover rows, ordinary matching
and cross-block matching. Includes construction of the initial forest,
the assignment, the certified edge list, both absorptions and the final
selection between the four forests and the default order. -/
namespace OrdinaryExteriorBitWork
open PathSplice OrdinaryTourBitWork OrdinaryColors OrdinaryTwoColors OrdinaryTransferGeometry
  OrdinaryTransferMatchings OrdinaryTransferTours
open private assignment certified candidates from OrdinaryTransferTours
open private table_size from OrdinaryTransferAssignment
open private len length_spec from OrdinaryRequestBitWork
open private appendCount appended from OrdinaryParityBitWork
open private splitUnit ownerBudget from OrdinaryAbsorbBitWork

private def accepted (rs : List (List Nat)) (keys : List (Fin 5)) (v : Nat) : Bool × Nat :=
  let s := OrdinaryTravelBitWork.plan rs keys [v]
  let t := OrdinaryRequestBitWork.requestBits rs v
  (decide (s.1=t.1),s.2+t.2+8)

private def perEnd (n : Nat) :=
  OrdinaryTravelBitWork.planBudget n+OrdinaryRequestBitWork.budget n n n+8

private theorem accepted_spec (rs : List (List Nat)) (keys : List (Fin 5)) (v n : Nat)
    (vn : v≤n) (rows : rs.length≤n) (size : rs.flatten.length≤n) (ks : keys.length≤n) :
    ((accepted rs keys v).1=true ↔ OrdinaryTransferAssignment.read keys (blockOf rs v)=request rs (blockOf rs) v) ∧
    (accepted rs keys v).2 ≤ perEnd n := by
  obtain ⟨le,lw⟩ := OrdinaryTravelBitWork.plan_spec rs keys [v] n vn rows size ks
  obtain ⟨re,rw⟩ := OrdinaryRequestBitWork.request_spec rs v n n n vn rows size
  change _=OrdinaryTransferAssignment.read keys (blockOf rs v) at le
  simp only [accepted,le,re,decide_eq_true_eq,iff_self,true_and]
  unfold perEnd; omega

def certifiedBits (rs : List (List Nat)) (keys : List (Fin 5)) : List Edge → List Edge × Nat
  | [] => ([],1)
  | e::es =>
    let a := accepted rs keys e.1
    let b := accepted rs keys e.2
    let t := certifiedBits rs keys es
    (if a.1 && b.1 then e::t.1 else t.1,a.2+b.2+t.2+6)

theorem certified_spec (rs : List (List Nat)) (keys : List (Fin 5)) (es : List Edge) (n : Nat)
    (ends : ∀e∈es,e.1≤n ∧ e.2≤n) (rows : rs.length≤n) (size : rs.flatten.length≤n) (ks : keys.length≤n) :
    (certifiedBits rs keys es).1=certified rs (OrdinaryTransferAssignment.read keys) es ∧
    (certifiedBits rs keys es).2≤1+es.length*(2*perEnd n+6) := by
  induction es with
  | nil => simp [certifiedBits,certified]
  | cons e es ih =>
    obtain ⟨a,b⟩ := ends e (.head _)
    obtain ⟨ea,wa⟩ := accepted_spec rs keys e.1 n a rows size ks
    obtain ⟨eb,wb⟩ := accepted_spec rs keys e.2 n b rows size ks
    obtain ⟨eq,w⟩ := ih (fun t ht => ends t (.tail _ ht))
    simp only [certifiedBits,Bool.and_eq_true,ea,eb,eq,certified,List.filter_cons,
      decide_eq_true_eq,List.length_cons,Nat.add_mul,Nat.one_mul]
    exact ⟨trivial,by omega⟩

private def matching : List Edge → Forest × Nat
  | [] => ([],1)
  | e::es => let t := matching es; (.chain e.1 [] e.2::t.1,t.2+5)

private theorem matching_spec (es : List Edge) :
    (matching es).1=matchForest es ∧ (matching es).2≤1+5*(cities (matchForest es)).length := by
  induction es with
  | nil => simp [matching,matchForest,cities]
  | cons e es ih =>
    simp only [matching,matchForest,List.map_cons,List.map_nil] at *
    change _ ∧ _ ≤ 1+5*((Path.chain e.1 [] e.2).vertices++cities _).length
    simp only [ih.1,List.length_append,Path.vertices,Path.first,Path.tail,List.nil_append,List.length_cons,List.length_nil]
    exact ⟨trivial,by omega⟩

private def flatten (rs : List (List Nat)) : List Nat × Nat :=
  match rs with
  | [] => ([],1)
  | r::xs =>
    let t := flatten xs
    let a := appendCount r t.1
    (a.1,t.2+a.2+3)

private theorem flattened (rs : List (List Nat)) :
    flatten rs=(rs.flatten,1+2*rs.flatten.length+4*rs.length) := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp [flatten,ih,appended,Nat.mul_add]; omega

def raw (m : Matrix) (rs : List (List Nat)) (mat ext : List Edge) : List Nat × Nat :=
  let k := len rs
  let keys := OrdinaryAssignmentBitWork.table m rs ext k.1
  let es := certifiedBits rs keys.1 ext
  let f := matching mat
  let z := OrdinaryTravelBitWork.travelBits (OrdinaryTravelBitWork.plan rs keys.1) f.1 rs
  let b := OrdinaryAbsorbBitWork.absorb z.1.blue es.1
  let vs := flatten rs
  let t := OrdinaryForestFinishWork.finishBits m vs.1 [z.1.red,z.1.red,b.1.1,b.1.2]
  (t.1,k.2+keys.2+es.2+f.2+z.2+b.2+vs.2+t.2+16)

def budget (n B : Nat) :=
  (1+2*n)+(1+n*OrdinaryAssignmentBitWork.roundBound n B n)+(1+n*(2*perEnd n+6))+(1+5*n)+
  OrdinaryTravelBitWork.workBound n+OrdinaryAbsorbBitWork.budget n n+(1+6*n)+
  OrdinaryForestFinishWork.finishBound n B 4+16

theorem raw_spec (m : Matrix) {n B : Nat} (fit : Fits m n B) (rs : List (List Nat)) (mat ext : List Edge)
    (rows : rs.length≤n) (size : rs.flatten.length≤n) (labels : ∀u∈rs.flatten,u≤n)
    (medges : (cities (matchForest mat)).length≤n) (edges : ext.length≤n) (ends : ∀e∈ext,e.1≤n ∧ e.2≤n)
    (simple : rs.flatten.Nodup) (long : ∀r∈rs,3≤r.length) (avail : ∀u∈rs.flatten,available (matchForest mat) u) :
    (raw m rs mat ext).1=OrdinaryTransferTours.raw (weights m) rs mat ext ∧
    (raw m rs mat ext).2≤budget n B ∧ (raw m rs mat ext).1.length≤n := by
  let K := OrdinaryAssignmentBitWork.table m rs ext rs.length
  have ⟨ke,kw⟩ := OrdinaryAssignmentBitWork.assignment_spec m fit rs rows size ext edges ends
  change K.1=assignment (weights m) rs ext at ke
  change K.2≤_ at kw
  have ks : K.1.length≤n := by rw [ke]; exact (table_size ..).le.trans rows
  let es := certifiedBits rs K.1 ext
  obtain ⟨ee,ew⟩ := certified_spec rs K.1 ext n ends rows size ks
  change es.1=_ at ee
  change es.2≤_ at ew
  have ew' := ew.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ edges) 1)
  have ss : es.1.length≤n := by rw [ee]; exact (List.length_filter_le _ _).trans edges
  have els (e : Edge) (he : e∈es.1) : e.1≤n ∧ e.2≤n := by rw [ee] at he; exact ends e (List.mem_filter.mp he).1
  have ⟨me,mw⟩ := matching_spec mat
  let p := OrdinaryTravelBitWork.plan rs K.1
  let z := OrdinaryTravelBitWork.travelBits p (matchForest mat) rs
  have ⟨ze,zw⟩ := OrdinaryTravelBitWork.whole rs K.1 (matchForest mat) n medges rows size labels ks
  change z.1=_ at ze
  change z.2≤_ at zw
  have covers := OrdinaryTransferGeometry.travel_spec (planFor (blockOf rs) (OrdinaryTransferAssignment.read K.1)) (matchForest mat) rs simple long avail
  have red : (cities z.1.red).length≤n := by rw [ze]; exact covers.red_cities.length_eq.le.trans medges
  have blue := covers.blue_cities
  rw [←ze] at blue
  have blueSize := blue.length_eq.le.trans size
  let b := OrdinaryAbsorbBitWork.absorb z.1.blue es.1
  obtain ⟨be,one,two,bw⟩ := OrdinaryAbsorbBitWork.absorb_spec z.1.blue es.1 n blueSize
    (fun u hu => labels u (blue.mem_iff.mp hu)) els
  change b.1=_ at be
  change (cities b.1.1).length=_ at one
  change (cities b.1.2).length=_ at two
  change b.2≤_ at bw
  have bw' := bw.trans (show OrdinaryAbsorbBitWork.budget n es.1.length≤OrdinaryAbsorbBitWork.budget n n by
    unfold OrdinaryAbsorbBitWork.budget splitUnit; gcongr)
  let fs := [z.1.red,z.1.red,b.1.1,b.1.2]
  let out := OrdinaryForestFinishWork.finishBits m rs.flatten fs
  obtain ⟨te,tw,sz⟩ := OrdinaryForestFinishWork.finish_spec m n B fit rs.flatten size fs (by
    intro f hf; simp [fs] at hf
    rcases hf with rfl|rfl|rfl <;> first | exact red | exact one.le.trans blueSize | exact two.le.trans blueSize)
  change out.1=_ at te
  change out.2≤OrdinaryForestFinishWork.finishBound n B 4 at tw
  change out.1.length≤n at sz
  have same : out.1=OrdinaryTransferTours.raw (weights m) rs mat ext := by
    rw [te]; unfold fs; rw [be,ee,ze,ke]; rfl
  simp only [raw,length_spec,me,flattened]
  change out.1=_ ∧ (1+2*rs.length)+K.2+es.2+(matching mat).2+z.2+b.2+
    (1+2*rs.flatten.length+4*rs.length)+out.2+16≤_ ∧ out.1.length≤n
  exact ⟨same,by unfold budget; omega,sz⟩

end OrdinaryExteriorBitWork
#print axioms OrdinaryExteriorBitWork.certified_spec
#print axioms OrdinaryExteriorBitWork.raw_spec
