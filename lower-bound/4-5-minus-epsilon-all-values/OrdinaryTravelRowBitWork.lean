import OrdinaryTravelResidualBitWork
import OrdinaryRequestBitWork

/-! Batch selection with one computation of the row length, unary-indexed
lookup of the centre and both neighbours, and a charged transfer plan. -/
namespace OrdinaryTravelRowBitWork
open PathSplice OrdinaryColors OrdinaryTransferMoves OrdinaryTransferRows
  OrdinaryTransferGeometry OrdinaryTravelMoveBitWork
open private slot slot_spec len length_spec from OrdinaryRequestBitWork
open private rangeFrom rangeFrom_spec from OrdinaryRepairBitWork
open private entry entry_spec cityEq cityEq_spec from OrdinaryTourBitWork
open private eq_cost appendCount appended from OrdinaryParityBitWork

private def selected (k : Nat) (i : Fin 5) : List Nat → List Nat × Nat
  | [] => ([],1)
  | j::js =>
    let g := slot k j
    let t := selected k i js
    (if g.1=i then j::t.1 else t.1,g.2+t.2+9)

private theorem selected_spec (k : Nat) (i : Fin 5) (js : List (Fin k)) :
    (selected k i (js.map Fin.val)).1=(js.filter (fun j => decide (group j=i))).map Fin.val ∧
    (selected k i (js.map Fin.val)).2≤1+js.length*(8*k+20) := by
  induction js with
  | nil => simp [selected]
  | cons j js ih =>
    obtain ⟨eq,w⟩ := slot_spec k _ j.isLt
    by_cases h : group j=i <;> simp [selected,eq,h,ih.1,Nat.add_mul] <;> omega

private def getTriple (r : List Nat) (k j : Nat) : Triple × Nat :=
  let check := cityEq (j+1) k
  let a := entry 0 r j
  let b := entry 0 r (if j=0 then k-1 else j-1)
  let c := entry 0 r (if check.1 then 0 else j+1)
  (⟨a.1,b.1,c.1⟩,check.2+a.2+b.2+c.2+8)

private theorem tripl (r : List Nat) (j : Fin r.length) :
    (getTriple r r.length j.val).1=triple r.get j ∧
    (getTriple r r.length j.val).2≤8*r.length+18 := by
  have er (v : Fin r.length) : (entry 0 r v.val).1=r.get v := by
    rw [(entry_spec 0 r v.val).1]; simp [v.isLt,List.get_eq_getElem]
  have a := (entry_spec 0 r j.val).2
  have b := (entry_spec 0 r (before j).val).2
  have c := (entry_spec 0 r (after j).val).2
  have w := eq_cost (j.val+1) r.length
  have lt := j.isLt
  simp only [getTriple,cityEq_spec,decide_eq_true_eq]
  change (⟨(entry 0 r j.val).1,(entry 0 r (before j).val).1,(entry 0 r (after j).val).1⟩ : Triple) = _ ∧
    (cityEq (j.val+1) r.length).2+_+_+_+8 ≤ _
  refine ⟨by simp [er,triple],?_⟩
  change _+(entry 0 r j.val).2+(entry 0 r (before j).val).2+(entry 0 r (after j).val).2+8 ≤ _
  omega

private def triples (r : List Nat) (k : Nat) : List Nat → List Triple × Nat
  | [] => ([],1)
  | j::js =>
    let t := getTriple r k j
    let z := triples r k js
    (t.1::z.1,t.2+z.2+3)

private theorem triples_spec (r : List Nat) (js : List (Fin r.length)) :
    (triples r r.length (js.map Fin.val)).1=js.map (triple r.get) ∧
    (triples r r.length (js.map Fin.val)).2≤1+js.length*(8*r.length+21) := by
  induction js with
  | nil => simp [triples]
  | cons j js ih =>
    have ⟨eq,w⟩ := tripl r j
    simp [triples,eq,ih.1,Nat.add_mul]; omega

private def makeBatch (r : List Nat) (k : Nat) (i : Fin 5) : List Triple × Nat :=
  let js := rangeFrom 0 k
  let pick := selected k i js.1
  let ts := triples r k (if pick.1.isEmpty then [0] else pick.1)
  (ts.1,js.2+pick.2+ts.2+4)

private def batchBound (N : Nat) := (5*N+1)+(1+N*(8*N+20))+(1+N*(8*N+21))+4

private theorem batch_spec (r : List Nat) (i : Fin 5) (h : 3≤r.length) :
    (makeBatch r r.length i).1=(batch h i).map (triple r.get) ∧
    (makeBatch r r.length i).2≤batchBound r.length ∧ (batch h i).length≤r.length := by
  obtain ⟨eq,w⟩ := selected_spec r.length i (List.finRange r.length)
  rw [List.map_coe_finRange] at eq w
  have ra : (rangeFrom 0 r.length).1=List.range r.length := by
    simp [rangeFrom_spec,List.range_eq_range']
  change (selected r.length i (List.range r.length)).1=(ids i).map Fin.val at eq
  have bsz : (batch h i).length≤r.length := by
    simp only [batch]
    split
    · simp; omega
    · simpa only [List.length_finRange] using (List.length_filter_le (fun j : Fin r.length => decide (group j=i)) (List.finRange r.length))
  have indicesEq : (if ((ids (k:=r.length) i).map Fin.val).isEmpty then [0] else (ids (k:=r.length) i).map Fin.val)=(batch h i).map Fin.val := by
    unfold batch; cases hx : ids (k:=r.length) i with
    | nil => rfl
    | cons j js => rfl
  have ⟨te,tw⟩ := triples_spec r (batch h i)
  have size := tw.trans (Nat.add_le_add_left (Nat.mul_le_mul_right (8*r.length+21) bsz) 1)
  rw [List.length_finRange] at w
  simp only [makeBatch,ra,eq,indicesEq,te]
  refine ⟨trivial,?_,bsz⟩
  rw [rangeFrom_spec]
  unfold batchBound
  omega

def rowBits (f : Forest) (r : List Nat) (i : Fin 5) : Move × Nat :=
  let k := len r
  if 3≤k.1 then
    let ts := makeBatch r k.1 i
    let z := runBits f ts.1
    (z.1.getD ⟨f,[]⟩,k.2+ts.2+z.2+8)
  else (⟨f,[]⟩,k.2+6)

def rowBudget (N : Nat) := (1+2*N)+batchBound N+(3+N*(choiceBound N+6))+8

theorem row_spec (f : Forest) (r : List Nat) (i : Fin 5) (N : Nat)
    (city : (cities f).length≤N) (small : r.length≤N) (labels : ∀ a∈r,a≤N) :
    (rowBits f r i).1=step f r i ∧ (rowBits f r i).2≤rowBudget N ∧
    (cities (rowBits f r i).1.out).length=(cities f).length ∧ (rowBits f r i).1.links.length≤N := by
  by_cases h : 3≤r.length
  · have ⟨eq,b,sz⟩ := batch_spec r i h
    let ts := (batch h i).map (triple r.get)
    have tsl : ts.length≤N := by simpa [ts] using sz.trans small
    obtain ⟨er,c,sz'⟩ := run_spec f ts N city (by
      intro t ht; obtain ⟨j,_,rfl⟩ := List.mem_map.mp ht
      exact ⟨labels _ (r.get_mem _ _),labels _ (r.get_mem _ _),labels _ (r.get_mem _ _)⟩)
    have cb := c.trans (Nat.add_le_add_left (Nat.mul_le_mul_right (choiceBound N+6) tsl) 3)
    have bb := b.trans (show batchBound r.length≤batchBound N by unfold batchBound; gcongr)
    simp only [rowBits,length_spec,h,if_true,eq,step,dif_pos h]
    change (runBits f ts).1.getD _ = _ ∧ _ ∧
      (cities ((runBits f ts).1.getD _).out).length=_ ∧ ((runBits f ts).1.getD _).links.length≤N
    refine ⟨congrArg (fun x : Option Move => x.getD ⟨f,[]⟩) er,?_,?_⟩
    · change 1+2*r.length+(makeBatch r r.length i).2+(runBits f ts).2+8≤_
      unfold rowBudget; omega
    · cases z : (runBits f ts).1 with
      | none => exact ⟨rfl,Nat.zero_le _⟩
      | some m => have ⟨l,s⟩ := sz' m z; exact ⟨l,s ▸ tsl⟩
  · simp [rowBits,length_spec,h,step,rowBudget]; omega

end OrdinaryTravelRowBitWork
#print axioms OrdinaryTravelRowBitWork.row_spec
