import OrdinaryRequestBitWork
import OrdinaryRoundedTableWork

/-! Conditional-expectation assignment for the five-choice tour. Each
edge contribution is scaled by two factors in {0,1,5}; both multiplications
use at most five signed binary additions. The winning prefix is materialized
once and accessed by measured list lookup. -/
namespace OrdinaryAssignmentBitWork
open OrdinaryTourBitWork
open CenterBitDistances (Number zero val width plus plus_spec)
open OrdinaryTransferAssignment (State unit term changeAt)
open OrdinaryTransferMatchings (blockOf)
open OrdinaryTransferGeometry (request)
open private cityEq cityEq_spec best_spec_bits entry entry_spec from OrdinaryTourBitWork
open private eq_cost appendCount appended from OrdinaryParityBitWork
open private table_size from OrdinaryTransferAssignment
open private assignment from OrdinaryTransferTours

private def leq : Nat → Nat → Bool × Nat
  | 0,_ => (true,2)
  | _+1,0 => (false,2)
  | a+1,b+1 => let t := leq a b; (t.1,t.2+2)

private theorem leq_spec (a b : Nat) : (leq a b).1=decide (a≤b) ∧ (leq a b).2≤2*(a+1) := by
  induction a generalizing b with
  | zero => simp [leq]
  | succ a ih =>
    cases b with
    | zero => simp [leq]
    | succ b => obtain ⟨eq,c⟩ := ih b; simp [leq,eq]; omega

private def mult (rs : List (List Nat)) (xs : List (Fin 5)) (j : Nat) (i : Fin 5) (v : Nat) :=
  let b := OrdinaryMaskBitWork.owner v rs
  let want := OrdinaryRequestBitWork.requestBits rs v
  let prior := entry (0 : Fin 5) xs b.1
  let current := cityEq b.1 j
  let selected := if current.1 then i else prior.1
  let equal := cityEq selected.val want.1.val
  let seen := leq b.1 j
  (if seen.1 then (if equal.1 then 5 else 0) else 1,
    b.2+want.2+prior.2+current.2+equal.2+seen.2+5)

private def state (xs : List (Fin 5)) (j : Nat) (i : Fin 5) :=
  changeAt (OrdinaryTransferAssignment.read xs) j i

def unitBudget (n : Nat) :=
  OrdinaryMaskBitWork.ownerBudget n n n+OrdinaryRequestBitWork.budget n n n+6*n+23

private theorem mult_spec (rs : List (List Nat)) (xs : List (Fin 5)) (j n : Nat) (i : Fin 5) (v : Nat)
    (rsSize : rs.length≤n) (cities : rs.flatten.length≤n) (xsSize : xs.length≤n) (vSize : v≤n) :
    ((mult rs xs j i v).1 : Int) = unit (blockOf rs) (request rs (blockOf rs)) (state xs j i) (j+1) v ∧
    (mult rs xs j i v).1≤5 ∧ (mult rs xs j i v).2≤unitBudget n := by
  have ⟨b,bl,bc⟩ := OrdinaryMaskBitWork.owner_spec v rs
  have ⟨w,wc⟩ := OrdinaryRequestBitWork.request_spec rs v n n n vSize rsSize cities
  let owner := OrdinaryMaskBitWork.owner v rs
  let want := OrdinaryRequestBitWork.requestBits rs v
  let saved := entry (0 : Fin 5) xs owner.1
  let selected := if (cityEq owner.1 j).1 then i else saved.1
  have ⟨eqLook,ec⟩ := entry_spec (0 : Fin 5) xs owner.1
  have sel : selected=state xs j i (blockOf rs v) := by
    simp only [selected,cityEq_spec,decide_eq_true_eq,saved,owner,b,state,changeAt,
      (entry_spec (0 : Fin 5) xs (blockOf rs v)).1,OrdinaryTransferAssignment.read]
  have cmp := eq_cost owner.1 j
  have eq := eq_cost selected.val want.1.val
  have le := (leq_spec owner.1 j).2
  have sw := selected.isLt
  have cap : OrdinaryMaskBitWork.ownerBudget v rs.length rs.flatten.length ≤
      OrdinaryMaskBitWork.ownerBudget n n n := by unfold OrdinaryMaskBitWork.ownerBudget; gcongr
  have lab : owner.1≤n := bl.trans rsSize
  change _ ∧ _ ∧ owner.2+want.2+saved.2+(cityEq owner.1 j).2+(cityEq selected.val want.1.val).2+
    (leq owner.1 j).2+5≤unitBudget n
  refine ⟨?_,?_,?_⟩
  · have eqFin : selected.val=want.1.val ↔ selected=want.1 := Fin.ext_iff.symm
    change ((if (leq owner.1 j).1 then (if (cityEq selected.val want.1.val).1 then 5 else 0) else 1 : Nat) : Int)=_
    simp only [(leq_spec ..).1,cityEq_spec,decide_eq_true_eq,eqFin,sel,unit,Nat.lt_succ_iff]
    change owner.1=blockOf rs v at b
    change want.1=request rs (blockOf rs) v at w
    rw [b,w]; simp only [←Fin.ext_iff]; split_ifs <;> rfl
  · dsimp only [mult]; split_ifs <;> decide
  · change owner.2≤_ at bc; change want.2≤_ at wc; change saved.2≤_ at ec
    unfold unitBudget; omega

private def scoreBits (m : Matrix) (rs : List (List Nat)) (xs : List (Fin 5)) (j : Nat) (i : Fin 5) :
    List (Nat×Nat) → Number × Nat
  | [] => (zero,1)
  | e::es =>
    let a := mult rs xs j i e.1
    let b := mult rs xs j i e.2
    let v := read m e.1 e.2
    let x := OrdinaryRoundedTableWork.scale v.1 a.1
    let y := OrdinaryRoundedTableWork.scale x.1 b.1
    let tail := scoreBits m rs xs j i es
    let z := plus y.1 tail.1
    (z.1,a.2+b.2+v.2+x.2+y.2+tail.2+z.2+8)

def perEdge (n B L : Nat) :=
  2*unitBudget n+4*n+10*(24*(B+10)+8)+24*(B+10+L)+20

private theorem score_spec (m : Matrix) {n B : Nat} (fits : Fits m n B) (rs : List (List Nat))
    (rsSize : rs.length≤n) (cities : rs.flatten.length≤n)
    (xs : List (Fin 5)) (xsSize : xs.length≤n) (j : Nat) (i : Fin 5)
    (es : List (Nat×Nat)) (L : Nat) (size : es.length≤L) (labels : ∀e∈es,e.1≤n ∧ e.2≤n) :
    val (scoreBits m rs xs j i es).1 = OrdinaryTransferAssignment.score (blockOf rs) (request rs (blockOf rs))
      (fun e => weights m e.1 e.2) (state xs j i) (j+1) es ∧
    width (scoreBits m rs xs j i es).1≤B+10+es.length ∧
    (scoreBits m rs xs j i es).2≤1+es.length*perEdge n B L := by
  induction es with
  | nil => simp [scoreBits,OrdinaryTransferAssignment.score,zero,val,width,RationalBitPreparation.value]
  | cons e es ih =>
    have ⟨er,sz,c⟩ := ih (by simp at size;omega) (fun t m => labels t (.tail _ m))
    let a := mult rs xs j i e.1
    let b := mult rs xs j i e.2
    let v := read m e.1 e.2
    let x := OrdinaryRoundedTableWork.scale v.1 a.1
    let y := OrdinaryRoundedTableWork.scale x.1 b.1
    let t := scoreBits m rs xs j i es
    have ⟨av,aw,ac⟩ := mult_spec rs xs j n i e.1 rsSize cities xsSize (labels e (.head _)).1
    have ⟨bv,bw,bc⟩ := mult_spec rs xs j n i e.2 rsSize cities xsSize (labels e (.head _)).2
    have ⟨ww,rc⟩ := read_bound m fits e.1 e.2
    have ⟨xv,xw,xc⟩ := OrdinaryRoundedTableWork.scale_spec v.1 a.1 B ww
    have ⟨yv,yw,yc⟩ := OrdinaryRoundedTableWork.scale_spec x.1 b.1 (B+5) (xw.trans (Nat.add_le_add_left aw B))
    have yWidth : width y.1≤B+10 := yw.trans (by change B+5+b.1≤_; dsimp only [b]; omega)
    have ⟨zv,zw,zc⟩ := plus_spec y.1 t.1 (B+10+es.length) (yWidth.trans (Nat.le_add_right ..)) sz
    change (a.1 : Int)=_ at av; change (b.1 : Int)=_ at bv
    change val x.1=_ at xv; change val y.1=_ at yv
    change val t.1=_ at er
    refine ⟨zv.trans ?_,by simpa only [List.length_cons,Nat.add_assoc] using zw,?_⟩
    · simp only [er,yv,xv,av,bv,OrdinaryTransferAssignment.score,List.map_cons,List.sum_cons,term]
      change _*( _*weights m e.1 e.2)+_ = _; ring
    · change a.2+b.2+v.2+x.2+y.2+t.2+(plus y.1 t.1).2+8≤_
      change a.2≤_ at ac; change b.2≤_ at bc; change v.2≤_ at rc
      change x.2≤_ at xc; change y.2≤_ at yc; change t.2≤_ at c
      change a.1≤5 at aw; change b.1≤5 at bw
      have ex : a.1*(24*(B+a.1)+8)≤5*(24*(B+10)+8) := Nat.mul_le_mul aw (by omega)
      have ey : b.1*(24*(B+5+b.1)+8)≤5*(24*(B+10)+8) := Nat.mul_le_mul bw (by omega)
      have tail : es.length≤L := by simp at size; omega
      simp only [List.length_cons,Nat.add_mul,Nat.one_mul]
      unfold perEdge at *; omega

def roundBound (n B L : Nat) :=
  6*((1+L*perEdge n B L)+40*(B+10+L+1)+2)+2*n+5

def table (m : Matrix) (rs : List (List Nat)) (es : List (Nat×Nat)) : Nat → List (Fin 5) × Nat
  | 0 => ([],1)
  | j+1 =>
    let chosen := table m rs es j
    let gain := fun i => scoreBits m rs chosen.1 j i es
    let best := bestBits gain (0 : Fin 5) (List.finRange 5)
    let out := appendCount chosen.1 [best.item]
    (out.1,chosen.2+best.work+out.2+4)

theorem table_spec (m : Matrix) {n B : Nat} (fit : Fits m n B) (rs : List (List Nat))
    (rsSize : rs.length≤n) (cities : rs.flatten.length≤n) (es : List (Nat×Nat))
    (L : Nat) (sz : es.length≤L) (labels : ∀e∈es,e.1≤n ∧ e.2≤n) (k : Nat) (lim : k≤n) :
    (table m rs es k).1=OrdinaryTransferAssignment.table (blockOf rs) (request rs (blockOf rs))
      (fun e => weights m e.1 e.2) es k ∧ (table m rs es k).2≤1+k*roundBound n B L := by
  induction k with
  | zero => simp [table,OrdinaryTransferAssignment.table]
  | succ j ih =>
    obtain ⟨eq,c⟩ := ih (by omega)
    let xs := (table m rs es j).1
    have length' : xs.length=j := (congrArg List.length eq).trans (table_size ..)
    let gain := fun i => scoreBits m rs xs j i es
    let value := fun i => OrdinaryTransferAssignment.score (blockOf rs) (request rs (blockOf rs))
      (fun e => weights m e.1 e.2) (state xs j i) (j+1) es
    have correct (i : Fin 5) : val (gain i).1=value i ∧ width (gain i).1≤B+10+L ∧
        (gain i).2≤1+L*perEdge n B L := by
      obtain ⟨er,sz',w⟩ := score_spec m fit rs rsSize cities xs (by omega) j i es L sz labels
      exact ⟨er,sz'.trans (by omega),w.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ sz) 1)⟩
    have best := best_spec_bits gain value 0 (List.finRange 5) (B+10+L) (1+L*perEdge n B L)
      (fun i _ => correct i)
    have cost := best.2.2
    rw [List.length_finRange] at cost
    change (appendCount xs [(bestBits gain 0 _).item]).1 = _ ∧
      (table m rs es j).2+(bestBits gain 0 _).work+(appendCount xs [_]).2+4≤_
    rw [appended]
    refine ⟨?_,?_⟩
    · simp only [OrdinaryTransferAssignment.table,best.1,value,state,xs,eq]
    · rw [length',Nat.add_mul,Nat.one_mul]
      unfold roundBound at *; omega

theorem assignment_spec (m : Matrix) {n B : Nat} (fit : Fits m n B)
    (rs : List (List Nat)) (rsSize : rs.length≤n) (cities : rs.flatten.length≤n)
    (es : List (Nat×Nat)) (edges : es.length≤n) (labels : ∀e∈es,e.1≤n ∧ e.2≤n) :
    (table m rs es rs.length).1=assignment (weights m) rs es ∧ (table m rs es rs.length).2≤1+n*roundBound n B n := by
  have ⟨er,c⟩ := table_spec m fit rs rsSize cities es n edges labels rs.length rsSize
  exact ⟨er,c.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ rsSize) 1)⟩

end OrdinaryAssignmentBitWork
#print axioms OrdinaryAssignmentBitWork.table_spec
#print axioms OrdinaryAssignmentBitWork.assignment_spec
