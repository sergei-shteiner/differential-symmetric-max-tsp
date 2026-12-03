import OrdinaryParityBitWork

/-! Decode a sorted degree-two factor in exactly the cycle and vertex order
used by the tour constructor. The bound also applies to arbitrary edge lists
with bounded endpoints. City comparisons are metered on unary labels. -/
namespace OrdinaryCircuitBitWork
open OrdinaryInitialOptimization OrdinaryColors PathSplice
open private incident other follow circuitsFuel WalkResult WalkResult.departures WalkResult.rest from OrdinaryInitialOptimization
open private cityEq cityEq_spec from OrdinaryTourBitWork
open private eq_cost from OrdinaryParityBitWork

attribute [local instance 2000] instBEqOfDecidableEq

def Bounded (n : Nat) (es : List Edge) := ∀e∈es,e.1≤n ∧ e.2≤n

private def pick (a : Nat) : List Edge → Option Edge × Nat
  | [] => (none,1)
  | e::es =>
    let x := cityEq a e.1
    let y := cityEq a e.2
    if x.1 || y.1 then (some e,x.2+y.2+3)
    else let t := pick a es; (t.1,x.2+y.2+t.2+3)

private theorem picked (a : Nat) (es : List Edge) :
    (pick a es).1=es.find? (incident a) ∧ (pick a es).2≤1+es.length*(4*a+7) := by
  induction es with
  | nil => simp [pick]
  | cons e es ih =>
    have u := eq_cost a e.1
    have v := eq_cost a e.2
    have h : ((cityEq a e.1).1 || (cityEq a e.2).1) = incident a e := by
      apply Bool.eq_iff_iff.mpr
      simp only [cityEq_spec,incident,Bool.or_eq_true,beq_iff_eq,decide_eq_true_eq]
      simp [eq_comm]
    cases hit : incident a e <;>
      simp only [pick,h,hit,List.find?_cons,ih.1,Bool.false_eq_true,if_false,if_true,
        List.length_cons,Nat.succ_mul es.length] <;> exact ⟨by trivial,by omega⟩

private def remove (e : Edge) : List Edge → List Edge × Nat
  | [] => ([],1)
  | g::gs =>
    let x := cityEq e.1 g.1
    let y := cityEq e.2 g.2
    if x.1 && y.1 then (gs,x.2+y.2+3)
    else let t := remove e gs; (g::t.1,x.2+y.2+t.2+4)

private theorem removed (e : Edge) (es : List Edge) (n : Nat) (a : e.1≤n) (b : e.2≤n) :
    (remove e es).1=es.erase e ∧ (remove e es).2≤1+es.length*(4*n+8) := by
  induction es with
  | nil => simp [remove]
  | cons g gs ih =>
    have u := eq_cost e.1 g.1
    have v := eq_cost e.2 g.2
    have h : ((cityEq e.1 g.1).1 && (cityEq e.2 g.2).1)=decide (g=e) := by
      apply Bool.eq_iff_iff.mpr
      simp only [cityEq_spec,Bool.and_eq_true,decide_eq_true_eq,Prod.ext_iff]
      simp only [eq_comm (a:=g.1),eq_comm (a:=g.2)]
    have branch : (g==e) = decide (g=e) := rfl
    by_cases hit : g=e
    · have yes := h.trans (decide_eq_true hit)
      have yup := branch.trans (decide_eq_true hit)
      simp only [remove,yes,if_true,List.erase_cons,yup,List.length_cons,Nat.succ_mul gs.length]
      exact ⟨by trivial,by omega⟩
    · have no := h.trans (decide_eq_false_iff_not.mpr hit)
      have nop := branch.trans (decide_eq_false_iff_not.mpr hit)
      simp only [remove,no,Bool.false_eq_true,if_false,List.erase_cons,nop,ih.1,
        List.length_cons,Nat.succ_mul gs.length]
      exact ⟨by trivial,by omega⟩

private def trail : Nat → Nat → List Edge → (List Nat × List Edge) × Nat
  | 0,_,es => (([],es),2)
  | k+1,a,es =>
    let p := pick a es
    match p.1 with
    | none => (([],es),p.2+3)
    | some e =>
      let dir := cityEq e.1 a
      let z := remove e es
      let t := trail k (if dir.1 then e.2 else e.1) z.1
      ((a::t.1.1,t.1.2),p.2+dir.2+z.2+t.2+6)

def stepBudget (n M : Nat) := 2+M*(4*n+7)+(2*n+2)+M*(4*n+8)+8

private theorem traced (k a : Nat) (es : List Edge) (n M : Nat)
    (room : Bounded n es) (headRoom : a≤n) (cap : es.length≤M) :
    let t := trail k a es
    let ref := follow k a es
    t.1.1=WalkResult.departures ref ∧ t.1.2=WalkResult.rest ref ∧ Bounded n t.1.2 ∧ t.1.2.length≤M ∧
      t.2≤2+k*stepBudget n M := by
  induction k generalizing es a with
  | zero => exact ⟨rfl,rfl,room,cap,by simp [trail]⟩
  | succ k ih =>
    obtain ⟨pe,pc⟩ := picked a es
    have pu := pc.trans (Nat.add_le_add_left (Nat.mul_le_mul cap (by omega : 4*a+7≤4*n+7)) 1)
    cases hit : es.find? (incident a) with
    | none =>
      simp only [trail,pe,hit,follow,Nat.succ_mul k]
      exact ⟨by trivial,by trivial,room,cap,by unfold stepBudget; omega⟩
    | some e =>
      have ⟨ea,eb⟩ := room e (List.mem_of_find?_eq_some hit)
      obtain ⟨eq,c⟩ := removed e es n ea eb
      have uc := c.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ cap) 1)
      have d := eq_cost e.1 a
      have next : other a e ≤ n := by unfold other; split <;> assumption
      have rem : Bounded n (es.erase e) := fun g hg => room g (List.mem_of_mem_erase hg)
      have t := ih (other a e) (es.erase e) rem next ((List.length_erase_le ..).trans cap)
      simp only [trail,pe,hit,follow,cityEq_spec,decide_eq_true_eq,eq,Nat.succ_mul k]
      exact ⟨congrArg (a::·) t.1,t.2.1,t.2.2.1,t.2.2.2.1,by
        have z := t.2.2.2.2
        simp only [other,stepBudget] at z
        unfold stepBudget
        omega⟩

private def loops : Nat → List Edge → List (List Nat) × Nat
  | 0,_ => ([],1)
  | _+1,[] => ([],2)
  | k+1,e::es =>
    let t := trail es.length e.2 es
    let r := loops k t.1.2
    ((e.1::t.1.1)::r.1,t.2+r.2+2*es.length+5)

def budget (n M : Nat) := 2*M+3+M*(M*stepBudget n M+2*M+7)

private theorem loop_spec (k : Nat) (es : List Edge) (n M : Nat)
    (room : Bounded n es) (cap : es.length≤M) :
    (loops k es).1=circuitsFuel k es ∧ (loops k es).2≤2+k*(M*stepBudget n M+2*M+7) := by
  induction k generalizing es with
  | zero => simp [loops,circuitsFuel]
  | succ k ih =>
    cases es with
    | nil => simp [loops,circuitsFuel]
    | cons e es =>
      have sm : es.length≤M := by simp at cap; omega
      have t := traced es.length e.2 es n M (fun g hg => room g (.tail _ hg)) (room e (.head _)).2 sm
      obtain ⟨r,b⟩ := ih _ t.2.2.1 t.2.2.2.1
      have tb := t.2.2.2.2
      have ub := Nat.mul_le_mul_right (stepBudget n M) sm
      change _=_ ∧ (trail es.length e.2 es).2+(loops k (trail es.length e.2 es).1.2).2+2*es.length+5≤_
      constructor
      · change (_::_)::(loops k (trail es.length e.2 es).1.2).1 = (_::_)::circuitsFuel k _
        rw [r,t.1,t.2.1]
      rw [Nat.succ_mul k]
      omega

def circuitsBits (es : List Edge) : List (List Nat) × Nat :=
  let r := loops es.length es
  (r.1,r.2+2*es.length+1)

theorem circuits_spec (es : List Edge) (n M : Nat) (room : Bounded n es) (cap : es.length≤M) :
    (circuitsBits es).1=circuits es ∧ (circuitsBits es).2≤budget n M := by
  obtain ⟨e,b⟩ := loop_spec es.length es n M room cap
  have h := Nat.mul_le_mul_right (M*stepBudget n M+2*M+7) cap
  exact ⟨e,by unfold circuitsBits budget; dsimp only; omega⟩

end OrdinaryCircuitBitWork
#print axioms OrdinaryCircuitBitWork.circuits_spec
