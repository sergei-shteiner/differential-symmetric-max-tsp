import OrdinaryMaskBitWork

/-! Recover the owner and the five-choice assignment requested by a city.
Compute the position, row length and residue modulo three on unary indices.
The returned index includes the original rule for an absent city. -/
namespace OrdinaryRequestBitWork
open OrdinaryTransferGeometry OrdinaryTransferMoves OrdinaryTransferMatchings
open OrdinaryMaskBitWork
open private cityEq cityEq_spec entry entry_spec from OrdinaryTourBitWork
open private eq_cost from OrdinaryParityBitWork

private def position (v : Nat) : List Nat → Option Nat × Nat
  | [] => (none,1)
  | a::as =>
    let eq := cityEq v a
    if eq.1 then (some 0,eq.2+2)
    else let t := position v as; (t.1.map Nat.succ,t.2+eq.2+3)

private theorem positioned (v : Nat) (as : List Nat) :
    (position v as).1=(if v∈as then some (as.indexOf v) else none) ∧
    (position v as).2≤1+as.length*(2*v+5) := by
  induction as with
  | nil => simp [position]
  | cons a as ih =>
    have c := eq_cost v a
    by_cases h : v=a
    · subst a; simp [position,cityEq_spec,Nat.add_mul]; omega
    · by_cases inside : v∈as <;>
        simp [position,cityEq_spec,h,Ne.symm h,ih.1,List.indexOf_cons,inside,Nat.add_mul] <;> omega

private def mod3 : Nat → Fin 3 × Nat
  | 0 => (0,1)
  | k+1 =>
    let t := mod3 k
    (if t.1.val=0 then 1 else if t.1.val=1 then 2 else 0,t.2+5)

private theorem mod3_spec (k : Nat) : (mod3 k).1.val=k%3 ∧ (mod3 k).2=1+5*k := by
  induction k with
  | zero => decide
  | succ k ih =>
    change (if (mod3 k).1.val=0 then (1 : Fin 3) else if (mod3 k).1.val=1 then 2 else 0).val=_ ∧ _
    constructor
    · have z := (mod3 k).1.isLt
      split_ifs <;> norm_num <;> omega
    · change (mod3 k).2+5=_; omega

private def len {T : Type} : List T → Nat × Nat
  | [] => (0,1)
  | _::xs => let t := len xs; (t.1+1,t.2+2)

private theorem length_spec {T : Type} (xs : List T) : len xs=(xs.length,1+2*xs.length) := by
  induction xs with | nil => rfl | cons a as ih => simp [len,ih]; omega

private def slot (k i : Nat) : Fin 5 × Nat :=
  if i=0 then (3,2)
  else
    let atEnd := cityEq (i+1) k
    if atEnd.1 then (4,atEnd.2+3)
    else let t := mod3 i; (⟨t.1.val,by have := t.1.isLt; omega⟩,atEnd.2+t.2+3)

private theorem slot_spec (k i : Nat) (below : i<k) :
    (slot k i).1=group (⟨i,below⟩ : Fin k) ∧ (slot k i).2≤8*k+11 := by
  have cmp := eq_cost (i+1) k
  have md := mod3_spec i
  by_cases z : i=0
  · simp [slot,group,z]
  · by_cases e : i+1=k
    · subst k; simp [slot,group,z,cityEq_spec]; omega
    · simp only [slot,group,if_neg z,cityEq_spec,decide_eq_true_eq,if_neg e]
      exact ⟨Fin.ext md.1,by omega⟩

private def row (r : List Nat) (v : Nat) : Fin 5 × Nat :=
  let p := position v r
  match p.1 with
  | none => (0,p.2+2)
  | some i =>
    let s := len r
    let c := slot s.1 i
    (c.1,p.2+s.2+c.2+3)

private theorem row_spec (r : List Nat) (v : Nat) :
    (row r v).1=rowRequest r v ∧ (row r v).2 ≤ 17+r.length*(2*v+15) := by
  have ⟨er,c⟩ := positioned v r
  by_cases mem : v∈r
  · have below := List.indexOf_lt_length.mpr mem
    have result := slot_spec r.length (r.indexOf v) below
    simp only [row,er,if_pos mem,length_spec,rowRequest,dif_pos mem,result.1]
    exact ⟨True.intro,by nlinarith only [c,result.2]⟩
  · simp only [row,er,if_neg mem,rowRequest,dif_neg mem]
    exact ⟨True.intro,by nlinarith only [c,Nat.zero_le r.length]⟩

def requestBits (rs : List (List Nat)) (v : Nat) : Fin 5 × Nat :=
  let i := owner v rs
  let r := entry [] rs i.1
  let s := row r.1 v
  (s.1,i.2+r.2+s.2+2)

def budget (H R V : Nat) := ownerBudget H R V+2*R+21+V*(2*H+15)

theorem request_spec (rs : List (List Nat)) (v H R V : Nat) (av : v≤H)
    (len : rs.length≤R) (cities : rs.flatten.length≤V) :
    (requestBits rs v).1=request rs (blockOf rs) v ∧ (requestBits rs v).2≤budget H R V := by
  obtain ⟨eq,_,oc⟩ := owner_spec v rs
  let r := (entry [] rs (blockOf rs v)).1
  have ⟨we,wc⟩ := row_spec r v
  have ⟨re,rc⟩ := entry_spec [] rs (blockOf rs v)
  have size : r.length ≤ V := by
    change ((entry [] rs (blockOf rs v)).1).length≤V
    rw [re]
    cases e : rs[blockOf rs v]? with
    | none => simp
    | some x =>
      have mem : x∈rs := List.mem_iff_getElem?.mpr ⟨_,e⟩
      have fits (xs : List (List Nat)) (h : x∈xs) : x.length≤xs.flatten.length := by
        induction xs with
        | nil => simp at h
        | cons a as ih =>
          simp only [List.flatten_cons,List.length_append]
          rcases List.mem_cons.mp h with rfl|e <;> first | omega | exact (ih e).trans (Nat.le_add_left _ _)
      exact (fits rs mem).trans cities
  have no : ownerBudget v rs.length rs.flatten.length ≤ ownerBudget H R V := by unfold ownerBudget; gcongr
  have nc : r.length*(2*v+15)≤V*(2*H+15) := by gcongr
  change r=rs[blockOf rs v]?.getD [] at re
  refine ⟨?_,?_⟩
  · simp only [requestBits,eq,show (entry [] rs (blockOf rs v)).1=r from rfl,we,re,request]
    exact re ▸ we
  · simp only [requestBits,eq,show (entry [] rs (blockOf rs v)).1=r from rfl]
    unfold budget; omega

end OrdinaryRequestBitWork
#print axioms OrdinaryRequestBitWork.request_spec
