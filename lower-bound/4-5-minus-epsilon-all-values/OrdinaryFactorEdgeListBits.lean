import OrdinaryFactorDecodeBits
import Mathlib.Data.List.Sort

/-! Deterministically recover the sorted representation used by the
cycle decoder from an arbitrary duplicate-free list of selected edges. -/
namespace OrdinaryFactorEdgeListBits
open OrdinaryInitialOptimization PathSplice OrdinaryColors
open private cityEq cityEq_spec from OrdinaryTourBitWork
open private eq_cost from OrdinaryParityBitWork
variable {n : Nat}

def leNat : Nat → Nat → Bool × Nat
  | 0,_ => (true,2)
  | _+1,0 => (false,2)
  | a+1,b+1 => let t := leNat a b; (t.1,t.2+3)

theorem le_spec (a b : Nat) : ((leNat a b).1=true ↔ a≤b) ∧ (leNat a b).2≤3*a+2 := by
  induction a generalizing b with
  | zero => simp [leNat]
  | succ a ih =>
    cases b with
    | zero => simp [leNat]
    | succ b =>
      have h := ih b
      simp only [leNat,h.1,Nat.succ_le_succ_iff]
      exact ⟨True.intro,by omega⟩

private def before (e g : EdgeId n) : Bool × Nat :=
  let a := leNat ((label e).1+1) (label g).1
  let b := cityEq (label e).1 (label g).1
  let c := leNat (label e).2 (label g).2
  (a.1 || (b.1 && c.1),a.2+b.2+c.2+7)

private theorem before_spec (e g : EdgeId n) : ((before e g).1=true ↔ e≤g) ∧ (before e g).2≤8*n+20 := by
  obtain ⟨ha,wa⟩ := le_spec ((label e).1+1) (label g).1
  obtain ⟨hc,wc⟩ := le_spec (label e).2 (label g).2
  have wb := eq_cost (label e).1 (label g).1
  have l : (label e).1<n := (complete n).left e |>.isLt
  have h : (label e).2<n := (complete n).right e |>.isLt
  constructor
  · simp only [before,Bool.or_eq_true,Bool.and_eq_true,ha,hc,cityEq_spec,decide_eq_true_eq]
    change _ ↔ toLex (ofLex e.val)≤toLex (ofLex g.val)
    rw [Prod.Lex.le_iff]
    simp [label,complete,Fin.ext_iff]; rfl
  · unfold before; dsimp only; omega

private def ins (e : EdgeId n) : List (EdgeId n) → List (EdgeId n) × Nat
  | [] => ([e],3)
  | a::as =>
    let c := before e a
    if c.1 then (e::a::as,c.2+4)
    else let t := ins e as; (a::t.1,t.2+c.2+5)

private theorem ins_spec (e : EdgeId n) (xs : List (EdgeId n)) :
    (ins e xs).1=List.orderedInsert (·≤·) e xs ∧ (ins e xs).2≤3+xs.length*(8*n+25) := by
  induction xs with
  | nil => simp [ins,List.orderedInsert]
  | cons a as ih =>
    have h := before_spec e a
    by_cases b : e≤a
    · simp [ins,h.1.mpr b,List.orderedInsert,b]
      rw [Nat.succ_mul]; omega
    · have no := Bool.eq_false_iff.mpr (fun z => b (h.1.mp z))
      simp [ins,no,List.orderedInsert,b,ih.1]
      rw [Nat.succ_mul]; omega

private def sort : List (EdgeId n) → List (EdgeId n) × Nat
  | [] => ([],1)
  | a::as =>
    let t := sort as
    let h := ins a t.1
    (h.1,t.2+h.2+3)

private theorem sort_spec (xs : List (EdgeId n)) (M : Nat) (len : xs.length≤M) :
    (sort xs).1=xs.insertionSort (·≤·) ∧ (sort xs).2≤1+xs.length*(6+M*(8*n+25)) := by
  induction xs with
  | nil => simp [sort,List.insertionSort]
  | cons a as ih =>
    have room : as.length≤M := (Nat.le_succ _).trans len
    obtain ⟨er,bc⟩ := ih room
    obtain ⟨ea,ba⟩ := ins_spec a (as.insertionSort (·≤·))
    rw [List.length_insertionSort] at ba
    have budget := Nat.mul_le_mul_right (8*n+25) room
    simp only [sort,er,ea,List.insertionSort,List.length_cons,Nat.succ_mul as.length]
    exact ⟨True.intro,by omega⟩

private def labelList : List (EdgeId n) → List Edge × Nat
  | [] => ([],1)
  | e::es => let t := labelList es; (label e::t.1,t.2+5)

private theorem labelled (xs : List (EdgeId n)) :
    labelList xs = (xs.map label,5*xs.length+1) := by
  induction xs with
  | nil => rfl
  | cons e es ih => simp [labelList,ih]; omega

def edgeListBits (xs : List (EdgeId n)) : List Edge × Nat :=
  let t := sort xs
  let v := labelList t.1
  (v.1,t.2+v.2+3)

def budget (n : Nat) := 5+n^2*(6+n^2*(8*n+25))+5*n^2

theorem edge_list (xs : List (EdgeId n)) (nd : xs.Nodup) :
    (edgeListBits xs).1=edgeList xs.toFinset ∧ (edgeListBits xs).2≤budget n := by
  have cap : xs.length≤n^2 := by
    rw [←List.toFinset_card_of_nodup nd]
    have b := OrdinaryFactorLocalSearch.labels_size n
    simp only [OrdinaryFactorLocalSearch.labels,Finset.length_sort] at b
    exact (Finset.card_le_card (Finset.subset_univ xs.toFinset)).trans b
  have eq : xs.insertionSort (·≤·) = xs.toFinset.sort (·≤·) :=
    List.eq_of_perm_of_sorted ((List.perm_insertionSort ..).trans
      ((Finset.sort_perm_toList (·≤·) xs.toFinset).trans (List.toFinset_toList nd)).symm)
      (List.sorted_insertionSort ..) (Finset.sort_sorted ..)
  obtain ⟨er,bc⟩ := sort_spec xs (n^2) cap
  have maxCost := Nat.mul_le_mul_right (6+n^2*(8*n+25)) cap
  simp only [edgeListBits,er,labelled,List.length_map,List.length_insertionSort,edgeList,←eq]
  exact ⟨True.intro,by unfold budget; omega⟩

end OrdinaryFactorEdgeListBits
#print axioms OrdinaryFactorEdgeListBits.edge_list
