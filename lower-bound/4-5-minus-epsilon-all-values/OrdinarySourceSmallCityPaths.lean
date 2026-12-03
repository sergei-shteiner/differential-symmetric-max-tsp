import OrdinarySourceOrientation
import Mathlib.Data.Finset.Sort

/-! Tight induced edge multisets on two or three cities decompose into
Hamiltonian paths. On a triple, the number of paths omitting a pair is k
minus that pair's multiplicity. -/
namespace OrdinarySourceSmallCityPaths
open OrdinaryFactor OrdinaryInitialOptimization OrdinaryInitialPipeline OrdinaryRelaxedCover
open OrdinaryColors OrdinaryCutDensity OrdinaryFiveSimpleSource OrdinarySourceForestDensity
open OrdinarySourceOrientation PathSplice TourAlgorithm Finset
attribute [local instance 2000] instBEqOfDecidableEq
local instance : LawfulBEq Edge where
  eq_of_beq := of_decide_eq_true
  rfl := of_decide_eq_self_eq_true _

private theorem comm_edge (a b : Nat) : edge a b=edge b a := by
  simp [edge,Nat.min_comm,Nat.max_comm]

private theorem repeated (k : Nat) (p : Path Nat) (e : Edge) :
    ((List.replicate k p).flatMap pathEdges).count e=k*(pathEdges p).count e := by
  induction k with
  | zero => simp
  | succ k ih => simp only [List.replicate_succ,List.flatMap_cons,List.count_append,ih,Nat.succ_mul,Nat.add_comm]

/-- Multiplicities x, y, z correspond to pairs ab, bc, ac in that order. -/
def triangle (k x y z a b c : Nat) : List (Path Nat) :=
  List.replicate (k-x) (.chain a [c] b) ++ List.replicate (k-y) (.chain b [a] c) ++
    List.replicate (k-z) (.chain a [b] c)

theorem triangle_spec (k x y z a b c : Nat)
    (cx : x≤k) (cy : y≤k) (cz : z≤k) (total : x+y+z=2*k) :
    let ps := triangle k x y z a b c
    ps.length=k ∧ (∀p∈ps,p.vertices.Perm [a,b,c]) ∧ (ps.flatMap pathEdges).Perm
      (List.replicate x (edge a b) ++ List.replicate y (edge b c) ++ List.replicate z (edge a c)) := by
  refine ⟨by simp [triangle]; omega,?_,?_⟩
  · intro p hp
    simp only [triangle,List.mem_append,List.mem_replicate] at hp
    rcases hp with ((⟨_,rfl⟩|⟨_,rfl⟩)|⟨_,rfl⟩)
    · exact (List.Perm.swap _ _ []).cons _
    · exact List.Perm.swap _ _ [_]
    · exact .refl _
  · apply List.perm_iff_count.mpr
    intro e
    simp only [triangle,List.flatMap_append,List.count_append,repeated,pathEdges,walkEdges,
      comm_edge c b,comm_edge b a]
    by_cases h : edge a b=e <;> by_cases i : edge b c=e <;> by_cases j : edge a c=e <;>
      simp only [List.count_cons,List.count_replicate,List.count_nil,beq_iff_eq,h,i,j,if_true,if_false] <;> omega

private theorem stock_three (es : List Edge) (a b c : Edge) (ab : a≠b) (ac : a≠c) (bc : b≠c)
    (only : ∀e∈es,e=a ∨ e=b ∨ e=c) :
    (List.replicate (es.count a) a ++ List.replicate (es.count b) b ++ List.replicate (es.count c) c).Perm es := by
  apply List.perm_iff_count.mpr; intro v
  by_cases a0 : v=a
  · subst v; simp [List.count_replicate,ab,ac,Ne.symm]
  by_cases b0 : v=b
  · subst v; simp [List.count_replicate,ab,bc,Ne.symm]
  by_cases c0 : v=c
  · subst v; simp [List.count_replicate,ac,bc,Ne.symm]
  have no : v∉es := by intro hv; rcases only v hv with h|h|h <;> contradiction
  simp [List.count_replicate,a0,b0,c0,List.count_eq_zero.mpr no,Ne.symm]

private theorem stock_pair (es : List Edge) (a : Edge) (only : ∀e∈es,e=a) :
    es=List.replicate es.length a := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    rw [only e (by simp)]
    simp only [List.length_cons,List.replicate_succ,List.cons.injEq,true_and]
    exact ih (fun z hz => only z (by simp [hz]))

private theorem cap {n : Nat} (h : 5≤n) (c : First n 2) (m : First n 1)
    (x : Perfect (network (relaxed h c m)) (required (relaxed h c m))) (w : Weights) (e : Edge) :
    (physicalBag h c m x w).count e≤5 := by
  let C := edgeList (chosen c); let M := edgeList (chosen m)
  let R := heavyBag (relaxed h c m) (chosen x) C M w
  have a : C.count e≤1 := List.nodup_iff_count_le_one.mp (unique_list _) e
  have b : M.count e≤1 := List.nodup_iff_count_le_one.mp (unique_list _) e
  have t : R.count e≤1 := List.nodup_iff_count_le_one.mp (heavy_simple _ _ _ _ _) e
  change (C++C++M++M++R).count e≤5
  simp only [List.count_append]; omega

/-- All five paths use exactly the actual induced physical copies; labels
appear once in each path, in some permutation of the sorted city set. -/
theorem physical {n : Nat} (h : 5≤n) (c : First n 2) (m : First n 1)
    (x : Perfect (network (relaxed h c m)) (required (relaxed h c m))) (w : Weights)
    (U : Finset (Fin n)) (small : U.card=2 ∨ U.card=3)
    (tight : inner (labels U) (physicalBag h c m x w)=5*(U.card-1)) :
    ∃ ps : List (Path Nat), ps.length=5 ∧
      (∀p∈ps,p.vertices.Perm ((U.sort (·≤·)).map Fin.val)) ∧
      (ps.flatMap pathEdges).Perm ((physicalBag h c m x w).filter (fun e => e.1∈labels U ∧ e.2∈labels U)) := by
  let H := physicalBag h c m x w
  let es := H.filter (fun e => e.1∈labels U ∧ e.2∈labels U)
  have size : es.length=5*(U.card-1) := tight
  have mult (e : Edge) : es.count e≤5 := ((List.filter_sublist H).count_le e).trans (cap h c m x w e)
  have fin (e : Edge) (he : e∈es) : e.1<e.2 ∧ e.1∈labels U ∧ e.2∈labels U := by
    obtain ⟨old,hit⟩ := List.mem_filter.mp he
    exact ⟨((source_facts h c m x w).1 e old).1,of_decide_eq_true hit⟩
  have len : (U.sort (·≤·)).length=U.card := Finset.length_sort _
  have ordered := U.sort_sorted_lt
  generalize eq : U.sort (·≤·)=ns at *
  match ns with
  | [a,b] =>
    have lt : a<b := by simpa [List.Sorted] using ordered
    have le : a.val<b.val := lt
    have named : labels U={a.val,b.val} := by
      have u : U={a,b} := by simpa using congrArg List.toFinset eq
      simp [labels,u]
    have only (e : Edge) (he : e∈es) : e=edge a.val b.val := by
      obtain ⟨u,v⟩ := e; have hh := fin (u,v) he; rw [named] at hh
      simp [edge,Nat.min_eq_left le.le,Nat.max_eq_right le.le,Prod.mk.injEq] at *; omega
    let p : Path Nat := .chain a.val [] b.val
    refine ⟨List.replicate 5 p,by simp,?_,?_⟩
    · intro t ht; obtain ⟨_,rfl⟩ := List.mem_replicate.mp ht; exact .refl _
    · change ((List.replicate 5 p).flatMap pathEdges).Perm es
      have five : es.length=5 := by simp at len; omega
      rw [stock_pair es _ only,five]; exact .refl _
  | [a,b,z] =>
    have order : a<b ∧ a<z ∧ b<z := by simpa [List.Sorted,List.pairwise_cons,and_assoc] using ordered
    have ab : a.val<b.val := order.1
    have az : a.val<z.val := order.2.1
    have bz : b.val<z.val := order.2.2
    have named : labels U={a.val,b.val,z.val} := by
      have u : U={a,b,z} := by simpa using congrArg List.toFinset eq
      simp [labels,u]
    let A := edge a.val b.val; let B := edge b.val z.val; let Z := edge a.val z.val
    have one : A≠B ∧ A≠Z ∧ B≠Z := by
      simp [A,B,Z,edge,Nat.min_eq_left ab.le,Nat.max_eq_right ab.le,
        Nat.min_eq_left az.le,Nat.max_eq_right az.le,Nat.min_eq_left bz.le,Nat.max_eq_right bz.le,Prod.mk.injEq]; omega
    have only (e : Edge) (he : e∈es) : e=A ∨ e=B ∨ e=Z := by
      obtain ⟨u,v⟩ := e; have hh := fin (u,v) he; rw [named] at hh
      simp only [A,B,Z,edge,Nat.min_eq_left ab.le,Nat.max_eq_right ab.le,
        Nat.min_eq_left az.le,Nat.max_eq_right az.le,Nat.min_eq_left bz.le,Nat.max_eq_right bz.le,
        Prod.mk.injEq,Finset.mem_insert,Finset.mem_singleton] at *; omega
    have stock := stock_three es A B Z one.1 one.2.1 one.2.2 only
    have numbers := stock.length_eq
    simp only [List.length_append,List.length_replicate] at numbers
    have mass : es.count A+es.count B+es.count Z=2*5 := by simp at len; omega
    obtain ⟨qty,spans,copies⟩ := triangle_spec 5 _ _ _ a.val b.val z.val (mult A) (mult B) (mult Z) mass
    exact ⟨_,qty,spans,copies.trans stock⟩
  | [] | [_] | _::_::_::_::_ => simp at len; omega

end OrdinarySourceSmallCityPaths
#print axioms OrdinarySourceSmallCityPaths.triangle_spec
#print axioms OrdinarySourceSmallCityPaths.physical
