import OrdinaryExteriorTreePermutations

/-! Read a forest of blocks directly from the crossing input in a supplied
vertex order. A block can have any number of copies to its one lower neighbor.
The filtered ID lists preserve input order within every child bundle. -/
namespace OrdinaryExteriorTreeIndex
open OrdinaryColors OrdinaryExteriorTreePermutations
variable {n : Nat}

def high (es : List Edge) (owner : Nat → Fin n) (i : Fin es.length) := max (owner es[i].1) (owner es[i].2)
def low (es : List Edge) (owner : Nat → Fin n) (i : Fin es.length) := min (owner es[i].1) (owner es[i].2)

def ids (es : List Edge) (owner : Nat → Fin n) (v : Fin n) :=
  (List.finRange es.length).filter (fun i => decide (high es owner i=v))

def Loopless (es : List Edge) (owner : Nat → Fin n) := ∀i : Fin es.length,owner es[i].1≠owner es[i].2

def OrderedSupport (es : List Edge) (owner : Nat → Fin n) :=
  ∀i j : Fin es.length,high es owner i=high es owner j → low es owner i=low es owner j

instance (es : List Edge) (owner : Nat → Fin n) : Decidable (Loopless es owner) := by unfold Loopless; infer_instance
instance (es : List Edge) (owner : Nat → Fin n) : Decidable (OrderedSupport es owner) := by unfold OrderedSupport; infer_instance

def tree (es : List Edge) (owner : Nat → Fin n) : Tree (Fin es.length) n := fun v =>
  let is := ids es owner v
  match is with
  | [] => none
  | i::tail =>
    let p := low es owner i
    if before : p.val < v.val then some (⟨p.val,before⟩,i::tail) else none

theorem mem_ids (es : List Edge) (owner : Nat → Fin n) (v : Fin n) (i : Fin es.length) :
    i∈ids es owner v ↔ high es owner i=v := by simp [ids]

private theorem low_lt (es : List Edge) (owner : Nat → Fin n) (ok : Loopless es owner) (i : Fin es.length) :
    low es owner i<high es owner i := by
  rcases lt_or_gt_of_ne (ok i) with h|h
  · simpa only [low,high,min_eq_left h.le,max_eq_right h.le] using h
  · simpa only [low,high,min_eq_right h.le,max_eq_left h.le] using h

theorem bundle_eq (es : List Edge) (owner : Nat → Fin n) (loopless : Loopless es owner) (v : Fin n) :
    bundle (tree es owner) v=ids es owner v := by
  unfold bundle tree
  cases eq : ids es owner v with
  | nil => rfl
  | cons i tail =>
    have he : i∈ids es owner v := eq ▸ List.mem_cons_self ..
    have top := (mem_ids es owner v i).mp he
    have before : (low es owner i).val<v.val := top ▸ low_lt es owner loopless i
    simp [before]

theorem reported_bundle (es : List Edge) (owner : Nat → Fin n) (loopless : Loopless es owner)
    {v : Fin n} {p : Fin v.val} {items : List (Fin es.length)} (hit : tree es owner v=some (p,items)) :
    items=ids es owner v := by simpa only [bundle,hit,Option.map_some,Option.getD_some] using bundle_eq es owner loopless v

theorem ids_nodup (es : List Edge) (owner : Nat → Fin n) (v : Fin n) : (ids es owner v).Nodup :=
  (List.nodup_finRange es.length).filter _

theorem cover (es : List Edge) (owner : Nat → Fin n) (loopless : Loopless es owner) :
    (occurrences (tree es owner)).Perm (List.finRange es.length) := by
  let vs := (List.finRange n).reverse
  have nv : vs.Nodup := List.nodup_reverse.mpr (List.nodup_finRange n)
  have listed (v : Fin n) : v∈vs := by simp [vs]
  have fresh : (vs.flatMap (ids es owner)).Nodup := by
    apply List.nodup_flatMap.mpr
    refine ⟨fun v _ => (List.nodup_finRange es.length).filter _,?_⟩
    apply nv.imp
    intro v z ne
    apply List.disjoint_left.mpr
    intro i hv hz
    exact ne (((mem_ids es owner v i).mp hv).symm.trans ((mem_ids es owner z i).mp hz))
  rw [occurrences,show bundle (tree es owner)=ids es owner from funext (bundle_eq es owner loopless)]
  apply (List.perm_ext_iff_of_nodup fresh (List.nodup_finRange _)).mpr
  intro i
  exact iff_of_true (List.mem_flatMap.mpr ⟨_,listed _,(mem_ids es owner _ i).mpr rfl⟩) (List.mem_finRange i)

/-- On well-ordered support, all physical occurrences assigned to one child
have exactly the parent computed from the first one. -/
theorem ends (es : List Edge) (owner : Nat → Fin n) (_loopless : Loopless es owner) (order : OrderedSupport es owner) :
    EndsMatch es owner (tree es owner) := by
  intro v p items hit i hi
  unfold tree at hit
  cases ix : ids es owner v with
  | nil => simp [ix] at hit
  | cons first tail =>
    have firstIn : first∈ids es owner v := ix ▸ List.mem_cons_self ..
    have highest := (mem_ids es owner v _).mp firstIn
    simp only [ix] at hit
    split at hit
    · rename_i before
      cases hit
      have mem : i∈ids es owner v := ix ▸ hi
      have hiId := (mem_ids es owner v i).mp mem
      have loId := order i first (hiId.trans highest.symm)
      have lo : low es owner i=parentIndex v ⟨(low es owner first).val,before⟩ := loId
      rcases le_total (owner es[i].1) (owner es[i].2) with le|le
      · exact Or.inr ⟨(max_eq_right le).symm.trans hiId,(min_eq_left le).symm.trans lo⟩
      · exact Or.inl ⟨(max_eq_left le).symm.trans hiId,(min_eq_right le).symm.trans lo⟩
    · contradiction

end OrdinaryExteriorTreeIndex
#print axioms OrdinaryExteriorTreeIndex.bundle_eq
#print axioms OrdinaryExteriorTreeIndex.cover
#print axioms OrdinaryExteriorTreeIndex.ends
