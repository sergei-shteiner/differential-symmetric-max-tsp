import OrdinaryTriangleQuotient
import Mathlib.Data.List.Perm.Subperm

/-! Number the blocks of a quotient forest by removing leaves. Several
edges to the same neighbor are a single adjacency during this step. -/
namespace OrdinaryExteriorLeafOrder
open OrdinaryColors OrdinaryTriangleQuotient

def adjacent (es : List Edge) (a b : Nat) := es.any (fun e => (e.1==a && e.2==b) || (e.1==b && e.2==a))

def neighbors (es : List Edge) (vs : List Nat) (v : Nat) := vs.filter (adjacent es v)

/-- The undirected simple support is a forest precisely when every
nonempty induced subgraph has an isolated vertex or a leaf. The list
of vertices used here contains each block just once. -/
def Forest (es : List Edge) (vs : List Nat) :=
  ∀xs,xs.Sublist vs → xs≠[] → ∃v∈xs,(neighbors es xs v).length≤1

private def pick (es : List Edge) (v : Nat) (vs : List Nat) :=
  ((v::vs).find? (fun z => decide ((neighbors es (v::vs) z).length≤1))).getD v

private theorem picked (es : List Edge) (v : Nat) (vs : List Nat) (forest : Forest es (v::vs)) :
    pick es v vs∈v::vs ∧ (neighbors es (v::vs) (pick es v vs)).length≤1 := by
  obtain ⟨z,hz,h⟩ := forest _ (.refl _) (by simp)
  let pred := fun u => decide ((neighbors es (v::vs) u).length≤1)
  have present : ((v::vs).find? pred).isSome := List.find?_isSome.mpr ⟨z,hz,decide_eq_true h⟩
  obtain ⟨a,atA⟩ := Option.isSome_iff_exists.mp present
  change (((v::vs).find? pred).getD v)∈v::vs ∧ _
  have selects : pick es v vs=a := by unfold pick; exact congrArg (fun o => o.getD v) atA
  rw [atA,selects]
  exact ⟨List.mem_of_find?_eq_some atA,of_decide_eq_true (List.find?_some (p:=pred) atA)⟩

/-- The first block removed has the largest rank. The fallback in pick
makes the function total on arbitrary cyclic supports as well. -/
private def numbering (es : List Edge) : Nat → List Nat → Nat → Nat
  | 0,_,_ => 0
  | _+1,[],_ => 0
  | k+1,v::vs,u =>
    let z := pick es v vs
    if u=z then k+1 else numbering es k ((v::vs).erase z) u

private theorem limit (es : List Edge) (k : Nat) (vs : List Nat) (u : Nat) : numbering es k vs u≤k := by
  induction k generalizing vs with
  | zero => rfl
  | succ k ih =>
    cases vs with
    | nil => exact Nat.zero_le _
    | cons v vs =>
      simp only [numbering]; split
      · exact le_rfl
      · exact (ih _).trans (Nat.le_succ k)

def ranks (es : List Edge) (vs : List Nat) (v : Nat) : Fin (vs.length+1) :=
  ⟨numbering es vs.length vs v,Nat.lt_succ_of_le (limit es _ vs v)⟩

private def Good (es : List Edge) (vs : List Nat) (rank : Nat → Nat) :=
  (∀a∈vs,∀b∈vs,rank a=rank b → a=b) ∧
  ∀v∈vs,∀a∈vs,∀b∈vs,adjacent es v a=true → adjacent es v b=true → rank a<rank v → rank b<rank v → a=b

private theorem numbering_spec (es : List Edge) (k : Nat) (vs : List Nat)
    (fuel : vs.length≤k) (forest : Forest es vs) : Good es vs (numbering es k vs) := by
  induction k generalizing vs with
  | zero =>
    have empty : vs=[] := List.length_eq_zero.mp (Nat.eq_zero_of_le_zero fuel)
    simp [empty,Good]
  | succ k ih =>
    cases vs with
    | nil => simp [Good]
    | cons v vs =>
      let full := v::vs; let z:=pick es v vs; let rest:=full.erase z
      have ⟨hz,leaf⟩ := picked es v vs forest
      have shorter := (List.perm_cons_erase hz).length_eq
      have room : rest.length≤k := by change full.length≤k+1 at fuel; change full.length=rest.length+1 at shorter; omega
      have rec := ih rest room (fun xs sub => forest xs (sub.trans (List.erase_sublist z full)))
      let old:=numbering es k rest; let new:=numbering es (k+1) full
      have atZ : new z=k+1 := by simp [new,full,numbering,z]
      have off {a : Nat} (ne : a≠z) : new a=old a := by
        change (if a=z then k+1 else old a)=_; rw [if_neg ne]
      have oldBound (a : Nat) : old a≤k := limit ..
      have retained {a : Nat} (mem : a∈full) (ne : a≠z) : a∈rest := (List.mem_erase_of_ne ne).mpr mem
      change Good es full new
      constructor
      · intro a ha b hb eq
        by_cases av : a=z <;> by_cases bv : b=z
        · exact av.trans bv.symm
        · rw [av,atZ,off bv] at eq; have := oldBound b; omega
        · rw [bv,atZ,off av] at eq; have := oldBound a; omega
        · exact rec.1 a (retained ha av) b (retained hb bv) ((off av).symm.trans (eq.trans (off bv)))
      · intro parent hp a ha b hb adjA adjB lowA lowB
        by_cases pv : parent=z
        · have memA : a∈neighbors es full z := List.mem_filter.mpr ⟨ha,pv ▸ adjA⟩
          have memB : b∈neighbors es full z := List.mem_filter.mpr ⟨hb,pv ▸ adjB⟩
          by_contra ne
          have pair : [a,b].Nodup := by simp [ne]
          have bound := (pair.subperm (l₂:=neighbors es full z) (by simpa using And.intro memA memB)).length_le
          change (neighbors es full z).length≤1 at leaf
          change 2≤_ at bound; omega
        · have av : a≠z := by intro eq; rw [eq,atZ,off pv] at lowA; have := oldBound parent; omega
          have bv : b≠z := by intro eq; rw [eq,atZ,off pv] at lowB; have := oldBound parent; omega
          exact rec.2 parent (retained hp pv) a (retained ha av) b (retained hb bv) adjA adjB
            (by simpa only [off av,off pv] using lowA) (by simpa only [off bv,off pv] using lowB)

theorem injective_on (es : List Edge) (vs : List Nat) (forest : Forest es vs)
    {a b : Nat} (ha : a∈vs) (hb : b∈vs) (eq : ranks es vs a=ranks es vs b) : a=b :=
  (numbering_spec es vs.length vs le_rfl forest).1 a ha b hb (congrArg Fin.val eq)

theorem one_earlier (es : List Edge) (vs : List Nat) (forest : Forest es vs)
    {v a b : Nat} (hv : v∈vs) (ha : a∈vs) (hb : b∈vs)
    (A : adjacent es v a=true) (B : adjacent es v b=true)
    (la : ranks es vs a<ranks es vs v) (lb : ranks es vs b<ranks es vs v) : a=b :=
  (numbering_spec es vs.length vs le_rfl forest).2 v hv a ha b hb A B la lb

end OrdinaryExteriorLeafOrder
#print axioms OrdinaryExteriorLeafOrder.injective_on
#print axioms OrdinaryExteriorLeafOrder.one_earlier
