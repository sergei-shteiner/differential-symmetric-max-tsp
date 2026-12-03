import OrdinaryKiteCatalogue
import OrdinaryCoverOutput

/-! Obtain the full relaxed-cover graph directly from a cycle cover's vertex
lists and the indices of its problematic triangles and squares. -/
namespace OrdinaryKiteCycles
open OrdinaryKiteCatalogue OrdinaryCoverCatalogue OrdinaryCoverAssembly OrdinaryCoverGraph OrdinaryCoverGadgets
open OrdinaryTourLift OrdinaryConstruction OrdinaryColors OrdinaryDual PathSplice TourAlgorithm Finset
open scoped BigOperators

variable {n : Nat}

/-- A mark comes from the matching/kite classification. Cycles of every
other length are excluded independently of the mark. -/
abbrev Index (cycles : List (List (Fin n))) (mark : Fin cycles.length → Bool) :=
  {i : Fin cycles.length // mark i = true ∧ ((cycles.get i).length=3 ∨ (cycles.get i).length=4)}

def members (cycles : List (List (Fin n))) (mark : Fin cycles.length → Bool)
    (i : Index cycles mark) := cycles.get i.val

def kind (cycles : List (List (Fin n))) (mark : Fin cycles.length → Bool)
    (i : Index cycles mark) := if (members cycles mark i).length=3 then Kite.triangle else Kite.square

private theorem kind_size (cycles : List (List (Fin n))) (mark : Fin cycles.length → Bool)
    (i : Index cycles mark) : order (kind cycles mark i) = (members cycles mark i).length := by
  rcases i.property.2 with t|s
  · change (members cycles mark i).length=3 at t
    rw [kind,if_pos t,t]; rfl
  · change (members cycles mark i).length=4 at s
    rw [kind,if_neg (by omega),s]; rfl

/-- Fourth slot for a triangle. A scan of the city list finds an unused
label; that slot never participates in the gadget. -/
def spare (large : 4<n) (vs : List (Fin n)) : Fin n :=
  ((List.ofFn (id : Fin n → Fin n)).find? (fun v => v ∉ vs)).getD ⟨0,by omega⟩

private theorem spare_fresh (large : 4<n) (vs : List (Fin n)) (small : vs.length≤4) :
    spare large vs ∉ vs := by
  have ex : ∃ v : Fin n, v ∉ vs := by
    by_contra! contra
    have eq : vs.toFinset=univ := by ext v; simp [contra v]
    have cc := vs.toFinset_card_le
    rw [eq,card_univ,Fintype.card_fin] at cc
    omega
  obtain ⟨v,hv⟩ := ex
  let f (x : Fin n) : Bool := decide (x ∉ vs)
  let xs := List.ofFn (id : Fin n → Fin n)
  have some : (xs.find? f).isSome = true := List.find?_isSome.mpr
    ⟨v,(List.mem_ofFn id v).mpr ⟨v,rfl⟩,decide_eq_true hv⟩
  change (xs.find? f).getD _ ∉ vs
  cases h : xs.find? f with
  | none => rw [h] at some; contradiction
  | some a =>
    have pass : f a = true := List.find?_some h
    exact of_decide_eq_true pass

def label (large : 4<n) (cycles : List (List (Fin n))) (mark : Fin cycles.length → Bool)
    (i : Index cycles mark) (u : Fin 4) : Fin n :=
  let vs := members cycles mark i
  if h : u.val < vs.length then vs[u.val] else spare large vs

private theorem label_mem (large : 4<n) (cycles : List (List (Fin n))) (mark : Fin cycles.length → Bool)
    (i : Index cycles mark) (u : Fin 4) (active : u.val < order (kind cycles mark i)) :
    label large cycles mark i u ∈ members cycles mark i := by
  rw [kind_size] at active
  simp [label,active,List.getElem_mem]

theorem label_injective (large : 4<n) (cycles : List (List (Fin n))) (mark : Fin cycles.length → Bool)
    (unique : cycles.flatten.Nodup) (i : Index cycles mark) :
    Function.Injective (label large cycles mark i) := by
  let vs := members cycles mark i
  have nd : vs.Nodup := (List.nodup_flatten.mp unique).1 _ (List.get_mem cycles i.val.val i.val.isLt)
  have size : vs.length=3 ∨ vs.length=4 := i.property.2
  have outside : spare large vs ∉ vs := spare_fresh large vs (by omega)
  intro x y eq
  by_cases a : x.val < vs.length <;> by_cases b : y.val < vs.length
  · have eqxy : vs.get ⟨x.val,a⟩ = vs.get ⟨y.val,b⟩ := by simpa [label,← show members cycles mark i = vs from rfl,vs,a,b] using eq
    exact Fin.ext (congrArg (fun z : Fin vs.length => z.val) (nd.get_inj_iff.mp eqxy))
  · have h : vs[x.val] = spare large vs := by simpa only [label,← show vs = members cycles mark i from rfl,dif_pos a,dif_neg b] using eq
    exact (outside (h ▸ List.getElem_mem (l:=vs) a)).elim
  · have h : spare large vs = vs[y.val] := by simpa only [label,← show vs = members cycles mark i from rfl,dif_neg a,dif_pos b] using eq
    exact (outside (h ▸ List.getElem_mem (l:=vs) b)).elim
  · exact Fin.ext (by have := x.isLt; have := y.isLt; omega)

theorem disjoint (large : 4<n) (cycles : List (List (Fin n))) (mark : Fin cycles.length → Bool)
    (unique : cycles.flatten.Nodup) : DisjointKites (kind cycles mark) (label large cycles mark) := by
  intro i j u v iu jv eq
  have a := label_mem large cycles mark i u iu
  have b := label_mem large cycles mark j v jv
  have blocks := List.pairwise_iff_get.mp (List.nodup_flatten.mp unique).2
  apply Subtype.ext
  by_contra diff
  rcases lt_or_gt_of_ne diff with lt|lt
  · exact (blocks _ _ lt) a (eq ▸ b)
  · exact (blocks _ _ lt) b (eq ▸ a)

theorem catalogue (large : 4<n) (cycles : List (List (Fin n))) (mark : Fin cycles.length → Bool)
    (unique : cycles.flatten.Nodup) :
    let k := kind cycles mark
    let l := label large cycles mark
    OrdinaryTourLift.Complete (plainGraph k l) k l :=
  OrdinaryKiteCatalogue.complete _ _ (label_injective large cycles mark unique) (disjoint large cycles mark unique)

end OrdinaryKiteCycles

#print axioms OrdinaryKiteCycles.label_injective
#print axioms OrdinaryKiteCycles.disjoint
#print axioms OrdinaryKiteCycles.catalogue
