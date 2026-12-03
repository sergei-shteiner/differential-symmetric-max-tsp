import OrdinaryExteriorBalancedPairs

/-! Read the bounded local bipartite colouring at actual physical occurrence
identifiers. The same identifier can be looked up independently at either
endpoint block. The numeric value outside its incidence list is immaterial. -/
namespace OrdinaryExteriorTreeLocal
open Finset
variable {V I : Type} [DecidableEq I]

private def positionColor (es : List I) (site neighbor : I → Nat) : Fin es.length → Fin 5 :=
  OrdinaryExteriorBalancedPairs.color 4 (fun i => site (es.get i)) (fun i => neighbor (es.get i))

/-- The colour of occurrence `e` at block `v`. -/
def localColor (incident : V → List I) (site neighbor : V → I → Nat) (v : V) (e : I) : Fin 5 :=
  let es:=incident v
  if h : es.indexOf e<es.length then positionColor es (site v) (neighbor v) ⟨es.indexOf e,h⟩ else 0

private theorem at_position (incident : V → List I) (site neighbor : V → I → Nat) (v : V)
    (nd : (incident v).Nodup) (i : Fin (incident v).length) :
    localColor incident site neighbor v ((incident v).get i)=positionColor (incident v) (site v) (neighbor v) i := by
  have atI := List.get_indexOf nd i
  simp only [localColor,dif_pos (List.indexOf_lt_length.mpr (List.get_mem _ i.val i.isLt))]
  apply congrArg; exact Fin.ext atI

omit [DecidableEq I] in
private theorem filter_length (es : List I) (p : I → Bool) :
    ((List.finRange es.length).filter (fun i => p (es.get i))).length=(es.filter p).length := by
  have ids : (List.finRange es.length).map es.get=es := by apply List.ext_getElem <;> simp
  have same := congrArg (fun l : List I => (l.filter p).length) ids
  simpa only [List.filter_map,List.length_map,Function.comp_def] using same

/-- The local size and degree bounds are checked on actual occurrences,
including any that are parallel between the same two blocks. -/
theorem correct (incident : V → List I) (site neighbor : V → I → Nat) (v : V)
    (nd : (incident v).Nodup) (size : (incident v).length≤10)
    (left : ∀u,((incident v).filter (fun e => site v e==u)).length≤5)
    (right : ∀u,((incident v).filter (fun e => neighbor v e==u)).length≤5) :
    (∀e∈incident v,∀f∈incident v,e≠f → (site v e=site v f ∨ neighbor v e=neighbor v f) →
      localColor incident site neighbor v e≠localColor incident site neighbor v f) ∧
    ∀i,((incident v).filter (fun e => localColor incident site neighbor v e==i)).length≤2 := by
  let es:=incident v
  let L := fun i : Fin es.length => site v (es.get i)
  let R := fun i : Fin es.length => neighbor v (es.get i)
  have cap (P : I → Nat) (bound : ∀u,(es.filter (fun e => P e==u)).length≤5) (u : Nat) :
      ((List.finRange es.length).filter (fun i => P (es.get i)==u)).length≤5 :=
    (filter_length es (fun e => P e==u)).le.trans (bound u)
  obtain ⟨ok,slots⟩ := OrdinaryExteriorBalancedPairs.five L R size (cap _ left) (cap _ right)
  have color (i : Fin es.length) : localColor incident site neighbor v (es.get i)=OrdinaryExteriorBalancedPairs.color 4 L R i :=
    at_position incident site neighbor v nd i
  constructor
  · intro e he f hf ne touch same
    obtain ⟨a,rfl⟩ := List.mem_iff_get.mp he
    obtain ⟨b,rfl⟩ := List.mem_iff_get.mp hf
    exact ne (congrArg es.get (ok a b ((color a).symm.trans (same.trans (color b))) touch))
  · intro j
    rw [←filter_length es (fun e => localColor incident site neighbor v e==j)]
    simp only [color]
    rw [←List.toFinset_card_of_nodup ((List.nodup_finRange es.length).filter _)]
    have setEq : ((List.finRange es.length).filter (fun i => OrdinaryExteriorBalancedPairs.color 4 L R i==j)).toFinset=
        OrdinaryExteriorBalancedPairs.fiber (OrdinaryExteriorBalancedPairs.color 4 L R) j := by ext i; simp [OrdinaryExteriorBalancedPairs.fiber]
    rw [setEq]; exact slots j

/-- The synchronized edge colouring always keeps equal sites and equal
neighbours distinct, including at a branching colour. -/
theorem proper (inc : V → List I) (site neighbor : V → I → Nat) (v : V)
    (nd : (inc v).Nodup)
    (left : ∀u,((inc v).filter (fun e => site v e==u)).length≤5)
    (right : ∀u,((inc v).filter (fun e => neighbor v e==u)).length≤5) :
    ∀e∈inc v,∀f∈inc v,e≠f → (site v e=site v f ∨ neighbor v e=neighbor v f) →
      localColor inc site neighbor v e≠localColor inc site neighbor v f := by
  let es:=inc v
  have degree (P : I → Nat) (cap : ∀u,(es.filter (fun e => P e==u)).length≤5) (u : Nat) :
      ((List.finRange es.length).filter (fun i => P (es.get i)==u)).length≤5 :=
    (filter_length es _).le.trans (cap u)
  have plain := OrdinaryExteriorBalancedPairs.always_proper 4 _ _ (degree _ left) (degree _ right)
  intro e he f hf ne touch same
  obtain ⟨a,rfl⟩ := List.mem_iff_get.mp he
  obtain ⟨b,rfl⟩ := List.mem_iff_get.mp hf
  exact ne (congrArg es.get (plain a b ((at_position inc site neighbor v nd a).symm.trans
    (same.trans (at_position inc site neighbor v nd b))) touch))

/-- The distinct local colours of one physical parallel bundle are the
injective partial correspondence used to synchronize its endpoint tables. -/
theorem bundle_nodup (incident : V → List I) (site neighbor : V → I → Nat) (v : V)
    (nd : (incident v).Nodup)
    (left : ∀u,((incident v).filter (fun e => site v e==u)).length≤5)
    (right : ∀u,((incident v).filter (fun e => neighbor v e==u)).length≤5)
    (es : List I) (distinct : es.Nodup) (inside : es⊆incident v) (q : Nat) (sameNeighbor : ∀e∈es,neighbor v e=q) :
    (es.map (localColor incident site neighbor v)).Nodup := by
  have proper := proper incident site neighbor v nd left right
  apply distinct.map_on; intro e he f hf eq
  by_contra ne
  exact proper e (inside he) f (inside hf) ne (.inr ((sameNeighbor e he).trans (sameNeighbor f hf).symm)) eq

end OrdinaryExteriorTreeLocal
#print axioms OrdinaryExteriorTreeLocal.correct
#print axioms OrdinaryExteriorTreeLocal.bundle_nodup
