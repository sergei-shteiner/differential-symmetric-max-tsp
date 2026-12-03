import OrdinaryExteriorLeafOrder
import OrdinaryExteriorTreeIndex

/-! Rank the supplied block labels by deleting leaves from their simple
support. This turns the physical crossing list into an ordered support
even when the original block labels are in an arbitrary order. -/
namespace OrdinaryExteriorTreeRanking
open OrdinaryColors OrdinaryTriangleQuotient OrdinaryExteriorLeafOrder

def chart (es : List Edge) (native : Nat → Nat) (vs : List Nat) (v : Nat) : Fin (vs.length+1) :=
  ranks (es.map (project native)) vs (native v)

def Covered (es : List Edge) (native : Nat → Nat) (vs : List Nat) :=
  ∀e∈es, native e.1∈vs ∧ native e.2∈vs

def Crossing (es : List Edge) (native : Nat → Nat) :=
  ∀e∈es, native e.1≠native e.2

theorem loopless (es : List Edge) (native : Nat → Nat) (vs : List Nat)
    (covered : Covered es native vs) (crossing : Crossing es native)
    (forest : Forest (es.map (project native)) vs) :
    OrdinaryExteriorTreeIndex.Loopless es (chart es native vs) := by
  intro i eq
  have hit := List.getElem_mem (l:=es) i.isLt
  have ends := covered _ hit
  exact crossing _ hit (injective_on _ _ forest ends.1 ends.2 eq)

private theorem ranked_edge (es : List Edge) (native : Nat → Nat) (vs : List Nat)
    (covered : Covered es native vs) (separate : OrdinaryExteriorTreeIndex.Loopless es (chart es native vs))
    (i : Fin es.length) :
    ∃v∈vs, ∃a∈vs, adjacent (es.map (project native)) v a=true ∧
      ranks (es.map (project native)) vs a<ranks (es.map (project native)) vs v ∧
      OrdinaryExteriorTreeIndex.high es (chart es native vs) i=ranks (es.map (project native)) vs v ∧
      OrdinaryExteriorTreeIndex.low es (chart es native vs) i=ranks (es.map (project native)) vs a := by
  have hit := List.getElem_mem (l:=es) i.isLt
  have ends := covered _ hit
  have edge := List.mem_map_of_mem (project native) hit
  rcases lt_or_gt_of_ne (separate i) with h|h
  · refine ⟨_,ends.2,_,ends.1,?_,h,max_eq_right h.le,min_eq_left h.le⟩
    exact List.any_eq_true.mpr ⟨_,edge,by simp [project]⟩
  · refine ⟨_,ends.1,_,ends.2,?_,h,max_eq_left h.le,min_eq_right h.le⟩
    exact List.any_eq_true.mpr ⟨_,edge,by simp [project]⟩

theorem ordered (es : List Edge) (native : Nat → Nat) (vs : List Nat)
    (covered : Covered es native vs) (crossing : Crossing es native)
    (forest : Forest (es.map (project native)) vs) :
    OrdinaryExteriorTreeIndex.OrderedSupport es (chart es native vs) := by
  intro i j same
  have sep := loopless es native vs covered crossing forest
  obtain ⟨v,hv,a,ha,A,la,topA,botA⟩ := ranked_edge es native vs covered sep i
  obtain ⟨u,hu,b,hb,B,lb,topB,botB⟩ := ranked_edge es native vs covered sep j
  have top := injective_on _ _ forest hv hu (topA.symm.trans (same.trans topB))
  subst u
  have bottom := one_earlier _ _ forest hv ha hb A B la lb
  subst b
  exact botA.trans botB.symm

end OrdinaryExteriorTreeRanking
#print axioms OrdinaryExteriorTreeRanking.loopless
#print axioms OrdinaryExteriorTreeRanking.ordered
