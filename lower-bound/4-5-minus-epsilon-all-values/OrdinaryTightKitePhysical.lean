import OrdinaryTightKiteRows
import OrdinaryTightRainbowExternal
import OrdinaryTightKitePartition
import Mathlib.Data.List.Dedup

/-! When tight triangles and squares cover all cities, the same five
colors cover every internal and external copy of the physical source. -/
namespace OrdinaryTightKitePhysical
open OrdinaryFactor OrdinaryInitialOptimization OrdinaryInitialPipeline OrdinaryRelaxedCover
  OrdinarySourceTightPacking OrdinarySourceTightQuotient OrdinarySourceForestDensity OrdinarySourceTightSets
  OrdinarySourceOrientation OrdinaryTightRainbowExternal OrdinaryFiveSimpleSource OrdinaryColors
  OrdinaryTwoColors TourAlgorithm PathSplice Finset
variable {n : Nat}
set_option maxHeartbeats 1500000

/-- A computable ordering of the covered blocks, obtained by visiting the city
labels and retaining one occurrence of each owner. -/
def blockList (n : Nat) (B : Family n) := ((List.range n).map (owner B)).dedup

theorem blockList_perm (B : Family n) (sep : Separate B) (cover : ∀v : Fin n,∃U∈B,v∈U)
    (inhabited : ∀U∈B,U.Nonempty) : (blockList n B).Perm B.toList := by
  apply (List.perm_ext_iff_of_nodup (List.nodup_dedup _) B.nodup_toList).mpr
  intro U
  rw [mem_toList]
  change U∈((List.range n).map (owner B)).dedup ↔ _
  rw [List.mem_dedup,List.mem_map]
  constructor
  · rintro ⟨v,hv,rfl⟩
    let i : Fin n := ⟨v,List.mem_range.mp hv⟩
    obtain ⟨A,hA,hi⟩ := cover i
    have inA : v∈labels A := mem_image.mpr ⟨i,hi,rfl⟩
    exact (owner_of B sep A hA inA).symm ▸ hA
  · intro hu
    obtain ⟨v,hv⟩ := inhabited U hu
    exact ⟨v.val,List.mem_range.mpr v.isLt,owner_of B sep U hu (mem_image_of_mem Fin.val hv)⟩

/-- Compute the forest list for this input row function, in the same fixed
block order in each of the five colors. -/
def packed (n : Nat) (B : Family n) (M R : List Edge) (row : Finset (Fin n) → Fin 5 → Path Nat) :
    List Forest := OrdinaryTightRainbowGlue.forests (blockList n B) (owner B) row (links (paint B M R))

/-- The city order, edge multiset, and external port certificate of a single
five-color block row. -/
def RowOK (H : List Edge) (ext : Fin 5 → List Edge) (U : Finset (Fin n)) (row : Fin 5 → Path Nat) :=
  (∀i,(row i).vertices.Perm (towns U)) ∧
  ((List.finRange 5).flatMap (fun i => pathEdges (row i))).Perm (H.filter (OrdinarySourceTightPacking.inside U)) ∧
  ∀i,∀e∈ext i,∀v∈labels U,(v=e.1 ∨ v=e.2) → endpoint v (row i)

theorem packed_spec (h : 5≤n) (c : First n 2) (m : First n 1)
    (x : Perfect (network (relaxed h c m)) (required (relaxed h c m))) (w : Weights)
    (B : Family n) (sep : Separate B) (cover : ∀v : Fin n,∃U∈B,v∈U)
    (tight : ∀U∈B,Tight (physicalBag h c m x w) U) (sizes : ∀U∈B,3≤U.card)
    (row : Finset (Fin n) → Fin 5 → Path Nat)
    (facts : let C := edgeList (chosen c); let M := edgeList (chosen m)
      let R := heavyBag (relaxed h c m) (chosen x) C M w
      ∀U∈B,RowOK (physicalBag h c m x w) (links (paint B M R)) U (row U)) :
    let C := edgeList (chosen c); let M := edgeList (chosen m)
    let R := heavyBag (relaxed h c m) (chosen x) C M w; let out := packed n B M R row
    out.length=5 ∧ (∀f∈out,(cities f).Perm (List.range n)) ∧ (out.flatMap classEdges).Perm (physicalBag h c m x w) := by
  let C := edgeList (chosen c); let M := edgeList (chosen m)
  let R := heavyBag (relaxed h c m) (chosen x) C M w
  let H := physicalBag h c m x w
  let ts := paint B M R
  let ext := links ts
  change ∀U∈B,RowOK H ext U (row U) at facts
  have blocks (U) (hu : U∈B) := And.intro (sizes U hu) (tight U hu)
  have outside := (OrdinaryTightRainbowExternal.physical h c m x w B sep blocks).1
  change ts.map Prod.snd=connecting B H at outside
  have order := blockList_perm B sep cover (fun U hu => card_pos.mp (by have := sizes U hu; omega))
  have shape := (source_facts h c m x w).1
  have span (i : Fin 5) : (cities ((blockList n B).map (fun U => row U i))).Perm (List.range n) := by
    exact ((order.map (fun U => row U i)).flatMap_right Path.vertices).trans
      (OrdinaryTightKitePartition.span B sep cover (fun U => row U i) (fun U hu => (facts U hu).1 i))
  have ready (t : Fin 5 × Edge) (ht : t∈ts) :
      owner B t.2.1∈blockList n B ∧ owner B t.2.2∈blockList n B ∧
      endpoint t.2.1 (row (owner B t.2.1) t.1) ∧ endpoint t.2.2 (row (owner B t.2.2) t.1) ∧ t.2.1≤t.2.2 := by
    have mem : t.2∈connecting B H := outside ▸ (List.mem_map_of_mem Prod.snd ht)
    obtain ⟨he,hc⟩ := List.mem_filter.mp mem
    obtain ⟨ha,hb,_,va,vb⟩ := owner_cross B sep t.2 (of_decide_eq_true hc)
    have inColor : t.2∈ext t.1 := List.mem_map.mpr ⟨t,List.mem_filter.mpr ⟨ht,by simp⟩,rfl⟩
    exact ⟨order.mem_iff.mpr (mem_toList.mpr ha),order.mem_iff.mpr (mem_toList.mpr hb),
      (facts _ ha).2.2 _ _ inColor _ va (Or.inl rfl),
      (facts _ hb).2.2 _ _ inColor _ vb (Or.inr rfl),(shape _ he).1.le⟩
  obtain ⟨len,spans,all⟩ := OrdinaryTightRainbowGlue.glue_tagged_spec (blockList n B) (List.nodup_dedup _)
    (owner B) row ts Prod.fst Prod.snd (List.range n) span (physical_owner_nodup h c m x w B sep blocks) ready
  refine ⟨len,spans,?_⟩
  rw [outside] at all
  have localBags := List.Perm.flatMap_left B.toList (fun U hu => (facts U (mem_toList.mp hu)).2.1)
  have stock := localBags.trans (merge_bags B.toList (OrdinaryTightKitePartition.disjoint_list B sep) H)
  have total := OrdinaryTightKitePartition.split B H cover (fun e he =>
    ⟨(shape e he).1.trans (shape e he).2,(shape e he).2⟩)
  have reorder := order.flatMap_right (fun U => (List.finRange 5).flatMap (fun i => pathEdges (row U i)))
  exact all.trans (((reorder.trans stock).append_left _).trans total)

theorem five (h : 5≤n) (c : First n 2) (m : First n 1)
    (x : Perfect (network (relaxed h c m)) (required (relaxed h c m))) (w : Weights)
    (B : Family n) (sep : Separate B) (cover : ∀v : Fin n, ∃ U∈B,v∈U)
    (tight : ∀U∈B,Tight (physicalBag h c m x w) U) (sizes : ∀U∈B,3≤U.card) :
    ∃ out : List Forest, out.length=5 ∧ (∀f∈out,(cities f).Perm (List.range n)) ∧
      (out.flatMap classEdges).Perm (physicalBag h c m x w) := by
  classical
  let C := edgeList (chosen c); let M := edgeList (chosen m)
  let R := heavyBag (relaxed h c m) (chosen x) C M w
  let H := physicalBag h c m x w
  let ts := paint B M R
  let ext := links ts
  have blocks (U) (hu : U∈B) := And.intro (sizes U hu) (tight U hu)
  obtain ⟨outside,one⟩ := OrdinaryTightRainbowExternal.physical h c m x w B sep blocks
  change ts.map Prod.snd=connecting B H at outside
  have bill : ((List.finRange 5).flatMap ext).Perm (connecting B H) := outside ▸ partition ts
  have chooseRow (U : Finset (Fin n)) (hu : U∈B) : ∃ r, RowOK H ext U r :=
    OrdinaryTightKiteRows.physical h c m x w B U hu (tight U hu) (sizes U hu) ext bill (one U hu)
  let row (U : Finset (Fin n)) : Fin 5 → Path Nat :=
    if hu : U∈B then (chooseRow U hu).choose else fun _ => .single 0
  refine ⟨packed n B M R row,packed_spec h c m x w B sep cover tight sizes row ?_⟩
  change ∀U∈B,RowOK H ext U (row U)
  intro U hu
  simpa only [row,dif_pos hu] using (chooseRow U hu).choose_spec

end OrdinaryTightKitePhysical
#print axioms OrdinaryTightKitePhysical.blockList_perm
#print axioms OrdinaryTightKitePhysical.packed_spec
#print axioms OrdinaryTightKitePhysical.five
