import OrdinaryTightRainbowRequests
import OrdinaryTightRainbowPorts

/-! Arrange the five paths inside one tight triangle or square so every
colored external occurrence attaches at its requested physical endpoint. -/
namespace OrdinaryTightKiteRows
open OrdinaryFactor OrdinaryInitialOptimization OrdinaryInitialPipeline OrdinaryRelaxedCover
  OrdinarySourceTightPacking OrdinarySourceTightQuotient OrdinarySourceForestDensity OrdinarySourceTightSets
  OrdinarySourceOrientation OrdinaryTightRainbowRequests OrdinaryColors OrdinaryTwoColors TourAlgorithm PathSplice Finset
variable {n : Nat}
set_option maxHeartbeats 1500000

theorem physical (h : 5≤n) (c : First n 2) (m : First n 1)
    (x : Perfect (network (relaxed h c m)) (required (relaxed h c m))) (w : Weights)
    (B : Family n) (U : Finset (Fin n)) (hu : U∈B) (tight : Tight (physicalBag h c m x w) U)
    (large : 3≤U.card) (ext : Palette)
    (bill : ((List.finRange 5).flatMap ext).Perm (connecting B (physicalBag h c m x w)))
    (one : ∀i,(around U (ext i)).length≤1) :
    ∃ row : Fin 5 → Path Nat,
      (∀i,(row i).vertices.Perm (towns U)) ∧
      ((List.finRange 5).flatMap (fun i => pathEdges (row i))).Perm
        ((physicalBag h c m x w).filter (OrdinarySourceTightPacking.inside U)) ∧
      ∀i,∀e∈ext i,∀v∈labels U,(v=e.1 ∨ v=e.2) → endpoint v (row i) := by
  let H := physicalBag h c m x w
  obtain ⟨base,span,insideBill⟩ := local_paths h c m x w U tight
  have limits := OrdinarySourceTightBoundary.physical h c m x w U tight
  have cap := slots U B hu H ext bill
  have len : (towns U).length=U.card := by simp [towns]
  have small : (towns U).length=3 ∨ ((towns U).length=4 ∧ (requests U ext).card≤2) := by
    rw [len]
    rcases limits with pair|tri|sq
    · omega
    · exact Or.inl tri.1
    · exact Or.inr ⟨sq.1,cap.trans_eq sq.2⟩
  have degree (i : Fin 5) (ri : i∈requests U ext) :
      ((requests U ext).filter (fun j => site U ext j=site U ext i)).card+
      (endpoints ((List.finRange 5).flatMap (fun j => pathEdges (base j)))).count (site U ext i)≤9 := by
    let v := site U ext i
    have account := charge U B hu v H ext bill
    have same := (insideBill.flatMap_right (fun e => [e.1,e.2])).count_eq v
    change (endpoints ((List.finRange 5).flatMap (fun j => pathEdges (base j)))).count v =
      (endpoints (H.filter (OrdinarySourceTightPacking.inside U))).count v at same
    have here : v∈labels U := (towns_mem ..).mp (at_block ri)
    obtain ⟨z,_,eq⟩ := mem_image.mp here
    have limit : (endpoints H).count v ≤ 9 := eq ▸ (source_facts h c m x w).2.2 z
    rw [same]
    exact account.trans limit
  have nd : (towns U).Nodup := (U.sort_nodup (·≤·)).map Fin.val_injective
  obtain ⟨perm,ports⟩ := OrdinaryTightRainbowPorts.assign (towns U) base nd span (requests U ext)
    (site U ext) small (fun _ r => at_block r) degree
  let row i := base (perm i)
  have rearr : ((List.finRange 5).map perm).Perm (List.finRange 5) := by
    apply (List.perm_ext_iff_of_nodup ((List.nodup_finRange _).map perm.injective) (List.nodup_finRange _)).mpr
    intro i; simp [perm.surjective i]
  refine ⟨row,fun i => span (perm i),?_,?_⟩
  · have eq := rearr.flatMap_right (fun i => pathEdges (base i))
    rw [List.flatMap_map] at eq
    exact eq.trans insideBill
  · intro i e he v hv endp
    have all : e∈(List.finRange 5).flatMap ext := List.mem_flatMap.mpr ⟨i,by simp,he⟩
    have out := of_decide_eq_true (List.mem_filter.mp (bill.mem_iff.mp all)).2
    have no : ¬(e.1∈labels U ∧ e.2∈labels U) := fun both => out.2 ⟨U,hu,both⟩
    obtain ⟨req,atCity⟩ := read_port (one i) he hv endp no
    exact atCity ▸ ports i req

end OrdinaryTightKiteRows
#print axioms OrdinaryTightKiteRows.physical
