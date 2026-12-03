import OrdinarySourceTightPacking
import OrdinarySourceTightQuotient

/-! Exact edge and city accounting for a partition that covers every
city. All endpoint labels and repeated edge occurrences are preserved. -/
namespace OrdinaryTightKitePartition
open OrdinarySourceTightQuotient OrdinarySourceForestDensity OrdinaryColors Finset
open PathSplice (Path)
open OrdinarySourceTightPacking (towns internal outsideCities span_towns towns_mem)
variable {n : Nat}

/-- A physical edge in a covered family is external precisely when
no selected block contains both its endpoints. -/
theorem split (B : Family n) (H : List Edge) (cover : ∀v : Fin n,∃U∈B,v∈U)
    (fit : ∀e∈H,e.1<n ∧ e.2<n) : (connecting B H++internal B.toList H).Perm H := by
  let p (e : Edge) := B.toList.any (fun U => OrdinarySourceTightPacking.inside U e)
  have covers (v : Nat) (hv : v<n) : v∈labels (joined B) := by
    obtain ⟨U,hU,hu⟩ := cover ⟨v,hv⟩
    exact mem_image.mpr ⟨(⟨v,hv⟩ : Fin n),mem_biUnion.mpr ⟨U,hU,hu⟩,rfl⟩
  have opposite : connecting B H = H.filter (fun e => !p e) := by
    apply List.filter_congr
    intro e he
    have both : inside (joined B) e := ⟨covers e.1 (fit e he).1,covers e.2 (fit e he).2⟩
    have owned : p e=true ↔ ∃U∈B,inside U e := by
      simp only [p,List.any_eq_true,Finset.mem_toList,OrdinarySourceTightPacking.inside,decide_eq_true_eq,inside]
    by_cases inner : ∃U∈B,inside U e
    · simp [crosses,inner,owned.mpr inner]
    · have off : p e=false := Bool.eq_false_iff.mpr (fun pos => inner (owned.mp pos))
      simp [crosses,both,inner,off]
  rw [opposite]
  exact List.perm_append_comm.trans (List.filter_append_perm p H)

theorem disjoint_list (B : Family n) (sep : Separate B) : B.toList.Pairwise Disjoint :=
  B.nodup_toList.pairwise_of_forall_ne (fun U hU V hV => sep U (mem_toList.mp hU) V (mem_toList.mp hV))

/-- The selected paths visit exactly the original cities once for
each color, including when the blocks have different sizes. -/
theorem span (B : Family n) (sep : Separate B) (cover : ∀v : Fin n,∃U∈B,v∈U)
    (row : Finset (Fin n) → Path Nat) (each : ∀U∈B,(row U).vertices.Perm (towns U)) :
    (PathSplice.cities (B.toList.map row)).Perm (List.range n) := by
  have full : outsideCities B.toList=[] := by
    apply List.filter_eq_nil_iff.mpr
    intro v hv
    let i : Fin n := ⟨v,List.mem_range.mp hv⟩
    obtain ⟨U,hU,hu⟩ := cover i
    have contains : v∈B.toList.flatMap towns := List.mem_flatMap.mpr
      ⟨U,mem_toList.mpr hU,(towns_mem U v).mpr (mem_image.mpr ⟨i,hu,rfl⟩)⟩
    simp [contains]
  have original := span_towns B.toList (disjoint_list B sep)
  rw [full,List.append_nil] at original
  have paths := List.Perm.flatMap_left B.toList (fun U hU => each U (mem_toList.mp hU))
  simpa only [PathSplice.cities,List.flatMap_map,Function.comp_def] using paths.trans original

end OrdinaryTightKitePartition
#print axioms OrdinaryTightKitePartition.split
#print axioms OrdinaryTightKitePartition.span
