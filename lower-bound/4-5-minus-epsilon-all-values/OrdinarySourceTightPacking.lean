import OrdinarySourceSmallCityPaths
import OrdinarySourceFourCityPaths
import OrdinarySourceTightSets

/-! Simultaneous path decompositions inside any disjoint family of tight
sets. Colors have the same indices on every block. -/
namespace OrdinarySourceTightPacking
open OrdinaryFactor OrdinaryInitialOptimization OrdinaryInitialPipeline OrdinaryRelaxedCover
  OrdinarySourceTightSets OrdinarySourceOrientation OrdinarySourceForestDensity OrdinaryColors
  OrdinaryCutDensity OrdinaryFiveSimpleSource TourAlgorithm PathSplice
variable {n : Nat}

def towns (U : Finset (Fin n)) := (U.sort (·≤·)).map Fin.val
def inside (U : Finset (Fin n)) (e : Edge) : Bool := decide (e.1∈labels U ∧ e.2∈labels U)
def internal (blocks : List (Finset (Fin n))) (H : List Edge) :=
  H.filter (fun e => blocks.any (fun U => inside U e))
def outsideCities (blocks : List (Finset (Fin n))) :=
  (List.range n).filter (·∉blocks.flatMap towns)
def forest (blocks : List (Finset (Fin n))) (row : Finset (Fin n) → Fin 5 → Path Nat) (i : Fin 5) : Forest :=
  blocks.map (fun U => row U i) ++ (outsideCities blocks).map Path.single

private theorem disjoint_labels {A B : Finset (Fin n)} (d : Disjoint A B) :
    Disjoint (labels A) (labels B) := by
  apply Finset.disjoint_left.mpr
  intro v va vb
  obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp va
  obtain ⟨b,hb,eq⟩ := Finset.mem_image.mp vb
  exact Finset.disjoint_left.mp d ha ((Fin.ext eq : b=a) ▸ hb)

theorem towns_mem (U : Finset (Fin n)) (v : Nat) : v∈towns U ↔ v∈labels U := by
  simp [towns,labels]

theorem span_towns (blocks : List (Finset (Fin n))) (disj : blocks.Pairwise Disjoint) :
    ((blocks.flatMap towns)++outsideCities blocks).Perm (List.range n) := by
  let bs := blocks.flatMap towns
  have nodup : bs.Nodup := by
    refine List.nodup_flatMap.mpr ⟨fun U _ => (U.sort_nodup (·≤·)).map Fin.val_injective,?_⟩
    exact disj.imp (fun {A B} h v ha hb => Finset.disjoint_left.mp (disjoint_labels h)
      ((towns_mem A v).mp ha) ((towns_mem B v).mp hb))
  have inRange (v : Nat) (mem : v∈bs) : v∈List.range n := by
    obtain ⟨U,_,hm⟩ := List.mem_flatMap.mp mem
    obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp ((towns_mem U v).mp hm)
    exact List.mem_range.mpr a.isLt
  have nd : (bs++outsideCities blocks).Nodup := by
    apply List.nodup_append.mpr
    exact ⟨nodup, (List.nodup_range n).filter _, fun v hv h => ((by
      simpa only [outsideCities,List.mem_filter,decide_eq_true_eq] using h : v∈List.range n ∧ v∉bs)).2 hv⟩
  apply (List.perm_ext_iff_of_nodup nd (List.nodup_range n)).mpr
  intro v
  change v∈bs++outsideCities blocks ↔ _
  simp only [outsideCities,List.mem_append,List.mem_filter,decide_eq_true_eq]
  change v∈bs ∨ v∈List.range n ∧ v∉bs ↔ _
  by_cases hv : v∈bs <;> simp [hv,show v∈bs → v∈List.range n from inRange v] at *

private theorem swap_rows {α β γ : Type} (bs : List α) (cs : List β) (f : α → β → List γ) :
    (cs.flatMap (fun i => bs.flatMap (fun U => f U i))).Perm (bs.flatMap (fun U => cs.flatMap (f U))) := by
  induction bs with
  | nil => simp
  | cons b bs ih =>
    simp only [List.flatMap_cons]
    exact (List.flatMap_append_perm cs (f b) (fun i => bs.flatMap (fun U => f U i))).symm.trans (ih.append_left _)

theorem filters_union {α : Type} (xs : List α) (p q : α → Bool)
    (exclusive : ∀v,p v=true → q v=false) :
    (xs.filter p ++ xs.filter q).Perm (xs.filter (fun e => p e || q e)) := by
  induction xs with
  | nil => simp
  | cons e xs ih =>
    cases a : p e <;> cases b : q e <;> simp [List.filter_cons,a,b] <;>
      first | exact ih | exact ih.cons e | exact List.perm_middle.trans (ih.cons e) | have hy := exclusive e a; simp [b] at hy

theorem merge_bags (blocks : List (Finset (Fin n))) (disj : blocks.Pairwise Disjoint) (H : List Edge) :
    (blocks.flatMap (fun U => H.filter (inside U))).Perm (internal blocks H) := by
  induction blocks with
  | nil => simp [internal]
  | cons B bs ih =>
    obtain ⟨away,sd⟩ := List.pairwise_cons.mp disj
    have exc (e : Edge) (he : inside B e=true) : bs.any (fun U => inside U e)=false := by
      have left : e.1∈labels B := ((decide_eq_true_eq.mp he) : e.1∈labels B ∧ e.2∈labels B).1
      apply Bool.eq_false_iff.mpr
      intro hx
      obtain ⟨U,hb,hu⟩ := List.any_eq_true.mp hx
      have right : e.1∈labels U := ((decide_eq_true_eq.mp hu) : e.1∈labels U ∧ e.2∈labels U).1
      exact Finset.disjoint_left.mp (disjoint_labels (away U hb)) left right
    exact ((ih sd).append_left _).trans (filters_union H (inside B) _ exc)

theorem local_paths (h : 5≤n) (c : First n 2) (m : First n 1)
    (x : Perfect (network (relaxed h c m)) (required (relaxed h c m))) (w : Weights)
    (U : Finset (Fin n)) (sat : Tight (physicalBag h c m x w) U) :
    ∃ row : Fin 5 → Path Nat, (∀i, (row i).vertices.Perm (towns U)) ∧
      ((List.finRange 5).flatMap (fun i => pathEdges (row i))).Perm ((physicalBag h c m x w).filter (inside U)) := by
  let H := physicalBag h c m x w
  have rows : ∃ ps : List (Path Nat), ps.length=5 ∧ (∀p∈ps,p.vertices.Perm (towns U)) ∧
      (ps.flatMap pathEdges).Perm (H.filter (inside U)) := by
    rcases (OrdinarySourceTightSets.counts h c m x w U).mp sat with a | b | d
    · exact OrdinarySourceSmallCityPaths.physical h c m x w U (Or.inl a.1) sat.2
    · exact OrdinarySourceSmallCityPaths.physical h c m x w U (Or.inr b.1) sat.2
    · exact OrdinarySourceFourCityPaths.physical h c m x w U d.1 (by simpa only [d.1] using sat.2)
  obtain ⟨ps,len,pspan,pedges⟩ := rows
  let row : Fin 5 → Path Nat := fun i => ps.get (i.cast len.symm)
  have ofn : (List.finRange 5).map row = ps := by
    rw [← List.ofFn_eq_map]
    exact (List.ofFn_congr len ps.get).symm.trans (List.ofFn_get ps)
  refine ⟨row,fun i => pspan _ (List.get_mem _ _ _),?_⟩
  rw [← ofn,List.flatMap_map] at pedges
  exact pedges

/-- A common set of five colors on all supplied blocks, with singleton paths
on the uncovered cities and exact accounting of internal physical edge copies. -/
theorem physical (h : 5≤n) (c : First n 2) (m : First n 1)
    (x : Perfect (network (relaxed h c m)) (required (relaxed h c m))) (w : Weights)
    (blocks : List (Finset (Fin n))) (disj : blocks.Pairwise Disjoint)
    (tight : ∀U∈blocks,Tight (physicalBag h c m x w) U) :
    ∃ row : Finset (Fin n) → Fin 5 → Path Nat,
      (∀ U∈blocks, ∀ i, (row U i).vertices.Perm (towns U)) ∧
      (∀ i, (PathSplice.cities (forest blocks row i)).Perm (List.range n)) ∧
      ((List.ofFn (forest blocks row)).flatMap classEdges).Perm (internal blocks (physicalBag h c m x w)) := by
  classical
  let H := physicalBag h c m x w
  let row (U : Finset (Fin n)) : Fin 5 → Path Nat :=
    if hu : U∈blocks then (local_paths h c m x w U (tight U hu)).choose else fun _ => .single 0
  have cert (U : Finset (Fin n)) (hu : U∈blocks) :
      (∀i,(row U i).vertices.Perm (towns U)) ∧
      ((List.finRange 5).flatMap (fun i => pathEdges (row U i))).Perm (H.filter (inside U)) := by
    simpa only [row,dif_pos hu,H] using (local_paths h c m x w U (tight U hu)).choose_spec
  refine ⟨row,fun U hu => (cert U hu).1,?_,?_⟩
  · intro i
    have exchange := List.Perm.flatMap_left blocks (fun U hu => (cert U hu).1 i)
    have eq : PathSplice.cities (forest blocks row i) =
        blocks.flatMap (fun U => (row U i).vertices) ++ outsideCities blocks := by
      simp only [forest,PathSplice.cities,List.flatMap_append,List.flatMap_map,Function.comp_apply]
      simp [Path.vertices,Path.first,Path.tail]
    rw [eq]
    exact (exchange.append_right _).trans (span_towns blocks disj)
  · have eq (i : Fin 5) : classEdges (forest blocks row i) = blocks.flatMap (fun U => pathEdges (row U i)) := by
      simp [forest,classEdges,List.flatMap_map,Function.comp_def,pathEdges]
    rw [List.ofFn_eq_map,List.flatMap_map]
    simp only [Function.comp_def,eq]
    exact (swap_rows blocks (List.finRange 5) (fun U i => pathEdges (row U i))).trans
      ((List.Perm.flatMap_left blocks (fun U hu => (cert U hu).2)).trans (merge_bags blocks disj H))

/-- The actual inclusion-maximal nontrivial tight sets. -/
noncomputable def maximalBlocks (n : Nat) (H : List Edge) : Finset (Finset (Fin n)) := by
  classical
  exact Finset.univ.filter (fun U => Tight H U ∧ ∀ V, Tight H V → U⊆V → U=V)

theorem mem_maximal (H : List Edge) (U : Finset (Fin n)) :
    U∈maximalBlocks n H ↔ Tight H U ∧ ∀ V, Tight H V → U⊆V → U=V := by
  classical
  simp [maximalBlocks]

theorem contained (H : List Edge) (U : Finset (Fin n)) (tight : Tight H U) :
    ∃ V∈maximalBlocks n H, U⊆V := by
  classical
  let supers := Finset.univ.filter (fun V : Finset (Fin n) => Tight H V ∧ U⊆V)
  have incl (V) : V∈supers ↔ Tight H V ∧ U⊆V := by simp [supers]
  obtain ⟨V,hV,big⟩ := supers.exists_max_image Finset.card ⟨U,(incl U).mpr ⟨tight,fun _ h => h⟩⟩
  have v := (incl V).mp hV
  refine ⟨V,(mem_maximal H V).mpr ⟨v.1,fun W hW sub => ?_⟩,v.2⟩
  exact Finset.eq_of_subset_of_card_le sub (big W ((incl W).mpr ⟨hW,v.2.trans sub⟩))

theorem maximal_disjoint (h : 5≤n) (c : First n 2) (m : First n 1)
    (x : Perfect (network (relaxed h c m)) (required (relaxed h c m))) (w : Weights) :
    (maximalBlocks n (physicalBag h c m x w)).toList.Pairwise Disjoint := by
  classical
  let H := physicalBag h c m x w
  apply (maximalBlocks n H).nodup_toList.pairwise_of_forall_ne
  intro U hu V hv ne
  obtain ⟨tu,mu⟩ := (mem_maximal H U).mp (Finset.mem_toList.mp hu)
  obtain ⟨tv,mv⟩ := (mem_maximal H V).mp (Finset.mem_toList.mp hv)
  rcases OrdinarySourceTightSets.laminar h c m x w U V tu tv with a|b|d
  · exact (ne (mu V tv a)).elim
  · exact (ne (mv U tu b).symm).elim
  · exact d

/-- All maximal tight blocks, chosen without any input partition. -/
theorem maximal (h : 5≤n) (c : First n 2) (m : First n 1)
    (x : Perfect (network (relaxed h c m)) (required (relaxed h c m))) (w : Weights) :
    let H := physicalBag h c m x w
    let blocks := (maximalBlocks n H).toList
    ∃ row : Finset (Fin n) → Fin 5 → Path Nat,
      (∀ U∈blocks, ∀ i, (row U i).vertices.Perm (towns U)) ∧
      (∀ i, (PathSplice.cities (forest blocks row i)).Perm (List.range n)) ∧
      ((List.ofFn (forest blocks row)).flatMap classEdges).Perm (internal blocks H) := by
  apply physical h c m x w _ (maximal_disjoint h c m x w)
  intro U hu
  exact ((mem_maximal _ U).mp (Finset.mem_toList.mp hu)).1

end OrdinarySourceTightPacking
#print axioms OrdinarySourceTightPacking.physical
#print axioms OrdinarySourceTightPacking.contained
#print axioms OrdinarySourceTightPacking.maximal
