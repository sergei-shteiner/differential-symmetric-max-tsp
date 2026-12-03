import OrdinaryInitialPipeline
import OrdinaryCutDensity

/-! Any tight closed three- or four-city set in the two original factors is
one of the actual marked cycles of the relaxed graph. No optimality or
restriction on the other cycles is needed. -/
namespace OrdinarySourceSmallClosed
open OrdinaryFactor OrdinaryInitialOptimization OrdinaryInitialPipeline OrdinaryRelaxedCover
open OrdinaryKiteCycles OrdinaryColors OrdinaryCutDensity Finset
variable {n : Nat}
set_option maxHeartbeats 1000000

def labels (U : Finset (Fin n)) := U.image Fin.val

private theorem val_mem (U : Finset (Fin n)) (v : Fin n) : v.val ∈ labels U ↔ v∈U := by
  constructor
  · intro h; obtain ⟨x,hx,eq⟩ := Finset.mem_image.mp h; exact (Fin.ext eq : x=v) ▸ hx
  · intro h; exact Finset.mem_image.mpr ⟨v,h,rfl⟩

private theorem across (S : Finset Nat) (a b : Nat)
    (h : (edge a b).1∈S ↔ (edge a b).2∈S) : a∈S ↔ b∈S := by
  rcases Nat.le_total a b with le|le
  · simpa [edge,Nat.min_eq_left le,Nat.max_eq_right le] using h
  · simpa [edge,Nat.min_eq_right le,Nat.max_eq_left le] using h.symm

private theorem monochrome (S : Finset Nat) (xs : List Nat) (a z : Nat)
    (h : ∀ e∈walkEdges a xs z,e.1∈S ↔ e.2∈S) : ∀ v∈a::xs, v∈S ↔ a∈S := by
  induction xs generalizing a with
  | nil => simp
  | cons b xs ih =>
    have ab := across S a b (h _ (List.mem_cons_self ..))
    have step := ih b (fun e he => h e (List.mem_cons_of_mem _ he))
    intro v hv
    rcases List.mem_cons.mp hv with rfl|hs
    · rfl
    · exact (step v hs).trans ab.symm

theorem constant_row (S : Finset Nat) (vs : List Nat)
    (closed : ∀ e∈circuit vs,e.1∈S ↔ e.2∈S) (x : Nat) (hx : x∈vs) (inside : x∈S) :
    ∀ v∈vs,v∈S := by
  cases vs with
  | nil => contradiction
  | cons a xs =>
    have all := monochrome S xs a a closed
    exact fun v hv => (all v hv).mpr ((all x hx).mp inside)

theorem covers (c : First n 2) (z : Fin n) :
    ∃ i : Fin (cyclesOf c).length,z∈(cyclesOf c).get i := by
  have pm := (projected_cover c).2.1
  have hit := pm.mem_iff.mpr (List.mem_range.mpr z.isLt)
  rw [←cyclesOf_labels c] at hit
  obtain ⟨_,hs,hz⟩ := List.mem_flatten.mp hit
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hs
  obtain ⟨v,hv,eq⟩ := List.mem_map.mp hz
  obtain ⟨i,rfl⟩ := List.get_of_mem hr
  exact ⟨i,(Fin.ext eq : v=z) ▸ hv⟩

/-- A nonempty closed union of at most five cities in a simple cycle cover
is exactly one cycle, since each component contains at least three cities. -/
theorem one_cycle (c : First n 2) (U : Finset (Fin n)) (hit : U.Nonempty) (small : U.card≤5)
    (closed : ∀ e∈edgeList (chosen c),e.1∈labels U ↔ e.2∈labels U) :
    ∃ i : Fin (cyclesOf c).length,U=((cyclesOf c).get i).toFinset := by
  let cs := cyclesOf c
  have nd := List.nodup_flatten.mp (cyclesOf_unique c)
  have girth (i : Fin cs.length) : 3≤(cs.get i).toFinset.card := by
    rw [List.toFinset_card_of_nodup (nd.1 _ (List.get_mem ..))]
    have hs : (cs.get i).map Fin.val ∈ (cyclesOf c).map (List.map Fin.val) :=
      List.mem_map.mpr ⟨_,List.get_mem ..,rfl⟩
    rw [cyclesOf_labels] at hs
    simpa only [List.length_map] using (projected_cover c).2.2 _ hs
  have block (i : Fin cs.length) (x : Fin n) (hx : x∈cs.get i) (ux : x∈U) : (cs.get i).toFinset⊆U := by
    have link (e) (he : e∈circuit ((cs.get i).map Fin.val)) := closed e
      ((cyclesOf_edges c).mem_iff.mp (List.mem_flatMap.mpr ⟨_,List.get_mem ..,he⟩))
    have all := constant_row _ _ link _ (List.mem_map.mpr ⟨x,hx,rfl⟩) ((val_mem U x).mpr ux)
    intro v hv; exact (val_mem U v).mp (all v.val (List.mem_map.mpr ⟨v,List.mem_toFinset.mp hv,rfl⟩))
  obtain ⟨x,ux⟩ := hit
  obtain ⟨i,xi⟩ := covers c x
  have first := block i x xi ux
  refine ⟨i,Finset.Subset.antisymm ?_ first⟩
  intro y uy
  by_contra absent
  obtain ⟨j,yj⟩ := covers c y
  have other := block j y yj uy
  have ij : i≠j := by rintro rfl; exact absent (List.mem_toFinset.mpr yj)
  have sep : Disjoint (cs.get i).toFinset (cs.get j).toFinset := by
    apply Finset.disjoint_left.mpr
    intro v a b
    have blocks := List.pairwise_iff_get.mp nd.2
    rcases lt_or_gt_of_ne ij with lt|lt
    · exact blocks i j lt (List.mem_toFinset.mp a) (List.mem_toFinset.mp b)
    · exact blocks j i lt (List.mem_toFinset.mp b) (List.mem_toFinset.mp a)
  have bound := Finset.card_le_card (Finset.union_subset first other)
  rw [Finset.card_union_of_disjoint sep] at bound
  have g := girth i; have k := girth j; omega

theorem align_set (m : List Edge) (r : List (Fin n)) : (align m r).toFinset=r.toFinset := by
  match r with
  | [] | [_] | [_,_] | _::_::_::_::_ => rfl
  | [a,b,c] =>
    simp only [align]; split_ifs <;> ext x <;> simp only [List.mem_toFinset,List.mem_cons,List.not_mem_nil,or_false] <;> tauto

private theorem mark_by_counts (large : 4<n) (cs : List (List (Fin n))) (uniq : cs.flatten.Nodup)
    (es : List Edge) (j : Fin (ofMatching large cs uniq es).cycles.length)
    (r : List (Fin n)) (eq : r=(ofMatching large cs uniq es).cycles.get j)
    (inside : Nat) (count : (es.filter (fun e => e.1∈r.map Fin.val ∧ e.2∈r.map Fin.val)).length=inside)
    (tight : (r.length=3 ∧ inside=1) ∨ (r.length=4 ∧ inside=2)) :
    (ofMatching large cs uniq es).mark j=true := by
  subst r
  let names := ((cs.map (align es)).get j).map Fin.val
  let ct := (es.filter (fun e => e.1∈names ∧ e.2∈names)).length
  change (names.length == 3 && ct == 1 || names.length == 4 && ct == 2)=true
  change ct=inside at count
  rcases tight with t|t
  · have three : names.length=3 := (List.length_map ..).trans t.1
    rw [three,count,t.2]; decide
  · have four : names.length=4 := (List.length_map ..).trans t.1
    rw [four,count,t.2]; decide

/-- The matching count is the same one used by the executable mark
predicate, including after the triangle has been rotated by the constructor. -/
theorem marked (large : 5≤n) (c : First n 2) (m : First n 1) (U : Finset (Fin n))
    (closed : ∀ e∈edgeList (chosen c),e.1∈labels U ↔ e.2∈labels U)
    (tight : (U.card=3 ∧ inner (labels U) (edgeList (chosen m))=1) ∨
             (U.card=4 ∧ inner (labels U) (edgeList (chosen m))=2)) :
    ∃ i : K (relaxed large c m), U=((relaxed large c m).cycles.get i.val).toFinset := by
  obtain ⟨i,eq⟩ := one_cycle c U (Finset.card_pos.mp (by rcases tight with t|t <;> omega))
    (by rcases tight with t|t <;> omega) closed
  let ms := edgeList (chosen m)
  let d := relaxed large c m
  let j : Fin d.cycles.length := ⟨i.val,by change i.val<((cyclesOf c).map (align ms)).length; rw [List.length_map]; exact i.isLt⟩
  let row := d.cycles.get j
  have transformed : row=align ms ((cyclesOf c).get i) := by
    change (((cyclesOf c).map (align ms)).get ⟨i.val,_⟩) = _
    simp only [List.get_eq_getElem,List.getElem_map]
  have same : U=row.toFinset := eq.trans (transformed ▸ (align_set ms ((cyclesOf c).get i)).symm)
  have len : U.card=row.length := same ▸ List.toFinset_card_of_nodup ((List.nodup_flatten.mp d.unique).1 row (List.get_mem ..))
  have mem (v : Nat) : v∈row.map Fin.val ↔ v∈labels U := by
    rw [labels,same]
    simp
  have count : (ms.filter (fun e => e.1∈row.map Fin.val ∧ e.2∈row.map Fin.val)).length = inner (labels U) ms := by
    apply congrArg List.length
    apply List.filter_congr; intro e _; exact decide_eq_decide.mpr (and_congr (mem _) (mem _))
  have bound : (row.length=3 ∧ inner (labels U) ms=1) ∨ (row.length=4 ∧ inner (labels U) ms=2) := by
    rw [←len]; exact tight
  have yes := mark_by_counts large (cyclesOf c) (cyclesOf_unique c) ms j row rfl _ count bound
  refine ⟨⟨j,yes,?_⟩,same⟩
  change row.length=3 ∨ row.length=4
  rcases tight with a|a <;> omega

end OrdinarySourceSmallClosed
#print axioms OrdinarySourceSmallClosed.one_cycle
#print axioms OrdinarySourceSmallClosed.marked
