import OrdinaryExteriorBranchPalette
import OrdinaryExteriorBlockPieces
import OrdinaryExteriorFullTriangle

/-! Ordinary four-fifths on every forest of selected triangles and tight
squares having at most five crossing occurrences per adjacent pair.
There is no bound on a block's total crossing degree in the hypotheses. -/
namespace OrdinaryExteriorBranchAlgorithm
open OrdinaryFactor OrdinaryInitialOptimization OrdinaryInitialPipeline OrdinaryRelaxedCover
  OrdinarySourceTightQuotient OrdinarySourceForestDensity OrdinarySourceTightSets OrdinarySourceOrientation
  OrdinarySourceTightPacking OrdinaryTightRainbowRequests OrdinaryTightKitePhysical OrdinaryTightRainbowExternal
  OrdinaryTightKiteGuarantee OrdinaryFiveSimpleSource OrdinaryColors TourAlgorithm PathSplice Finset
open OrdinaryExteriorThroughAlgorithm (idOf)
open OrdinaryExteriorThroughPorts (pins pins_length pin_mem)
open OrdinaryExteriorMixedGroups (square group)
open OrdinaryUncoveredRimAlgorithm (family)
open OrdinaryExteriorTreeAlgorithm (blocks colors)
open OrdinaryExteriorBlockPieces (Local)
open OrdinaryChordThreeCutAlgorithm (CanPay)
open private triangle_fresh from OrdinaryExteriorMixedGroups
variable {n : Nat}
attribute [local instance 2000] instBEqOfDecidableEq
set_option maxHeartbeats 1500000

private def selected (cs : List (List (Fin n))) (U : Finset (Fin n)) :=
  (cs.find? (fun xs => decide (xs.toFinset=U))).getD []

private theorem found (cs : List (List (Fin n))) (U : Finset (Fin n)) (hu : U∈family cs) :
    selected cs U∈cs ∧ (selected cs U).toFinset=U := by
  obtain ⟨r,hr,rU⟩ := List.mem_map.mp (List.mem_toFinset.mp hu)
  obtain ⟨xs,hit⟩ := Option.isSome_iff_exists.mp (List.find?_isSome.mpr ⟨r,hr,decide_eq_true rU⟩ :
    (cs.find? (fun r => decide (r.toFinset=U))).isSome=true)
  have eq := of_decide_eq_true (List.find?_some (p:=fun r : List (Fin n) => decide (r.toFinset=U)) hit)
  simpa only [selected,hit,Option.getD_some] using And.intro (List.mem_of_find?_eq_some hit) eq

def singleRows (cs : List (List (Fin n))) (H : List Edge) (w : Weights) (ext : Palette) (U : Finset (Fin n)) (i : Fin 5) : Forest :=
  [OrdinaryChordThreeCutAlgorithm.row cs H w ext U i]

def rows (cs : List (List (Fin n))) (H : List Edge) (w : Weights) (ext : Palette) (U : Finset (Fin n)) : Fin 5 → Forest :=
  let old:=singleRows cs H w ext U
  if square H U ∨ degree U (connecting (family cs) H)≤10 then old
  else match selected cs U with
    | [u,v,z] => OrdinaryExteriorFullTriangle.rows u.val v.val z.val ext
    | _ => old

private theorem single_ok (cs : List (List (Fin n))) (H : List Edge) (w : Weights) (ext : Palette)
    (U : Finset (Fin n)) (can : CanPay cs H w ext U) : Local w H U (singleRows cs H w ext U) ext := by
  obtain ⟨span,cost,ports⟩ := OrdinaryChordThreeCutAlgorithm.choose_row cs H w ext U can
  refine ⟨fun i => ?_,?_,?_⟩
  · simpa only [singleRows,cities,List.flatMap_cons,List.flatMap_nil,List.append_nil] using span i
  · simpa only [singleRows,classEdges,List.flatMap_cons,List.flatMap_nil,List.append_nil,OrdinaryTightKiteSearch.fullBag] using cost
  · intro i q hq
    obtain ⟨atU,e,he,eq⟩ := (pin_mem _ _ _).mp hq
    exact ⟨_,List.mem_singleton_self _,ports i e he q atU eq⟩

private theorem row_ok (h : 5≤n) (c : First n 2) (m : First n 1) (x : Third (relaxed h c m)) (w : Weights)
    (nn : ∀u v,0≤w u v) (ext : Palette)
    (bill : ((List.finRange 5).flatMap ext).Perm (connecting (family (cyclesOf c)) (physicalBag h c m x w)))
    (fresh : ∀i,((endpoints (ext i)).map (group (family (cyclesOf c)) (physicalBag h c m x w))).Nodup)
    (room : let B:=family (cyclesOf c); let es:=connecting B (physicalBag h c m x w)
      ∀U∈B,degree U es≤10 → ∀i,(pins U (ext i)).length≤2)
    (cycles : ∀r∈cyclesOf c,square (physicalBag h c m x w) r.toFinset ∨ r.length=3)
    (U : Finset (Fin n)) (hu : U∈family (cyclesOf c)) :
    let cs:=cyclesOf c; let H:=physicalBag h c m x w
    Local w H U (rows cs H w ext U) ext := by
  let cs:=cyclesOf c; let B:=family cs; let H:=physicalBag h c m x w; let es:=connecting B H
  obtain ⟨sep,cover⟩ := OrdinaryChordCreditGuarantee.partition c
  obtain ⟨hr,eq⟩ := found cs U hu
  let r:=selected cs U
  change r∈cs at hr
  change r.toFinset=U at eq
  have simple := (List.nodup_flatten.mp (cyclesOf_unique c)).1 r hr
  have oldFresh (i : Fin 5) := triangle_fresh B H _ (fresh i)
  have distinct (i : Fin 5) : (endpoints (ext i)).Nodup := List.Nodup.of_map _ (fresh i)
  have cross (i : Fin 5) (e : Edge) (he : e∈ext i) := of_decide_eq_true (List.mem_filter.mp (bill.mem_iff.mp
    (List.mem_flatMap.mpr ⟨i,List.mem_finRange i,he⟩))).2
  change Local w H U (rows cs H w ext U) ext
  unfold rows
  dsimp only
  by_cases sq : square H U
  · rw [if_pos (Or.inl sq)]
    apply single_ok
    rw [←eq] at sq hu ⊢
    have once (i : Fin 5) := OrdinaryExteriorMixedGroups.once B H sep _ hu sq (ext i) (cross i) (fresh i)
    exact OrdinaryExteriorCityAlgorithm.block_canPay h c m x w nn r hr B hu ext bill distinct
      (fun i => (pins_length B _ hu _ (cross i)).le.trans ((once i).trans (by decide : 1≤2))) (.inr (.inr (.inl ⟨sq.2,once⟩)))
  have tri := (cycles r hr).resolve_left (fun s => sq (eq ▸ s))
  by_cases small : degree U es≤10
  · rw [if_pos (Or.inr small)]
    apply single_ok
    have slots := room U hu small
    rw [←eq] at hu slots ⊢
    exact OrdinaryExteriorGroupAlgorithm.block_canPay h c m x w nn r hr B sep cover hu ext bill oldFresh slots (.inr (.inr tri))
  obtain ⟨u,v,z,triple⟩ := List.length_eq_three.mp tri
  have selectedEq : selected cs U=[u,v,z] := triple
  rw [if_neg (not_or.mpr ⟨sq,small⟩),selectedEq]
  rw [triple] at eq hr simple
  have high : 10<degree [u,v,z].toFinset es := eq ▸ Nat.lt_of_not_ge small
  obtain ⟨span,copies,free⟩ := OrdinaryExteriorFullTriangle.physical h c m x w u v z hr high ext bill
  have pm : ([u,v,z].map Fin.val).Perm (towns [u,v,z].toFinset) :=
    ((([u,v,z].toFinset.sort_perm_toList (·≤·)).trans (List.toFinset_toList simple)).symm).map _
  rw [←eq]
  exact ⟨fun i => (span i).trans pm,(total_perm (fun e : Edge => w e.1 e.2) copies).symm.le,free⟩

def solve (cs : List (List (Fin n))) (H : List Edge) (w : Weights) : Tour (List.range n) :=
  let B:=family cs; let ext:=colors B H
  OrdinaryExteriorBlockPieces.solve w B (rows cs H w ext) ext

/-- The path searches inspect the same five exterior lists many times.
Pass their values across a non-inlined boundary before examining the blocks. -/
@[noinline] private def stored (cs : List (List (Fin n))) (H : List Edge) (w : Weights)
    (a : Array (List Edge)) (size : a.size=5) : Tour (List.range n) :=
  let ext : Palette := fun i => a[i.val]'(by rw [size]; exact i.isLt)
  OrdinaryExteriorBlockPieces.solve w (family cs) (rows cs H w ext) ext

private def cachedSolve (cs : List (List (Fin n))) (H : List Edge) (w : Weights) : Tour (List.range n) :=
  let a:=OrdinaryExteriorTreeAlgorithm.paletteData (family cs) H
  stored cs H w a.val a.property

@[csimp] private theorem solve_eq_cached : @solve=@cachedSolve := by
  funext n cs H w
  simp only [solve,cachedSolve,stored,OrdinaryExteriorTreeAlgorithm.data_colors]

variable (h : 5≤n) (c : First n 2) (m : First n 1) (x : Third (relaxed h c m)) (w : Weights)

def supported (cs : List (List (Fin n))) (H : List Edge) :=
  cs.all (fun r => decide (r.length=3 ∨ square H r.toFinset))

private def trial (cs : List (List (Fin n))) (H : List Edge) (w : Weights) : Option (Tour (List.range n)) :=
  if supported cs H then
    let t:=solve cs H w
    if edgeWeight w H≤5*cycleCost w t.val then some t else none
  else none

private theorem accepted (cs : List (List (Fin n))) (H : List Edge) (w : Weights)
    (active : supported cs H=true) (pay : edgeWeight w H≤5*cycleCost w (solve cs H w).val) :
    trial cs H w=some (solve cs H w) := by
  simp only [trial,active,if_true,eq_self_iff_true,if_pos pay]

def run? := trial (cyclesOf c) (physicalBag h c m x w) w

theorem correct (even : n%2=0) (sym : ∀u v,w u v=w v u)
    (co : OptimalFirst w c) (mo : OptimalFirst w m) (xo : OptimalThird (relaxed h c m) w x)
    (t : Tour (List.range n)) (hit : run? h c m x w=some t) :
    4*cycleCost w (exact w (List.range n)).val≤5*cycleCost w t.val := by
  unfold run? trial at hit; dsimp only at hit
  split at hit
  · split at hit
    · rename_i pay
      cases hit; exact (source_weight h c m x w even sym co mo xo).trans pay
    · contradiction
  · contradiction

/-- Only the simple support and the largest bundle of parallel copies
are restricted. Individual triangles may have all twelve exterior incidences. -/
theorem four_fifths (even : n%2=0) (sym : ∀u v,w u v=w v u) (nn : ∀u v,0≤w u v)
    (co : OptimalFirst w c) (mo : OptimalFirst w m) (xo : OptimalThird (relaxed h c m) w x)
    (forest : let B:=family (cyclesOf c); let es:=connecting B (physicalBag h c m x w)
      OrdinaryExteriorLeafOrder.Forest (es.map (OrdinaryTriangleQuotient.project (idOf B))) (blocks B))
    (bundles : OrdinaryExteriorBranchPalette.Bundles (family (cyclesOf c)) (physicalBag h c m x w))
    (cycles : ∀r∈cyclesOf c,square (physicalBag h c m x w) r.toFinset ∨ r.length=3) :
    ∃t : Tour (List.range n),run? h c m x w=some t ∧
      4*cycleCost w (exact w (List.range n)).val≤5*cycleCost w t.val := by
  let cs:=cyclesOf c; let B:=family cs; let H:=physicalBag h c m x w; let ext:=colors B H
  let f:=rows cs H w ext
  obtain ⟨bill,peel,fresh,room⟩ := OrdinaryExteriorBranchPalette.physical h c m x w forest bundles
  obtain ⟨sep,cover⟩ := OrdinaryChordCreditGuarantee.partition c
  have localRows := row_ok h c m x w nn ext bill fresh room cycles
  have inhabited (U : Finset (Fin n)) (hu : U∈B) : U.Nonempty := by
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hu)
    rcases cycles r hr with sq|tri
    · exact card_pos.mp (by rw [sq.1]; decide)
    · obtain ⟨u,v,z,rfl⟩ := List.length_eq_three.mp tri; exact ⟨u,by simp⟩
  have geom := OrdinaryExteriorBlockPieces.geometry w H B f ext sep cover inhabited bill (fun i => List.Nodup.of_map _ (fresh i)) peel localRows
  have account := OrdinaryExteriorBlockPieces.account w H B f ext sep cover inhabited bill localRows (source_facts h c m x w).1
  have pay : edgeWeight w H≤5*cycleCost w (solve cs H w).val := account.trans
    (OrdinaryExteriorPieces.charge w (List.range n) (idOf B) _ ext geom sym nn)
  have active : supported cs H=true := List.all_eq_true.mpr (fun r hr => decide_eq_true (Or.symm (cycles r hr)))
  have hit : run? h c m x w=some (solve cs H w) := accepted cs H w active pay
  exact ⟨_,hit,correct h c m x w even sym co mo xo _ hit⟩

end OrdinaryExteriorBranchAlgorithm
#print axioms OrdinaryExteriorBranchAlgorithm.correct
#print axioms OrdinaryExteriorBranchAlgorithm.four_fifths
