import OrdinaryExteriorMixedGroups
import OrdinaryExteriorPhysicalPortCap
import OrdinaryExteriorTreeDegree
import OrdinaryExteriorTreeIndex
import OrdinaryExteriorTreeRanking

/-! A separate exterior coloring for a forest of neighboring cycle blocks.
Local incidence limits replace the greedy sum of the four endpoint degrees. -/
namespace OrdinaryExteriorTreeAlgorithm
open OrdinaryFactor OrdinaryInitialOptimization OrdinaryInitialPipeline OrdinaryRelaxedCover
  OrdinarySourceTightQuotient OrdinarySourceForestDensity OrdinarySourceTightSets OrdinarySourceOrientation
  OrdinarySourceTightPacking OrdinaryTightRainbowRequests OrdinaryTightKitePhysical OrdinaryTightRainbowExternal
  OrdinaryTightKiteGuarantee OrdinaryFiveSimpleSource OrdinaryColors TourAlgorithm PathSplice Finset
open OrdinaryUncoveredRimAlgorithm (family)
open OrdinaryExteriorThroughAlgorithm (idOf tryPalette?)
open OrdinaryTriangleQuotient (project)
open OrdinaryExteriorMixedGroups (group square)
open OrdinaryExteriorTreeIndex (tree Loopless OrderedSupport)
open OrdinaryExteriorTreeDegree (Caps incident)
open OrdinaryExteriorTreeForests (arrange ranked_order)
variable {n : Nat}
attribute [local instance 2000] instBEqOfDecidableEq
set_option maxHeartbeats 1500000

/-- Include the default index of an unowned city. It is isolated in the
physical quotient and introduces no incidences. -/
def blocks (B : Family n) := List.range ((blockList n B).length+1)

def ranks (B : Family n) (es : List Edge) := OrdinaryExteriorLeafOrder.ranks (es.map (project (idOf B))) (blocks B)

def ownerIndex (B : Family n) (es : List Edge) (v : Nat) := ranks B es (idOf B v)

def eligible (B : Family n) (es : List Edge) :=
  let p:=ownerIndex B es
  Loopless es p ∧ OrderedSupport es p ∧ ∀v,(incident es p v).length≤10
instance (B : Family n) (es : List Edge) : Decidable (eligible B es) := by unfold eligible; dsimp only; infer_instance

def colors (B : Family n) (H : List Edge) (i : Fin 5) :=
  let es:=connecting B H; let p:=ownerIndex B es
  arrange (project (idOf B)) (OrdinaryExteriorTreeDegree.palette es p (group B H) (tree es p) i)

/-- Use array-valued stages so a partially applied colour function cannot
repeat a local edge colouring during subsequent parent or path lookups. -/
private abbrev Stored (b : Nat) (α : Type) := {a : Array α // a.size=b}

private def fill {b : Nat} {α : Type} (f : Fin b → α) : Stored b α := ⟨Array.ofFn f,by simp⟩
private def fetch {b : Nat} {α : Type} (a : Stored b α) (i : Fin b) := a.val[i.val]'(by rw [a.property]; exact i.isLt)
private theorem fetch_fill {b : Nat} {α : Type} (f : Fin b → α) : fetch (fill f)=f := by
  funext i; simp [fetch,fill]

private def cityLookup {α : Type} (n : Nat) (f : Nat → α) (a : Stored n α) (v : Nat) : α :=
  if h : v<n then fetch a ⟨v,h⟩ else f v
private theorem city_fill {α : Type} (n : Nat) (f : Nat → α) : cityLookup n f (fill (fun i : Fin n => f i.val))=f := by
  funext v; simp [cityLookup,fetch_fill]

private abbrev Shade := Fin 5
@[noinline] private def fromAssignments (proj : Edge → Edge) (es : List Edge) (a : Stored es.length Shade) :=
  fill (fun i => arrange proj (OrdinaryExteriorTreeDegree.edges es (fetch a) i))

@[noinline] private def fromTables {b : Nat} (proj : Edge → Edge) (es : List Edge) (p : Nat → Fin b)
    (loc : Stored b (Stored es.length Shade)) (tables : Stored b (List Shade)) :=
  fromAssignments proj es (fill (fun j : Fin es.length => let v:=p es[j.val].1
    OrdinaryExteriorTreePermutations.lookup (fetch tables v) (fetch (fetch loc v) j)))

@[noinline] private def fromLocal {b : Nat} (proj : Edge → Edge) (es : List Edge) (p : Nat → Fin b)
    (loc : Stored b (Stored es.length Shade)) :=
  fromTables proj es p loc (fill (OrdinaryExteriorTreePermutations.table (tree es p) (fun v => fetch (fetch loc v))))

@[noinline] private def fromCities (B : Family n) (H : List Edge) (es : List Edge)
    (owners : Stored n (Fin ((blocks B).length+1))) (groups : Stored n Nat) :=
  let p:=cityLookup n (ownerIndex B es) owners; let g:=cityLookup n (group B H) groups
  let loc:=OrdinaryExteriorTreeLocal.localColor (incident es p) (OrdinaryExteriorTreeDegree.site es p g)
    (OrdinaryExteriorTreeDegree.neighbor es p)
  fromLocal (project (idOf B)) es p (fill (fun v => fill (loc v)))

def paletteData (B : Family n) (H : List Edge) : {a : Array (List Edge) // a.size=5} :=
  let es:=connecting B H
  fromCities B H es (fill (fun i : Fin n => ownerIndex B es i.val)) (fill (fun i : Fin n => group B H i.val))

private def cachedColors (B : Family n) (H : List Edge) : Palette := fetch (paletteData B H)

@[csimp] private theorem colors_eq_cached : @colors=@cachedColors := by
  funext n B H i
  simp only [cachedColors,paletteData,fromCities,fromLocal,fromTables,fromAssignments,fetch_fill,city_fill,
    colors,OrdinaryExteriorTreeDegree.palette,OrdinaryExteriorTreeDegree.color,OrdinaryExteriorTreePermutations.edgeColor]
  rfl

theorem data_colors (B : Family n) (H : List Edge) :
    (fun i : Fin 5 => (paletteData B H).val[i.val]'(by rw [(paletteData B H).property]; exact i.isLt))=colors B H :=
  congrFun (congrFun (congrFun colors_eq_cached.symm n) B) H

def raw? (cs : List (List (Fin n))) (H : List Edge) (w : Weights) : Option (Tour (List.range n)) :=
  let B:=family cs
  if eligible B (connecting B H) then tryPalette? cs H w (colors B H) else none

/-- Construct the five ordered path forests on the physical occurrences. -/
theorem geometry (B : Family n) (H : List Edge) (sep : Separate B)
    (simple : let es:=connecting B H; Loopless es (ownerIndex B es))
    (ordered : let es:=connecting B H; OrderedSupport es (ownerIndex B es))
    (caps : let es:=connecting B H; Caps es (ownerIndex B es) (group B H)) :
    ((List.finRange 5).flatMap (colors B H)).Perm (connecting B H) ∧
    (∀i,OrdinaryTriangleQuotient.OrderedForest (((colors B H) i).map (project (idOf B)))) ∧
    ∀i,((endpoints (colors B H i)).map (group B H)).Nodup := by
  let es:=connecting B H; let p:=ownerIndex B es; let g:=group B H
  let T:=tree es p; let orig:=OrdinaryExteriorTreeDegree.palette es p g T
  have coh (u v : Nat) (eq : g u=g v) : p u=p v := congrArg (ranks B es)
    ((OrdinaryExteriorMixedGroups.coherent B H sep u).symm.trans
      ((congrArg (idOf B) eq).trans (OrdinaryExteriorMixedGroups.coherent B H sep v)))
  obtain ⟨bill,loop,rows⟩ := OrdinaryExteriorTreeDegree.geometry es p g T coh
    (OrdinaryExteriorTreeIndex.cover es p simple) (OrdinaryExteriorTreeIndex.ends es p simple ordered) caps
  change ((List.finRange 5).flatMap orig).Perm es at bill
  let rank := fun v => (ranks B es v).val
  have each (i : Fin 5) : (colors B H i).Perm (orig i) ∧
      OrdinaryTriangleQuotient.OrderedForest ((colors B H i).map (project (idOf B))) := by
    obtain ⟨two,unique,_⟩ := rows i
    apply ranked_order (idOf B) rank (orig i) _ unique two
    intro e he eq
    have mem : e∈es := bill.mem_iff.mp (List.mem_flatMap.mpr ⟨i,List.mem_finRange i,he⟩)
    obtain ⟨j,rfl⟩ := List.mem_iff_get.mp mem
    exact loop j (Fin.ext eq)
  refine ⟨(List.Perm.flatMap_left _ (fun i _ => (each i).1)).trans bill,fun i => (each i).2,?_⟩
  intro i
  have pm := (each i).1.flatMap_right (fun e : Edge => [e.1,e.2])
  exact (pm.map g).nodup_iff.mpr (rows i).2.2

variable (h : 5≤n) (c : First n 2) (m : First n 1) (x : Third (relaxed h c m)) (w : Weights)
def run? := raw? (cyclesOf c) (physicalBag h c m x w) w

theorem succeeds_indexed (sym : ∀u v,w u v=w v u) (nn : ∀u v,0≤w u v)
    (simple : let B:=family (cyclesOf c); let es:=connecting B (physicalBag h c m x w); Loopless es (ownerIndex B es))
    (ordered : let B:=family (cyclesOf c); let es:=connecting B (physicalBag h c m x w); OrderedSupport es (ownerIndex B es))
    (caps : let B:=family (cyclesOf c); let H:=physicalBag h c m x w; let es:=connecting B H
      Caps es (ownerIndex B es) (group B H))
    (cycles : let B:=family (cyclesOf c); let H:=physicalBag h c m x w
      ∀r∈cyclesOf c,square H r.toFinset ∨ OrdinaryExteriorGroupAlgorithm.BlockOK H (colors B H) r w) :
    (run? h c m x w).isSome=true := by
  let B:=family (cyclesOf c); let H:=physicalBag h c m x w; let es:=connecting B H
  have active : eligible B es := ⟨simple,ordered,fun v => (caps v).1⟩
  obtain ⟨bill,forest,fresh⟩ := geometry B H (OrdinaryChordCreditGuarantee.partition c).1 simple ordered caps
  have good := OrdinaryExteriorMixedGroups.sufficient_for h c m x w (colors B H) sym nn bill forest fresh cycles
  simpa only [run?,raw?,if_pos active] using good

/-- The order and all color maps are computed from the selected input.
The structural support test refers to the simple undirected quotient
and permits multiple physical crossings between neighboring blocks. -/
theorem succeeds (sym : ∀u v,w u v=w v u) (nn : ∀u v,0≤w u v)
    (forest : let B:=family (cyclesOf c); let es:=connecting B (physicalBag h c m x w)
      OrdinaryExteriorLeafOrder.Forest (es.map (project (idOf B))) (blocks B))
    (caps : let B:=family (cyclesOf c); let H:=physicalBag h c m x w; let es:=connecting B H
      Caps es (ownerIndex B es) (group B H))
    (cycles : let B:=family (cyclesOf c); let H:=physicalBag h c m x w
      ∀r∈cyclesOf c,square H r.toFinset ∨ OrdinaryExteriorGroupAlgorithm.BlockOK H (colors B H) r w) :
    (run? h c m x w).isSome=true := by
  let B:=family (cyclesOf c); let es:=connecting B (physicalBag h c m x w)
  have incl (u : Nat) : idOf B u∈blocks B := List.mem_range.mpr (Nat.lt_succ_of_le (List.indexOf_le_length ..))
  have covered : OrdinaryExteriorTreeRanking.Covered es (idOf B) (blocks B) := fun e _ => ⟨incl _,incl _⟩
  have cross := OrdinaryExteriorCityAlgorithm.crossing_ids B (OrdinaryChordCreditGuarantee.partition c).1
    (OrdinaryExteriorCityAlgorithm.listed_blocks c) (physicalBag h c m x w)
  exact succeeds_indexed h c m x w sym nn (OrdinaryExteriorTreeRanking.loopless es _ _ covered cross forest)
    (OrdinaryExteriorTreeRanking.ordered es _ _ covered cross forest) caps cycles

theorem correct (even : n%2=0) (sym : ∀u v,w u v=w v u)
    (co : OptimalFirst w c) (mo : OptimalFirst w m) (xo : OptimalThird (relaxed h c m) w x)
    (t : Tour (List.range n)) (hit : run? h c m x w=some t) :
    4*cycleCost w (exact w (List.range n)).val≤5*cycleCost w t.val := by
  unfold run? raw? at hit; dsimp only at hit
  split at hit
  · exact OrdinaryExteriorThroughAlgorithm.with_palette_correct h c m x w _ even sym co mo xo t hit
  · contradiction

/-- A price-independent local class: every cycle is a tight square or
a triangle of any internal multiplicities.
The costs of joining different blocks are arbitrary nonnegative prices. -/
theorem four_fifths (even : n%2=0) (sym : ∀u v,w u v=w v u) (nn : ∀u v,0≤w u v)
    (co : OptimalFirst w c) (mo : OptimalFirst w m) (xo : OptimalThird (relaxed h c m) w x)
    (forest : let B:=family (cyclesOf c); let es:=connecting B (physicalBag h c m x w)
      OrdinaryExteriorLeafOrder.Forest (es.map (project (idOf B))) (blocks B))
    (caps : let B:=family (cyclesOf c); let es:=connecting B (physicalBag h c m x w); let p:=ownerIndex B es
      ∀v,(incident es p v).length≤10 ∧ ∀q,((incident es p v).filter (fun j => OrdinaryExteriorTreeDegree.neighbor es p v j==q)).length≤5)
    (cycles : let H:=physicalBag h c m x w
      ∀r∈cyclesOf c,square H r.toFinset ∨ r.length=3) :
    ∃t : Tour (List.range n),run? h c m x w=some t ∧
      4*cycleCost w (exact w (List.range n)).val≤5*cycleCost w t.val := by
  let B:=family (cyclesOf c); let H:=physicalBag h c m x w; let es:=connecting B H; let p:=ownerIndex B es
  have limits : Caps es p (group B H) := fun v => ⟨(caps v).1,
    fun y => (OrdinaryExteriorPhysicalPortCap.sites h c m x w p v y).trans (by decide : 4≤5),(caps v).2⟩
  have ok := succeeds h c m x w sym nn forest limits (fun r hr => (cycles r hr).imp_right (fun tri => Or.inr (Or.inr tri)))
  obtain ⟨t,hit⟩ := Option.isSome_iff_exists.mp ok
  exact ⟨t,hit,correct h c m x w even sym co mo xo t hit⟩

end OrdinaryExteriorTreeAlgorithm
#print axioms OrdinaryExteriorTreeAlgorithm.geometry
#print axioms OrdinaryExteriorTreeAlgorithm.succeeds_indexed
#print axioms OrdinaryExteriorTreeAlgorithm.correct
#print axioms OrdinaryExteriorTreeAlgorithm.succeeds
#print axioms OrdinaryExteriorTreeAlgorithm.four_fifths
