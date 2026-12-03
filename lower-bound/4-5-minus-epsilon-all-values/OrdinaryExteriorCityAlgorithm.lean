import OrdinaryExteriorCityPalette
import OrdinaryExteriorTriangleFourCopies

/-! A physical city and its contracted block may each be used more than
once. The coloring enforces distinct city endpoints inside every forest.
The local hypotheses include explicit checks for tight triangles and long cycles. -/
namespace OrdinaryExteriorCityAlgorithm
open OrdinaryFactor OrdinaryInitialOptimization OrdinaryInitialPipeline OrdinaryRelaxedCover
  OrdinarySourceTightQuotient OrdinarySourceForestDensity OrdinarySourceTightSets OrdinarySourceOrientation
  OrdinarySourceTightPacking OrdinaryTightRainbowRequests OrdinaryTightKitePhysical OrdinaryTightRainbowExternal
  OrdinaryTightKiteGuarantee OrdinaryFiveSimpleSource OrdinaryColors TourAlgorithm PathSplice Finset
open OrdinaryUncoveredRimAlgorithm (family tightBlock)
open OrdinaryUncoveredRimSource (innerBag)
open OrdinaryExteriorThroughPorts (pins pins_length projected_degree)
open OrdinaryExteriorThroughAlgorithm (idOf tryPalette?)
open OrdinaryChordThreeCutAlgorithm (CanPay)
open OrdinaryTriangleQuotient (project)
open OrdinaryExteriorCityPalette (load)
variable {n : Nat}
attribute [local instance 2000] instBEqOfDecidableEq

def colors (B : Family n) (H : List Edge) : Palette :=
  OrdinaryExteriorCityPalette.color (idOf B) (connecting B H)

def raw? (cs : List (List (Fin n))) (H : List Edge) (w : Weights) :=
  tryPalette? cs H w (colors (family cs) H)

@[noinline] private def tagged? (cs : List (List (Fin n))) (H : List Edge) (w : Weights)
    (ts : List (Fin 5 × Edge)) := tryPalette? cs H w (links ts)

private def cached? (cs : List (List (Fin n))) (H : List Edge) (w : Weights) :=
  let B := family cs
  tagged? cs H w (OrdinaryExteriorCityPalette.paint (idOf B) (connecting B H))

@[csimp] private theorem raw_eq_cached : @raw? = @cached? := rfl

variable (h : 5≤n) (c : First n 2) (m : First n 1) (x : Third (relaxed h c m)) (w : Weights)
def run? := raw? (cyclesOf c) (physicalBag h c m x w) w

/-- Four directly checkable alternatives for a single cycle under the
computed city-aware coloring. -/
def BlockOK (H : List Edge) (ext : Palette) (r : List (Fin n)) (w : Weights) : Prop :=
  (∃u v z, r=[u,v,z] ∧ Tight H r.toFinset ∧ ((∀y∈r,(endpoints H).count y.val≤8) ∨
    ∀j : Fin 3,(innerBag H r.toFinset).count (OrdinaryExteriorTriangleQuotaPrice.side u.val v.val z.val j)=5 →
      (univ.filter (fun i => OrdinaryExteriorTriangleQuotaPrice.labelsReq u.val v.val z.val
        (fun k => pins r.toFinset (ext k)) i=univ.erase j)).card=0)) ∨
  (r.length=3 ∧ ((∃b : Int,0≤b ∧ ∀e∈circuit (r.map Fin.val),w e.1 e.2=b) ∨
    edgeWeight w (innerBag H r.toFinset)≤∑i,OrdinaryExteriorThroughTriangle.rowValue w (r.map Fin.val) (pins r.toFinset (ext i)))) ∨
  (tightBlock H r.toFinset ∧ ∀i,degree r.toFinset (ext i)≤1) ∨
  (5≤r.length ∧ ∃b : Int,0≤b ∧ (∀e∈circuit (r.map Fin.val),b≤w e.1 e.2) ∧
    ∀e∈innerBag H r.toFinset,4*(r.length:Int)*w e.1 e.2≤(5*(r.length:Int)-5)*b)

/-- Each selected cycle occurs in the executable list of quotient blocks. -/
theorem listed_blocks (c : First n 2) (U : Finset (Fin n)) (hu : U∈family (cyclesOf c)) :
    U∈blockList n (family (cyclesOf c)) := by
  let B:=family (cyclesOf c)
  obtain ⟨sep,cover⟩ := OrdinaryChordCreditGuarantee.partition c
  have inhabited (U : Finset (Fin n)) (hu : U∈B) : U.Nonempty := by
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hu)
    have reported := List.mem_map_of_mem (List.map Fin.val) hr
    change r.map Fin.val∈(cyclesOf c).map (List.map Fin.val) at reported
    rw [cyclesOf_labels] at reported
    have size := (projected_cover c).2.2 _ reported
    rw [List.length_map] at size
    apply card_pos.mp
    rw [List.toFinset_card_of_nodup ((List.nodup_flatten.mp (cyclesOf_unique c)).1 r hr)]; omega
  exact (blockList_perm B sep cover inhabited).mem_iff.mpr (mem_toList.mpr hu)

/-- Different blocks at the ends of a crossing have different numeric identifiers. -/
theorem crossing_ids (B : Family n) (sep : Separate B) (listed : ∀U∈B,U∈blockList n B) (H : List Edge)
    (e : Edge) (he : e∈connecting B H) : idOf B e.1≠idOf B e.2 := by
  obtain ⟨ha,hb,ne,_⟩ := owner_cross B sep e (of_decide_eq_true (List.mem_filter.mp he).2)
  exact fun eq => ne ((List.indexOf_inj (listed _ ha) (listed _ hb)).mp eq)

/-- The order on the projected forest bounds the number of requested ports. -/
theorem palette_slots (B : Family n) (sep : Separate B) (listed : ∀U∈B,U∈blockList n B) (H : List Edge)
    (ext : Palette) (bill : ((List.finRange 5).flatMap ext).Perm (connecting B H))
    (ordered : ∀i,OrdinaryTriangleQuotient.OrderedForest ((ext i).map (project (idOf B))))
    (U : Finset (Fin n)) (hu : U∈B) (i : Fin 5) : (pins U (ext i)).length≤2 := by
  have sub (e) (he : e∈ext i) := of_decide_eq_true (List.mem_filter.mp (bill.mem_iff.mp (List.mem_flatMap.mpr ⟨i,List.mem_finRange _,he⟩))).2
  rw [pins_length B U hu _ sub,←projected_degree B sep U hu listed _ sub]
  exact (ordered i).forest.two _

/-- All four local tests can be reused with any exterior palette. -/
theorem block_canPay (nn : ∀u v,0≤w u v) (r : List (Fin n)) (hr : r∈cyclesOf c)
    (B : Family n) (hu : r.toFinset∈B) (ext : Palette)
    (bill : ((List.finRange 5).flatMap ext).Perm (connecting B (physicalBag h c m x w)))
    (distinct : ∀i,(endpoints (ext i)).Nodup) (slots : ∀i,(pins r.toFinset (ext i)).length≤2)
    (condition : BlockOK (physicalBag h c m x w) ext r w) : CanPay (cyclesOf c) (physicalBag h c m x w) w ext r.toFinset := by
  let H := physicalBag h c m x w; let cs := cyclesOf c
  rcases condition with ⟨u,v,z,rfl,tight,pairs⟩|⟨three,price⟩|⟨tight,one⟩|⟨long,b,pos,floor,lim⟩
  · rcases pairs with eight|counts
    · exact OrdinaryExteriorTriangleQuotaPrice.physical_eight h c m x w u v z hr B hu ext bill slots tight eight
    · exact OrdinaryExteriorTriangleFourCopies.five_only h c m x w u v z hr B hu ext bill tight slots counts
  · rcases price with ⟨b,hb,uniform⟩|budget
    · exact OrdinaryExteriorThroughTriangle.uniform_physical h c m x w r hr three ext slots b hb uniform
    · exact OrdinaryExteriorThroughTriangle.canPay c r hr three H w ext slots budget
  · let f := OrdinaryTightKiteSearch.row r.toFinset H ext
    obtain ⟨span,copies,ports⟩ := OrdinaryTightKiteSearch.physical h c m x w B _ hu tight.2 tight.1 ext bill one
    refine ⟨f,⟨span,(total_perm (fun e : Edge => w e.1 e.2) copies).symm.le,ports⟩,?_⟩
    intro i
    apply List.mem_cons.mpr; left
    change f i=OrdinaryChordCreditAlgorithm.row cs H w ext r.toFinset i
    rw [OrdinaryChordCreditAlgorithm.row,if_pos tight]
  · exact OrdinaryExteriorThroughGuarantee.local_prices h c m x w nn r hr long B hu ext bill distinct slots b pos floor lim

theorem succeeds (sym : ∀u v,w u v=w v u) (nn : ∀u v,0≤w u v)
    (capacity : let B := family (cyclesOf c); let es := connecting B (physicalBag h c m x w)
      ∀e∈es,load (idOf B) es e≤13)
    (cycles : let H := physicalBag h c m x w; ∀r∈cyclesOf c,BlockOK H (colors (family (cyclesOf c)) H) r w) :
    (run? h c m x w).isSome=true := by
  let cs := cyclesOf c; let B := family cs; let H := physicalBag h c m x w
  let es := connecting B H; let ext := colors B H
  have sep := (OrdinaryChordCreditGuarantee.partition c).1
  have listed := listed_blocks c
  obtain ⟨bill,ordered,distinct⟩ := OrdinaryExteriorCityPalette.correct (idOf B) es (crossing_ids B sep listed H) capacity
  change ((List.finRange 5).flatMap ext).Perm es at bill
  have rowOK : ∀U∈B,CanPay cs H w ext U := by
    intro U hu
    obtain ⟨r,hr,eq⟩ := List.mem_map.mp (List.mem_toFinset.mp hu)
    subst U
    exact block_canPay h c m x w nn r hr B hu ext bill distinct (palette_slots B sep listed H ext bill ordered _ hu) (cycles r hr)
  exact OrdinaryExteriorThroughAlgorithm.with_palette_sufficient h c m x w ext sym nn (fun _ => ⟨bill,ordered⟩) distinct rowOK

theorem correct (even : n%2=0) (sym : ∀u v,w u v=w v u)
    (co : OptimalFirst w c) (mo : OptimalFirst w m) (xo : OptimalThird (relaxed h c m) w x)
    (t : Tour (List.range n)) (hit : run? h c m x w=some t) :
    4*cycleCost w (exact w (List.range n)).val≤5*cycleCost w t.val :=
  OrdinaryExteriorThroughAlgorithm.with_palette_correct h c m x w _ even sym co mo xo t hit

/-- Even-order ordinary guarantee on the stated structural and price class. -/
theorem four_fifths (even : n%2=0) (sym : ∀u v,w u v=w v u) (nn : ∀u v,0≤w u v)
    (co : OptimalFirst w c) (mo : OptimalFirst w m) (xo : OptimalThird (relaxed h c m) w x)
    (capacity : let B := family (cyclesOf c); let es := connecting B (physicalBag h c m x w)
      ∀e∈es,load (idOf B) es e≤13)
    (cycles : let H := physicalBag h c m x w; ∀r∈cyclesOf c,BlockOK H (colors (family (cyclesOf c)) H) r w) :
    ∃t : Tour (List.range n),run? h c m x w=some t ∧
      4*cycleCost w (exact w (List.range n)).val≤5*cycleCost w t.val := by
  have yes := succeeds h c m x w sym nn capacity cycles
  obtain ⟨t,found⟩ := Option.isSome_iff_exists.mp yes
  exact ⟨t,found,correct h c m x w even sym co mo xo t found⟩

end OrdinaryExteriorCityAlgorithm
#print axioms OrdinaryExteriorCityAlgorithm.succeeds
#print axioms OrdinaryExteriorCityAlgorithm.correct
#print axioms OrdinaryExteriorCityAlgorithm.four_fifths
