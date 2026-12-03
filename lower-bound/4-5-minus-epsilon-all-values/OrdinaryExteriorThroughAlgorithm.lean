import OrdinaryChordThreeCutAlgorithm
import OrdinaryExteriorLinearPalette

/-! Colour the quotient of the selected cycles into five linear forests.
A colour may cross a block twice through different cities. The local
search checks the endpoints requested by that same computed colouring. -/
namespace OrdinaryExteriorThroughAlgorithm
open OrdinaryFactor OrdinaryInitialOptimization OrdinaryInitialPipeline OrdinaryRelaxedCover
  OrdinarySourceTightQuotient OrdinarySourceForestDensity OrdinarySourceTightSets OrdinarySourceOrientation
  OrdinarySourceTightPacking OrdinaryTightRainbowRequests OrdinaryTightKitePhysical OrdinaryTightRainbowExternal
  OrdinaryTightKiteGuarantee OrdinaryFiveSimpleSource OrdinaryColors TourAlgorithm PathSplice Finset
open OrdinaryUncoveredRimAlgorithm (family)
open OrdinaryUncoveredRimSource (innerBag)
open OrdinaryChordCreditChoice (Row)
open OrdinaryTriangleQuotient (liftForest project)
open OrdinaryTwoColors (available)
open private transpose from OrdinaryTightRainbowGlue
open private close_path from OrdinaryDegreeTwoDecode
variable {n : Nat}
attribute [local instance 2000] instBEqOfDecidableEq
set_option maxHeartbeats 1500000

def idOf (B : Family n) (v : Nat) := (blockList n B).indexOf (owner B v)

def colors (B : Family n) (H : List Edge) : Palette :=
  OrdinaryExteriorLinearPalette.color (project (idOf B)) (connecting B H)

def initial (cs : List (List (Fin n))) (H : List Edge) (w : Weights) (ext : Palette) (i : Fin 5) : Forest :=
  (blockList n (family cs)).map (fun U => OrdinaryChordThreeCutAlgorithm.row cs H w ext U i)

private def forestsWith (cs : List (List (Fin n))) (H : List Edge) (w : Weights) (ext : Palette) : List Forest :=
  List.ofFn (fun i => liftForest (initial cs H w ext i) (ext i))

def forests (cs : List (List (Fin n))) (H : List Edge) (w : Weights) : List Forest :=
  forestsWith cs H w (colors (family cs) H)

/-- The compiler materializes the colouring once, before the menus inspect
the ports of their individual path candidates. -/
@[noinline] private def withTags (cs : List (List (Fin n))) (H : List Edge) (w : Weights)
    (ts : List (Fin 5 × Edge)) : List Forest :=
  let ext := links ts
  List.ofFn (fun i => liftForest (initial cs H w ext i) (ext i))

private def cachedForests (cs : List (List (Fin n))) (H : List Edge) (w : Weights) : List Forest :=
  let B := family cs
  withTags cs H w (OrdinaryExteriorLinearPalette.paint (project (idOf B)) (connecting B H)).1

@[csimp] private theorem forests_eq_cached : @forests = @cachedForests := rfl

private def priceCheck {n : Nat} (H : List Edge) (w : Weights) (out : List Forest) : Option (Tour (List.range n)) :=
  let t := finish w (List.range n) out
  if ok : t.Perm (List.range n) then
    if edgeWeight w H≤5*cycleCost w t then some ⟨t,ok⟩ else none
  else none

/-- Use the city endpoints of the supplied exterior palette when choosing and joining paths. -/
def tryPalette? (cs : List (List (Fin n))) (H : List Edge) (w : Weights) (ext : Palette) : Option (Tour (List.range n)) :=
  priceCheck H w (forestsWith cs H w ext)

def raw? (cs : List (List (Fin n))) (H : List Edge) (w : Weights) : Option (Tour (List.range n)) :=
  priceCheck H w (forests cs H w)

variable (h : 5≤n) (c : First n 2) (m : First n 1) (x : Third (relaxed h c m)) (w : Weights)

def run? := raw? (cyclesOf c) (physicalBag h c m x w) w

/-- The palette must account for the original crossing occurrences and
admit a leaf-removal order for each color on the quotient blocks. -/
theorem with_palette_sufficient (ext : Palette) (sym : ∀u v,w u v=w v u) (nn : ∀u v,0≤w u v)
    (geometry : let B := family (cyclesOf c); let es := connecting B (physicalBag h c m x w)
      (∀e∈es,idOf B e.1≠idOf B e.2) → ((List.finRange 5).flatMap ext).Perm es ∧
        ∀i, OrdinaryTriangleQuotient.OrderedForest ((ext i).map (project (idOf B))))
    (ports : ∀i,(endpoints (ext i)).Nodup)
    (rows : let cs := cyclesOf c; let B := family cs; let H := physicalBag h c m x w
      ∀U∈B,OrdinaryChordThreeCutAlgorithm.CanPay cs H w ext U) :
    (tryPalette? (cyclesOf c) (physicalBag h c m x w) w ext).isSome=true := by
  let cs := cyclesOf c; let B := family cs; let H := physicalBag h c m x w
  let blocks := blockList n B; let es := connecting B H
  let f := OrdinaryChordThreeCutAlgorithm.row cs H w ext
  let base := initial cs H w ext; let out := forestsWith cs H w ext
  obtain ⟨sep,cover⟩ := OrdinaryChordCreditGuarantee.partition c
  have good (U) (hu : U∈B) : Row H ext U w (f U) := OrdinaryChordThreeCutAlgorithm.choose_row cs H w ext U (rows U hu)
  have inhabited (U) (hu : U∈B) : U.Nonempty := by
    have sz := ((good U hu).1 0).length_eq
    rw [show (towns U).length=U.card by simp [towns]] at sz
    apply card_pos.mp; rw [←sz]; cases f U 0 <;> simp [Path.vertices]
  have ord := blockList_perm B sep cover inhabited
  have listed (U) (hu : U∈B) : U∈blocks := ord.mem_iff.mpr (mem_toList.mpr hu)
  have shape := (source_facts h c m x w).1
  have cross (e : Edge) (he : e∈es) := owner_cross B sep e (of_decide_eq_true (List.mem_filter.mp he).2)
  have apart (e : Edge) (he : e∈es) : idOf B e.1≠idOf B e.2 :=
    fun eq => (cross e he).2.2.1 ((List.indexOf_inj (listed _ (cross e he).1) (listed _ (cross e he).2.1)).mp eq)
  obtain ⟨account,ordered⟩ := geometry apart
  change ((List.finRange 5).flatMap ext).Perm es at account
  have orig (i : Fin 5) (e : Edge) (he : e∈ext i) := account.mem_iff.mp
    (List.mem_flatMap.mpr ⟨i,List.mem_finRange _,he⟩)
  have internal (i : Fin 5) (d : Edge) (hd : d∈classEdges (base i)) : idOf B d.1=idOf B d.2 := by
    obtain ⟨p,hp,he⟩ := List.mem_flatMap.mp hd
    obtain ⟨U,hu,rfl⟩ := List.mem_map.mp hp
    have inB := mem_toList.mp (ord.mem_iff.mp hu)
    have onCycle : d∈circuit (f U i).vertices := by rw [close_path]; exact List.mem_append_left _ he
    have ends := OrdinaryRoundingImproved.city_support _ _ (fun _ z => ((good U inB).1 i).mem_iff.mp z) d onCycle
    exact congrArg (fun A => blocks.indexOf A) ((owner_of B sep U inB ((towns_mem ..).mp ends.1)).trans
      (owner_of B sep U inB ((towns_mem ..).mp ends.2)).symm)
  have free (i : Fin 5) (v : Nat) (hv : v∈endpoints (ext i)) : available (base i) v := by
    obtain ⟨e,he,atCity⟩ := List.mem_flatMap.mp hv
    have both := cross e (orig i e he)
    have ends : v=e.1 ∨ v=e.2 := by simpa using atCity
    rcases ends with rfl|rfl
    · exact ⟨_,List.mem_map_of_mem _ (listed _ both.1),(good _ both.1).2.2 i e he _ both.2.2.2.1 (.inl rfl)⟩
    · exact ⟨_,List.mem_map_of_mem _ (listed _ both.2.1),(good _ both.2.1).2.2 i e he _ both.2.2.2.2 (.inr rfl)⟩
  let lifted (i : Fin 5) := liftForest (base i) (ext i)
  have each (i : Fin 5) : (cities (lifted i)).Perm (List.range n) ∧
      (classEdges (lifted i)).Perm (ext i++classEdges (base i)) := by
    have lift := OrdinaryTriangleQuotient.lift_forest (idOf B) (base i) (ext i) (internal i)
      (fun e he => apart e (orig i e he)) (ports i) (free i) (ordered i).peel
    have span : (cities (base i)).Perm (List.range n) := ((ord.map (fun U => f U i)).flatMap_right Path.vertices).trans
      (OrdinaryTightKitePartition.span B sep cover (fun U => f U i) (fun U hu => (good U hu).1 i))
    have canonical : (ext i).map OrdinaryExchangeRuns.canonical=ext i := by
      conv_rhs => rw [←List.map_id (ext i)]
      apply List.map_congr_left
      intro e he
      have strict := (shape e (List.mem_filter.mp (orig i e he)).1).1
      exact Prod.ext (Nat.min_eq_left strict.le) (Nat.max_eq_right strict.le)
    exact ⟨lift.1.trans span,canonical ▸ lift.2.1⟩
  let ids := List.finRange 5
  let atBlock (U : Finset (Fin n)) := OrdinaryTightKiteSearch.fullBag (f U)
  have flat := List.Perm.flatMap_left ids (fun i _ => (each i).2)
  have grouped := (List.flatMap_append_perm ids ext (fun i => classEdges (base i))).symm
  have swap := transpose blocks ids (fun U i => pathEdges (f U i))
  have ins : (ids.flatMap (fun i => classEdges (base i))).Perm (B.toList.flatMap atBlock) := by
    apply List.Perm.trans _ (ord.flatMap_right atBlock)
    simpa only [base,initial,f,classEdges,List.flatMap_map,Function.comp_def,blocks,ids,atBlock] using swap
  have exactBag : (out.flatMap classEdges).Perm (es++B.toList.flatMap atBlock) := by
    change ((List.ofFn lifted).flatMap classEdges).Perm _
    rw [List.ofFn_eq_map,List.flatMap_map]
    exact ((flat.trans grouped).trans (account.append ins))
  have source := ((merge_bags B.toList (OrdinaryTightKitePartition.disjoint_list B sep) H).append_left es).trans
    (OrdinaryTightKitePartition.split B H cover (fun e he => ⟨(shape e he).1.trans (shape e he).2,(shape e he).2⟩))
  let price (e : Edge) := w e.1 e.2
  have cost : edgeWeight w H≤edgeWeight w (out.flatMap classEdges) := by
    change total price H≤total price (out.flatMap classEdges)
    rw [←total_perm price source,total_perm price exactBag,total_append,total_append]
    exact add_le_add_left (OrdinaryChordCreditChoice.weight_flat B.toList _ _ w (fun U hu => (good U (mem_toList.mp hu)).2.1)) _
  have final := all_charge w sym nn (List.range n) out
  have len : out.length=5 := List.length_ofFn _
  rw [len] at final
  have all : ∀g∈out,(cities g).Perm (List.range n) := List.forall_mem_ofFn_iff.mpr (fun i => (each i).1)
  have tour := finish_tour w _ _ all
  have enough : edgeWeight w H≤5*cycleCost w (finish w (List.range n) out) := cost.trans final
  unfold tryPalette? priceCheck; dsimp only
  rw [dif_pos tour,if_pos enough]; rfl

/-- Only the degree of the contracted crossing multigraph, distinct city ports
within each colour, and the local weighted path conditions are needed. -/
theorem sufficient (sym : ∀u v,w u v=w v u) (nn : ∀u v,0≤w u v)
    (degree : let B := family (cyclesOf c); let es := connecting B (physicalBag h c m x w)
      ∀v,OrdinaryTriangleQuotient.degree v (es.map (project (idOf B)))≤5)
    (ports : let H := physicalBag h c m x w; let ext := colors (family (cyclesOf c)) H
      ∀i,(endpoints (ext i)).Nodup)
    (rows : let cs := cyclesOf c; let B := family cs; let H := physicalBag h c m x w
      ∀U∈B,OrdinaryChordThreeCutAlgorithm.CanPay cs H w (colors B H) U) : (run? h c m x w).isSome=true := by
  apply with_palette_sufficient h c m x w (colors (family (cyclesOf c)) (physicalBag h c m x w)) sym nn _ ports rows
  exact fun apart => OrdinaryExteriorLinearPalette.correct _ _ apart degree

theorem with_palette_correct (ext : Palette) (even : n%2=0) (sym : ∀u v,w u v=w v u)
    (co : OptimalFirst w c) (mo : OptimalFirst w m) (xo : OptimalThird (relaxed h c m) w x)
    (t : Tour (List.range n)) (hit : tryPalette? (cyclesOf c) (physicalBag h c m x w) w ext=some t) :
    4*cycleCost w (exact w (List.range n)).val ≤ 5*cycleCost w t.val := by
  apply (source_weight h c m x w even sym co mo xo).trans
  unfold tryPalette? priceCheck at hit; dsimp only at hit
  split at hit
  · split at hit
    · rename_i pay; cases hit; exact pay
    · cases hit
  · cases hit

theorem correct (even : n%2=0) (sym : ∀u v,w u v=w v u)
    (co : OptimalFirst w c) (mo : OptimalFirst w m) (xo : OptimalThird (relaxed h c m) w x)
    (t : Tour (List.range n)) (hit : run? h c m x w=some t) :
    4*cycleCost w (exact w (List.range n)).val ≤ 5*cycleCost w t.val :=
  with_palette_correct h c m x w (colors (family (cyclesOf c)) (physicalBag h c m x w)) even sym co mo xo t hit

end OrdinaryExteriorThroughAlgorithm
#print axioms OrdinaryExteriorThroughAlgorithm.sufficient
#print axioms OrdinaryExteriorThroughAlgorithm.correct

#print axioms OrdinaryExteriorThroughAlgorithm.with_palette_sufficient
#print axioms OrdinaryExteriorThroughAlgorithm.with_palette_correct
