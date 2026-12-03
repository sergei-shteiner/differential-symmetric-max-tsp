import OrdinaryUncoveredRimAlgorithm
import OrdinaryExteriorPaletteColors

/-! Assemble spanning paths for any verified palette of exterior occurrences. -/
namespace OrdinaryExteriorPalettePacking
open OrdinaryFactor OrdinaryInitialOptimization OrdinaryInitialPipeline OrdinaryRelaxedCover
  OrdinarySourceTightQuotient OrdinarySourceForestDensity OrdinarySourceTightSets OrdinarySourceOrientation
  OrdinarySourceTightPacking OrdinaryTightRainbowRequests OrdinaryTightKitePhysical OrdinaryTightRainbowExternal
  OrdinaryTightKiteGuarantee OrdinaryFiveSimpleSource OrdinaryColors TourAlgorithm PathSplice Finset
open OrdinaryTwoColors (endpoint)
open OrdinaryUncoveredRimSource (Row Rim innerBag)
open OrdinaryUncoveredRimAlgorithm (row orderOf tightBlock family)
open private concat_sub from OrdinaryUncoveredRimSource
variable {n : Nat}
attribute [local instance 2000] instBEqOfDecidableEq
set_option maxHeartbeats 1500000


attribute [local instance 2100] Finset.decidableDforallFinset Finset.decidableExistsAndFinset

abbrev Block (n : Nat) := Finset (Fin n)
abbrev Tags := List (Fin 5 × Edge)

def packedWith (B : Family n) (ts : Tags) (f : Block n → Fin 5 → Path Nat) : List Forest :=
  OrdinaryTightRainbowGlue.forests (blockList n B) (owner B) f (links ts)

variable (h : 5≤n) (c : First n 2) (m : First n 1) (x : Third (relaxed h c m)) (w : Weights)

theorem packed_account (B : Family n) (sep : Separate B) (cover : ∀v : Fin n,∃U∈B,v∈U)
    (ts : Tags) (outside : ts.map Prod.snd=connecting B (physicalBag h c m x w))
    (one : ∀U∈B,∀i,degree U (links ts i)≤1) (inhabited : ∀U∈B,U.Nonempty)
    (f : Block n → Fin 5 → Path Nat) (good : ∀U∈B,(∀i,(f U i).vertices.Perm (towns U)) ∧ ∀i,OrdinaryTightKiteSearch.ports U (links ts) i (f U i)) :
    let out := packedWith B ts f
    out.length=5 ∧ (∀g∈out,(cities g).Perm (List.range n)) ∧ (out.flatMap classEdges).Perm
      (connecting B (physicalBag h c m x w) ++ B.toList.flatMap (fun U => OrdinaryTightKiteSearch.fullBag (f U))) := by
  classical
  let H := physicalBag h c m x w
  let ext := links ts
  change ts.map Prod.snd=connecting B H at outside
  have bill : ((List.finRange 5).flatMap ext).Perm (connecting B H) := outside ▸ OrdinaryTightRainbowExternal.partition ts
  have order := blockList_perm B sep cover inhabited
  have shape := (source_facts h c m x w).1
  have span (i : Fin 5) : (cities ((blockList n B).map (fun U => f U i))).Perm (List.range n) := by
    exact ((order.map (fun U => f U i)).flatMap_right Path.vertices).trans
      (OrdinaryTightKitePartition.span B sep cover (fun U => f U i) (fun U hu => (good U hu).1 i))
  have ready (t : Fin 5 × Edge) (ht : t∈ts) :
      owner B t.2.1∈blockList n B ∧ owner B t.2.2∈blockList n B ∧
      endpoint t.2.1 (f (owner B t.2.1) t.1) ∧ endpoint t.2.2 (f (owner B t.2.2) t.1) ∧ t.2.1≤t.2.2 := by
    have mem : t.2∈connecting B H := outside ▸ (List.mem_map_of_mem Prod.snd ht)
    obtain ⟨he,hc⟩ := List.mem_filter.mp mem
    obtain ⟨ha,hb,_,va,vb⟩ := owner_cross B sep t.2 (of_decide_eq_true hc)
    have inColor : t.2∈ext t.1 := List.mem_map.mpr ⟨t,List.mem_filter.mpr ⟨ht,by simp⟩,rfl⟩
    exact ⟨order.mem_iff.mpr (mem_toList.mpr ha),order.mem_iff.mpr (mem_toList.mpr hb),
      (good _ ha).2 _ _ inColor _ va (Or.inl rfl),
      (good _ hb).2 _ _ inColor _ vb (Or.inr rfl),(shape _ he).1.le⟩
  have valid i := owner_nodup B sep (ext i) (fun e he =>
    of_decide_eq_true (List.mem_filter.mp (bill.mem_iff.mp (List.mem_flatMap.mpr ⟨i,List.mem_finRange _,he⟩))).2)
    (fun U hu => one U hu i)
  obtain ⟨length,spans,copies⟩ := OrdinaryTightRainbowGlue.glue_tagged_spec (blockList n B) (List.nodup_dedup _)
    (owner B) f ts Prod.fst Prod.snd (List.range n) span valid ready
  rw [outside] at copies
  have ord := order.flatMap_right (fun U => OrdinaryTightKiteSearch.fullBag (f U))
  exact ⟨length,spans,copies.trans (ord.append_left _)⟩

theorem packed_spec (B : Family n) (sep : Separate B) (cover : ∀v : Fin n,∃U∈B,v∈U)
    (ts : Tags) (outside : ts.map Prod.snd=connecting B (physicalBag h c m x w))
    (one : ∀U∈B,∀i,degree U (links ts i)≤1) (inhabited : ∀U∈B,U.Nonempty)
    (f : Block n → Fin 5 → Path Nat) (good : ∀U∈B,Row (physicalBag h c m x w) (links ts) U (f U)) :
    let out := packedWith B ts f
    out.length=5 ∧ (∀g∈out,(cities g).Perm (List.range n)) ∧ (physicalBag h c m x w).Subperm (out.flatMap classEdges) := by
  classical
  let H := physicalBag h c m x w
  have shape := (source_facts h c m x w).1
  obtain ⟨length,spans,copies⟩ := packed_account h c m x w B sep cover ts outside one inhabited f
    (fun U hu => ⟨(good U hu).1,(good U hu).2.2⟩)
  refine ⟨length,spans,?_⟩
  have ins := concat_sub B.toList (innerBag H)
    (fun U => (List.finRange 5).flatMap (fun i => pathEdges (f U i))) (fun U hu => (good U (mem_toList.mp hu)).2.1)
  have stock := merge_bags B.toList (OrdinaryTightKitePartition.disjoint_list B sep) H
  have cut := OrdinaryTightKitePartition.split B H cover (fun e he =>
    ⟨(shape e he).1.trans (shape e he).2,(shape e he).2⟩)
  apply List.subperm_ext_iff.mpr
  intro e _
  have s := stock.count_eq e; have q := cut.count_eq e; have p := copies.count_eq e
  have i := ins.count_le e
  simp only [List.count_append] at q p
  change H.count e≤List.count e ((packedWith B ts f).flatMap classEdges)
  change List.count e ((packedWith B ts f).flatMap classEdges)=_ at p
  change List.count e (B.toList.flatMap (innerBag H))=_ at s
  rw [s] at i
  rw [←q,p]
  exact Nat.add_le_add_left i _


/-- The gate can also be used with palettes computed by other algorithms. -/
def Accepts (cs : List (List (Fin n))) (H : List Edge) (ts : Tags) : Prop :=
  let B := family cs
  Separate B ∧ (∀v : Fin n,∃U∈B,v∈U) ∧ ts.map Prod.snd=connecting B H ∧
  (∀U∈B,∀i,degree U (links ts i)≤1) ∧ ∀U∈B,tightBlock H U ∨ Rim H U (orderOf cs U)

instance (cs : List (List (Fin n))) (H : List Edge) (ts : Tags) : Decidable (Accepts cs H ts) := by
  unfold Accepts
  dsimp only
  infer_instance

def forests (cs : List (List (Fin n))) (H : List Edge) (ts : Tags) :=
  packedWith (family cs) ts (row cs H (links ts))

def raw? (cs : List (List (Fin n))) (H : List Edge) (ts : Tags) (w : Weights) : Option (List Nat) :=
  if Accepts cs H ts then some (finish w (List.range n) (forests cs H ts)) else none

theorem selected (ts : Tags) (yes : Accepts (cyclesOf c) (physicalBag h c m x w) ts) :
    let out := forests (cyclesOf c) (physicalBag h c m x w) ts
    out.length=5 ∧ (∀f∈out,(cities f).Perm (List.range n)) ∧ (physicalBag h c m x w).Subperm (out.flatMap classEdges) := by
  let cs := cyclesOf c
  let B := family cs
  let H := physicalBag h c m x w
  let ext := links ts
  obtain ⟨sep,cover,outside,one,rows⟩ := yes
  change Separate B at sep
  change ∀U∈B,tightBlock H U ∨ Rim H U (orderOf cs U) at rows
  have bill : ((List.finRange 5).flatMap ext).Perm (connecting B H) := outside ▸ OrdinaryTightRainbowExternal.partition ts
  have member (U : Finset (Fin n)) (hu : U∈B) : U.Nonempty := by
    apply card_pos.mp
    rcases rows U hu with t|⟨len,pm,_⟩
    · exact lt_of_lt_of_le (by decide : 0<3) t.1
    · have sz : (orderOf cs U).length=U.card := pm.length_eq.trans (by simp [OrdinarySourceTightPacking.towns]); omega
  apply packed_spec h c m x w B sep cover ts outside one member
  change ∀U∈B,Row H ext U (row cs H ext U)
  intro U hu
  by_cases tight : tightBlock H U
  · rw [row,if_pos tight]
    obtain ⟨span,copies,ports⟩ := OrdinaryTightKiteSearch.physical h c m x w B U hu tight.2 tight.1 ext bill (one U hu)
    exact ⟨span,copies.symm.subperm,ports⟩
  · rw [row,if_neg tight]
    exact OrdinaryUncoveredRimSource.rim_spec h c m x w B U hu (orderOf cs U) ((rows U hu).resolve_left tight)
      ext bill (one U hu)


theorem correct (even : n%2=0) (sym : ∀u v,w u v=w v u) (nn : ∀u v,0≤w u v)
    (co : OptimalFirst w c) (mo : OptimalFirst w m) (xo : OptimalThird (relaxed h c m) w x)
    (ts : Tags) (t : List Nat) (found : raw? (cyclesOf c) (physicalBag h c m x w) ts w=some t) :
    t.Perm (List.range n) ∧ 4*cycleCost w (exact w (List.range n)).val ≤ 5*cycleCost w t := by
  unfold raw? at found
  split at found
  · rename_i yes
    obtain rfl := Option.some.inj found
    obtain ⟨len,span,copies⟩ := selected h c m x w ts yes
    have bill := all_charge w sym nn (List.range n) (forests (cyclesOf c) (physicalBag h c m x w) ts)
    rw [len] at bill
    exact ⟨finish_tour w _ _ span,(source_weight h c m x w even sym co mo xo).trans
      ((OrdinaryUncoveredRimSource.weight_mono w nn copies).trans bill)⟩
  · cases found

end OrdinaryExteriorPalettePacking
#print axioms OrdinaryExteriorPalettePacking.correct
