import OrdinaryUncoveredRimSearch
import OrdinaryTightKiteGuarantee

/-! Ordinary 4/5 for a partition mixing tight kites with closed initial
cycles whose internal copies lie on their rim. An uncovered cycle may
have physical links to other blocks. -/
namespace OrdinaryUncoveredRimSource
open OrdinaryFactor OrdinaryInitialOptimization OrdinaryInitialPipeline OrdinaryRelaxedCover
  OrdinarySourceTightQuotient OrdinarySourceForestDensity OrdinarySourceTightSets OrdinarySourceOrientation
  OrdinarySourceTightPacking OrdinaryTightRainbowRequests OrdinaryTightKitePhysical OrdinaryTightRainbowExternal
  OrdinaryTightKiteGuarantee OrdinaryFiveSimpleSource OrdinaryColors TourAlgorithm PathSplice Finset
open OrdinaryTwoColors (endpoint)
open private three_spec uniform high links_append uniform_links low_links high_links from OrdinaryTightRainbowExternal
variable {n : Nat}
attribute [local instance 2000] instBEqOfDecidableEq
set_option maxHeartbeats 1500000

abbrev innerBag (H : List Edge) (U : Finset (Fin n)) := H.filter (OrdinarySourceTightPacking.inside U)

/-- The cyclic ordering and the incidence conditions are properties of the
actual bag and can be tested independently for each uncovered block. -/
def Rim (H : List Edge) (U : Finset (Fin n)) (r : List Nat) :=
  3≤r.length ∧ r.Perm (towns U) ∧ innerBag H U ⊆ circuit r ∧
  ∀v∈r,(endpoints H).count v ≤ 8

def Compatible (B : Family n) (C M R : List Edge) :=
  connecting B C=[] ∧ ∀U∈B,degree U (connecting B M)≤1 ∧ degree U (connecting B R)≤2

private theorem color (B : Family n) (sep : Separate B) (C M R : List Edge) (ok : Compatible B C M R) :
    (paint B M R).map Prod.snd=connecting B (C++C++M++M++R) ∧
    ∀U∈B,∀i,degree U (links (paint B M R) i)≤1 := by
  obtain ⟨noC,caps⟩ := ok
  obtain ⟨repr,proper⟩ := three_spec B sep (connecting B R)
    (fun e he => of_decide_eq_true (List.mem_filter.mp he).2) (fun U hu => (caps U hu).2)
  constructor
  · have app (s t : List Edge) : connecting B (s++t)=connecting B s++connecting B t := by simp [connecting,List.filter_append]
    simp [paint,uniform,high,List.map_map,Function.comp_def,app,noC,repr]
  · intro U hU k
    simp only [paint,links_append,uniform_links]
    fin_cases k
    · simpa [low_links (three B (connecting B R)) 0 (by decide)] using (caps U hU).1
    · simpa [low_links (three B (connecting B R)) 1 (by decide)] using (caps U hU).1
    · simpa [←show shift 0=(2 : Fin 5) from rfl,high_links] using proper U hU 0
    · simpa [←show shift 1=(3 : Fin 5) from rfl,high_links] using proper U hU 1
    · simpa [←show shift 2=(4 : Fin 5) from rfl,high_links] using proper U hU 2

def Row (H : List Edge) (ext : Palette) (U : Finset (Fin n)) (f : Fin 5 → Path Nat) :=
  (∀i,(f i).vertices.Perm (towns U)) ∧
  (innerBag H U).Subperm ((List.finRange 5).flatMap (fun i => pathEdges (f i))) ∧
  ∀i,∀e∈ext i,∀v∈labels U,(v=e.1 ∨ v=e.2) → endpoint v (f i)

variable (h : 5≤n) (c : First n 2) (m : First n 1) (x : Third (relaxed h c m)) (w : Weights)

private theorem pair_capacity (e : Edge) : (physicalBag h c m x w).count e≤5 := by
  let C := edgeList (chosen c); let M := edgeList (chosen m)
  let R := heavyBag (relaxed h c m) (chosen x) C M w
  have a : C.count e≤1 := List.nodup_iff_count_le_one.mp (unique_list _) e
  have b : M.count e≤1 := List.nodup_iff_count_le_one.mp (unique_list _) e
  have d : R.count e≤1 := List.nodup_iff_count_le_one.mp (heavy_simple ..) e
  change (C++C++M++M++R).count e≤5
  simp only [List.count_append]; omega

theorem rim_spec (B : Family n) (U : Finset (Fin n)) (hu : U∈B)
    (r : List Nat) (ok : Rim (physicalBag h c m x w) U r) (ext : Palette)
    (bill : ((List.finRange 5).flatMap ext).Perm (connecting B (physicalBag h c m x w)))
    (one : ∀i,(around U (ext i)).length≤1) :
    Row (physicalBag h c m x w) ext U (OrdinaryUncoveredRimSearch.result r (innerBag (physicalBag h c m x w) U) (requests U ext) (site U ext)) := by
  let H := physicalBag h c m x w
  obtain ⟨sz,perm,support,cap⟩ := ok
  have nd := perm.nodup_iff.mpr ((U.sort_nodup (·≤·)).map Fin.val_injective)
  have size : r.length=U.card := perm.length_eq.trans (by simp [towns])
  have dense := (OrdinarySourcePhysicalDensity.physical h c m x w U (by omega)).2
  change (innerBag H U).length≤5*(U.card-1) at dense
  have localCap (e : Edge) (_ : e∈innerBag H U) : (innerBag H U).count e≤5 :=
    ((List.filter_sublist ..).subperm.count_le e).trans (pair_capacity h c m x w e)
  have atCity (i : Fin 5) (ri : i∈requests U ext) : site U ext i∈r :=
    perm.mem_iff.mpr (at_block ri)
  let f := OrdinaryUncoveredRimSearch.result r (innerBag H U) (requests U ext) (site U ext)
  obtain ⟨span,copies,ports⟩ := OrdinaryUncoveredRimSearch.correct r nd sz _ support localCap
    (by simpa only [size] using dense) (requests U ext) (site U ext) atCity
    (fun i ri => (charge U B hu (site U ext i) H ext bill).trans (cap _ (atCity i ri)))
  refine ⟨fun i => (span i).trans perm,copies,?_⟩
  intro i e he v hv endp
  have all : e∈(List.finRange 5).flatMap ext := List.mem_flatMap.mpr ⟨i,List.mem_finRange _,he⟩
  have cross := of_decide_eq_true (List.mem_filter.mp (bill.mem_iff.mp all)).2
  have no : ¬(e.1∈labels U ∧ e.2∈labels U) := fun both => cross.2 ⟨U,hu,both⟩
  obtain ⟨req,eq⟩ := read_port (one i) he hv endp no
  exact eq ▸ ports i req

private theorem concat_sub {A : Type} (ls : List A) (f g : A→List Edge)
    (cap : ∀a∈ls,(f a).Subperm (g a)) : (ls.flatMap f).Subperm (ls.flatMap g) := by
  induction ls with
  | nil => exact List.Subperm.refl _
  | cons a ls ih =>
    have first := cap a (.head _)
    have rest := ih (fun i hi => cap i (.tail _ hi))
    apply List.subperm_ext_iff.mpr
    intro e _
    have x := first.count_le e; have y := rest.count_le e
    simpa only [List.flatMap_cons,List.count_append] using Nat.add_le_add x y

/-- Glue any compatible set of five local spanning paths that covers the
internal occurrences with multiplicity. -/
theorem packed_spec (B : Family n) (sep : Separate B) (cover : ∀v : Fin n,∃U∈B,v∈U)
    (caps : let C := edgeList (chosen c); let M := edgeList (chosen m)
      Compatible B C M (heavyBag (relaxed h c m) (chosen x) C M w))
    (inhabited : ∀U∈B,U.Nonempty) (f : Finset (Fin n) → Fin 5 → Path Nat)
    (good : let C := edgeList (chosen c); let M := edgeList (chosen m)
      let R := heavyBag (relaxed h c m) (chosen x) C M w
      ∀U∈B,Row (physicalBag h c m x w) (links (paint B M R)) U (f U)) :
    let C := edgeList (chosen c); let M := edgeList (chosen m)
    let R := heavyBag (relaxed h c m) (chosen x) C M w; let out := packed n B M R f
    out.length=5 ∧ (∀g∈out,(cities g).Perm (List.range n)) ∧ (physicalBag h c m x w).Subperm (out.flatMap classEdges) := by
  classical
  let C := edgeList (chosen c); let M := edgeList (chosen m)
  let R := heavyBag (relaxed h c m) (chosen x) C M w; let H := physicalBag h c m x w
  let ts := paint B M R; let ext := links ts
  obtain ⟨outside,one⟩ := color B sep C M R caps
  have bagEq : H=C++C++M++M++R := rfl
  change ts.map Prod.snd=connecting B (C++C++M++M++R) at outside
  rw [←bagEq] at outside
  have bill : ((List.finRange 5).flatMap ext).Perm (connecting B H) := outside ▸ OrdinaryTightRainbowExternal.partition ts
  change ∀U∈B,Row H ext U (f U) at good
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
      (good _ ha).2.2 _ _ inColor _ va (Or.inl rfl),
      (good _ hb).2.2 _ _ inColor _ vb (Or.inr rfl),(shape _ he).1.le⟩
  have valid i := owner_nodup B sep (ext i) (fun e he =>
    of_decide_eq_true (List.mem_filter.mp (bill.mem_iff.mp (List.mem_flatMap.mpr ⟨i,List.mem_finRange _,he⟩))).2)
    (fun U hu => one U hu i)
  obtain ⟨length,spans,copies⟩ := OrdinaryTightRainbowGlue.glue_tagged_spec (blockList n B) (List.nodup_dedup _)
    (owner B) f ts Prod.fst Prod.snd (List.range n) span valid ready
  refine ⟨length,spans,?_⟩
  rw [outside] at copies
  have ins := concat_sub B.toList (innerBag H)
    (fun U => (List.finRange 5).flatMap (fun i => pathEdges (f U i))) (fun U hu => (good U (mem_toList.mp hu)).2.1)
  have stock := merge_bags B.toList (OrdinaryTightKitePartition.disjoint_list B sep) H
  have cut := OrdinaryTightKitePartition.split B H cover (fun e he =>
    ⟨(shape e he).1.trans (shape e he).2,(shape e he).2⟩)
  have ord := order.flatMap_right (fun U => (List.finRange 5).flatMap (fun i => pathEdges (f U i)))
  apply List.subperm_ext_iff.mpr
  intro e _
  have s := stock.count_eq e; have q := cut.count_eq e; have p := copies.count_eq e
  have o := ord.count_eq e; have i := ins.count_le e
  simp only [List.count_append] at q p
  change H.count e≤List.count e ((packed n B M R f).flatMap classEdges)
  change List.count e ((packed n B M R f).flatMap classEdges)=_ at p
  change List.count e (B.toList.flatMap (innerBag H))=_ at s
  clear * - s q p o i
  omega

/-- Sufficient local conditions on an entire physical input. The palette
on the edges between blocks is computed from M and R. Each rim is opened
five times, so repeated internal copies may be overpaid. -/
theorem forests (B : Family n) (sep : Separate B) (cover : ∀v : Fin n,∃U∈B,v∈U)
    (caps : let C := edgeList (chosen c); let M := edgeList (chosen m)
      Compatible B C M (heavyBag (relaxed h c m) (chosen x) C M w))
    (rows : ∀U∈B,(3≤U.card ∧ Tight (physicalBag h c m x w) U) ∨ ∃r,Rim (physicalBag h c m x w) U r) :
    ∃ out : List Forest,out.length=5 ∧ (∀f∈out,(cities f).Perm (List.range n)) ∧
      (physicalBag h c m x w).Subperm (out.flatMap classEdges) := by
  classical
  let C := edgeList (chosen c); let M := edgeList (chosen m)
  let R := heavyBag (relaxed h c m) (chosen x) C M w; let H := physicalBag h c m x w
  let ts := paint B M R; let ext := links ts
  obtain ⟨outside,one⟩ := color B sep C M R caps
  have bagEq : H=C++C++M++M++R := rfl
  change ts.map Prod.snd=connecting B (C++C++M++M++R) at outside
  rw [←bagEq] at outside
  have bill : ((List.finRange 5).flatMap ext).Perm (connecting B H) := outside ▸ OrdinaryTightRainbowExternal.partition ts
  have rows' (U : Finset (Fin n)) (hu : U∈B) : ∃ f,Row H ext U f := by
    rcases rows U hu with ⟨sz,tight⟩|⟨r,rim⟩
    · obtain ⟨f,a,b,d⟩ := OrdinaryTightKiteRows.physical h c m x w B U hu tight sz ext bill (one U hu)
      exact ⟨f,a,b.symm.subperm,d⟩
    · exact ⟨_,rim_spec h c m x w B U hu r rim ext bill (one U hu)⟩
  let f (U : Finset (Fin n)) : Fin 5 → Path Nat := if hu : U∈B then (rows' U hu).choose else fun _ => .single 0
  have good (U : Finset (Fin n)) (hu : U∈B) : Row H ext U (f U) := by
    simpa only [f,dif_pos hu] using (rows' U hu).choose_spec
  have inhabited (U : Finset (Fin n)) (hu : U∈B) : U.Nonempty := by
    apply card_pos.mp
    rcases rows U hu with t|⟨r,l,p,_⟩
    · exact lt_of_lt_of_le (by decide : 0<3) t.1
    · have eq : r.length=U.card := p.length_eq.trans (by simp [towns]); omega
  exact ⟨_,packed_spec h c m x w B sep cover caps inhabited f good⟩

theorem weight_mono (nn : ∀u v,0≤w u v) {a b : List Edge} (sub : a.Subperm b) :
    edgeWeight w a≤edgeWeight w b := by
  obtain ⟨t,p,s⟩ := sub
  obtain ⟨extra,full⟩ := s.exists_perm_append
  have e := total_perm (fun x : Edge => w x.1 x.2) (full.trans (p.append_right _))
  have nonneg (ls : List Edge) : 0≤edgeWeight w ls := by
    induction ls with | nil => exact le_refl _ | cons x xs ih => exact add_nonneg (nn ..) ih
  have pos := nonneg extra
  change edgeWeight w b=edgeWeight w (a++extra) at e
  rw [e,show edgeWeight w (a++extra)=edgeWeight w a+edgeWeight w extra from total_append ..]; omega

/-- The selected source optima pay for a returned Hamiltonian tour of
at least four fifths of the optimum on every mixed partition above. -/
theorem four_fifths (B : Family n) (sep : Separate B) (cover : ∀v : Fin n,∃U∈B,v∈U)
    (caps : let C := edgeList (chosen c); let M := edgeList (chosen m)
      Compatible B C M (heavyBag (relaxed h c m) (chosen x) C M w))
    (rows : ∀U∈B,(3≤U.card ∧ Tight (physicalBag h c m x w) U) ∨ ∃r,Rim (physicalBag h c m x w) U r)
    (even : n%2=0) (sym : ∀u v,w u v=w v u) (nn : ∀u v,0≤w u v)
    (co : OptimalFirst w c) (mo : OptimalFirst w m) (xo : OptimalThird (relaxed h c m) w x) :
    ∃ out : List Forest,out.length=5 ∧ (∀f∈out,(cities f).Perm (List.range n)) ∧
      (physicalBag h c m x w).Subperm (out.flatMap classEdges) ∧
      (finish w (List.range n) out).Perm (List.range n) ∧
      4*cycleCost w (exact w (List.range n)).val ≤ 5*cycleCost w (finish w (List.range n) out) := by
  obtain ⟨out,length,span,copies⟩ := forests h c m x w B sep cover caps rows
  have bound := all_charge w sym nn (List.range n) out
  rw [length] at bound
  exact ⟨out,length,span,copies,finish_tour w _ _ span,
    (source_weight h c m x w even sym co mo xo).trans ((weight_mono w nn copies).trans bound)⟩

end OrdinaryUncoveredRimSource
#print axioms OrdinaryUncoveredRimSource.rim_spec
#print axioms OrdinaryUncoveredRimSource.packed_spec
#print axioms OrdinaryUncoveredRimSource.forests
#print axioms OrdinaryUncoveredRimSource.four_fifths
