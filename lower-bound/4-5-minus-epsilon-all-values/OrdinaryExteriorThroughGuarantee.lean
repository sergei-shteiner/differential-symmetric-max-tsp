import OrdinaryExteriorThroughPorts
import OrdinaryExteriorPortBudget
import OrdinaryExteriorPortPaths

/-! A nonbipartite exterior can pass through long blocks at two specified
cities. A price bound on the actual internal edges supplies the needed
local weights, without assuming that any rows have been found. -/
namespace OrdinaryExteriorThroughGuarantee
open OrdinaryFactor OrdinaryInitialOptimization OrdinaryInitialPipeline OrdinaryRelaxedCover
  OrdinarySourceTightQuotient OrdinarySourceForestDensity OrdinarySourceTightSets OrdinarySourceOrientation
  OrdinarySourceTightPacking OrdinaryTightRainbowRequests OrdinaryTightKitePhysical OrdinaryTightRainbowExternal
  OrdinaryTightKiteGuarantee OrdinaryFiveSimpleSource OrdinaryColors TourAlgorithm PathSplice Finset
open OrdinaryUncoveredRimAlgorithm (family orderOf tightBlock)
open OrdinaryUncoveredRimSource (innerBag)
open OrdinaryExteriorThroughPorts (pins pins_length pin_mem)
open OrdinaryExteriorThroughAlgorithm (colors idOf)
open OrdinaryChordThreeCutAlgorithm (CanPay)
open OrdinaryTightKiteSearch (Table ports fullBag)
open OrdinaryTwoColors (endpoint)
open OrdinaryExteriorPortBudget (units)
variable {n : Nat}
attribute [local instance 2000] instBEqOfDecidableEq
set_option maxHeartbeats 1500000

private theorem pin_choice (r req : List Nat) (long : 2≤r.length) (nd : req.Nodup)
    (room : req.length≤2) (inside : req⊆r) (w : Weights) (b : Int) (nn : ∀u v,0≤w u v)
    (floor : ∀e∈circuit r,b≤w e.1 e.2) : ∃p∈OrdinaryExteriorPortPaths.menu r,
      p.vertices.Perm r ∧ (∀v∈req,endpoint v p) ∧ b*units r.length req.length≤edgeWeight w (pathEdges p) := by
  have one : ((r.length-1 : Nat):Int)=(r.length:Int)-1 := by omega
  have two : ((r.length-2 : Nat):Int)=(r.length:Int)-2 := by omega
  cases req with
  | nil =>
    obtain ⟨p,hp,sp,bd⟩ := OrdinaryExteriorPortPaths.zero r long w b floor
    exact ⟨p,hp,sp,by simp,by simpa [units,one] using bd⟩
  | cons a rest =>
    have ha := inside (.head _)
    cases rest with
    | nil =>
      obtain ⟨p,hp,sp,first,bd⟩ := OrdinaryExteriorPortPaths.one r long a ha w b floor
      exact ⟨p,hp,sp,by simpa only [List.mem_singleton,forall_eq] using (Or.inl first.symm : endpoint a p),
        by simpa [units,one] using bd⟩
    | cons v rest =>
      have empty : rest=[] := by
        cases rest with
        | nil => rfl
        | cons z zs => simp only [List.length_cons] at room; omega
      subst rest
      have neq : a≠v := by simpa using nd
      obtain ⟨p,hp,sp,first,last,bd⟩ := OrdinaryExteriorPortPaths.two r long a v ha (inside (.tail _ (.head _))) neq w b nn floor
      refine ⟨p,hp,sp,?_,?_⟩
      · intro z hz
        rcases (by simpa using hz : z=a ∨ z=v) with rfl|rfl
        · exact .inl first.symm
        · exact .inr last.symm
      · have val : units r.length [a,v].length=(r.length:Int)-2 := by
          change (r.length:Int)-1-1=(r.length:Int)-2
          omega
        simpa only [val,←two] using bd

variable (h : 5≤n) (c : First n 2) (m : First n 1) (x : Third (relaxed h c m)) (w : Weights)

theorem local_prices (nn : ∀u v,0≤w u v) (r : List (Fin n)) (hr : r∈cyclesOf c) (long : 5≤r.length)
    (B : Family n) (hu : r.toFinset∈B) (ext : Palette)
    (bill : ((List.finRange 5).flatMap ext).Perm (connecting B (physicalBag h c m x w)))
    (distinct : ∀i,(endpoints (ext i)).Nodup) (slots : ∀i,(pins r.toFinset (ext i)).length≤2)
    (b : Int) (pos : 0≤b) (floor : ∀e∈circuit (r.map Fin.val),b≤w e.1 e.2)
    (limit : ∀e∈innerBag (physicalBag h c m x w) r.toFinset,4*(r.length:Int)*w e.1 e.2≤(5*(r.length:Int)-5)*b) :
    CanPay (cyclesOf c) (physicalBag h c m x w) w ext r.toFinset := by
  let U := r.toFinset; let H := physicalBag h c m x w; let R := r.map Fin.val
  have current := OrdinaryChordCreditLong.order_selected c r hr (by omega)
  have simple := (List.nodup_flatten.mp (cyclesOf_unique c)).1 r hr
  have order : R.Perm (towns U) := (((U.sort_perm_toList (·≤·)).trans (List.toFinset_toList simple)).symm).map _
  have ok (i : Fin 5) : pins U (ext i)⊆R := fun v hv =>
    order.mem_iff.mpr ((towns_mem ..).mpr ((pin_mem ..).mp hv).1)
  have pick (i : Fin 5) := pin_choice R (pins U (ext i)) (by simp [R]; omega)
    ((distinct i).filter _) (slots i) (ok i) w b nn floor
  choose f mem span ends pay using pick
  have external (i : Fin 5) (e : Edge) (he : e∈ext i) :=
    of_decide_eq_true (List.mem_filter.mp (bill.mem_iff.mp (List.mem_flatMap.mpr ⟨i,List.mem_finRange _,he⟩))).2
  have priced := OrdinaryExteriorPortBudget.physical h c m x w r hr long B hu ext bill f b pos limit
    (fun i => by simpa only [R,List.length_map,pins_length B U hu (ext i) (external i)] using pay i)
  refine ⟨f,⟨fun i => (span i).trans order,priced,?_⟩,?_⟩
  · intro i e he v hv ep
    exact ends i v ((pin_mem ..).mpr ⟨hv,e,he,ep⟩)
  · intro i
    apply OrdinaryChordThreeCutAlgorithm.port_path_mem
    rw [current]; exact mem i

private theorem has_value {α : Type} (o : Option α) (h : o.isSome=true) : ∃ t,o=some t := by
  cases o with
  | none => contradiction
  | some t => exact ⟨t,rfl⟩

attribute [local irreducible] OrdinaryExteriorThroughAlgorithm.run?

/-- Combine two-port block certificates with tight one-port blocks and the
explicit price bound for long cycles in the same exterior coloring. -/
theorem with_local (even : n%2=0) (sym : ∀u v,w u v=w v u) (nn : ∀u v,0≤w u v)
    (co : OptimalFirst w c) (mo : OptimalFirst w m) (xo : OptimalThird (relaxed h c m) w x)
    (cap : let B := family (cyclesOf c); let es := connecting B (physicalBag h c m x w)
      ∀v,OrdinaryTriangleQuotient.degree v (es.map (OrdinaryTriangleQuotient.project (idOf B)))≤5)
    (distinct : let ext := colors (family (cyclesOf c)) (physicalBag h c m x w); ∀i,(endpoints (ext i)).Nodup)
    (cycles : let H := physicalBag h c m x w; let ext := colors (family (cyclesOf c)) H
      ∀r∈cyclesOf c,(0<r.length ∧ ((∀i,(pins r.toFinset (ext i)).length≤2) →
        CanPay (cyclesOf c) H w ext r.toFinset)) ∨ (tightBlock H r.toFinset ∧ ∀i,degree r.toFinset (ext i)≤1) ∨
        (5≤r.length ∧ ∃b : Int,0≤b ∧ (∀e∈circuit (r.map Fin.val),b≤w e.1 e.2) ∧
        ∀e∈innerBag H r.toFinset,4*(r.length:Int)*w e.1 e.2≤(5*(r.length:Int)-5)*b)) :
    ∃t : Tour (List.range n),OrdinaryExteriorThroughAlgorithm.run? h c m x w=some t ∧
      4*cycleCost w (exact w (List.range n)).val≤5*cycleCost w t.val := by
  let cs := cyclesOf c; let B := family cs; let H := physicalBag h c m x w; let ext := colors B H
  obtain ⟨sep,cover⟩ := OrdinaryChordCreditGuarantee.partition c
  have inhabited (U : Finset (Fin n)) (hu : U∈B) : U.Nonempty := by
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hu)
    apply card_pos.mp
    rcases cycles r hr with ⟨positive,_⟩|⟨tight,_⟩|⟨long,_⟩
    · rw [List.toFinset_card_of_nodup ((List.nodup_flatten.mp (cyclesOf_unique c)).1 r hr)]; exact positive
    · exact lt_of_lt_of_le (by decide : 0<3) tight.1
    · rw [List.toFinset_card_of_nodup ((List.nodup_flatten.mp (cyclesOf_unique c)).1 r hr)]; omega
  have ord := blockList_perm B sep cover inhabited
  obtain ⟨bill,slots⟩ := OrdinaryExteriorThroughPorts.counted B sep
    (fun U hu => ord.mem_iff.mpr (mem_toList.mpr hu)) H cap
  have rowOK : ∀U∈B,CanPay cs H w ext U := by
    intro U hu
    obtain ⟨r,hr,eq⟩ := List.mem_map.mp (List.mem_toFinset.mp hu)
    subst U
    rcases cycles r hr with ⟨_,localRow⟩|⟨tight,one⟩|⟨long,b,pos,floor,lim⟩
    · exact localRow (slots _ hu)
    · let f := OrdinaryTightKiteSearch.row r.toFinset H ext
      obtain ⟨span,copies,ports⟩ := OrdinaryTightKiteSearch.physical h c m x w B _ hu tight.2 tight.1 ext bill one
      refine ⟨f,⟨span,(total_perm (fun e : Edge => w e.1 e.2) copies).symm.le,ports⟩,?_⟩
      intro i
      apply List.mem_cons.mpr; left
      change f i=OrdinaryChordCreditAlgorithm.row cs H w ext r.toFinset i
      rw [OrdinaryChordCreditAlgorithm.row,if_pos tight]
    · exact local_prices h c m x w nn r hr long B hu ext bill distinct (slots _ hu) b pos floor lim
  have yes : (OrdinaryExteriorThroughAlgorithm.run? h c m x w).isSome=true :=
    OrdinaryExteriorThroughAlgorithm.sufficient h c m x w sym nn cap distinct rowOK
  obtain ⟨t,found⟩ := has_value _ yes
  exact ⟨t,found,OrdinaryExteriorThroughAlgorithm.correct h c m x w even sym co mo xo t found⟩

/-- Long blocks have a price condition. Tight short blocks can use the
same five colours when at most one exterior edge per colour touches them. -/
theorem four_fifths (even : n%2=0) (sym : ∀u v,w u v=w v u) (nn : ∀u v,0≤w u v)
    (co : OptimalFirst w c) (mo : OptimalFirst w m) (xo : OptimalThird (relaxed h c m) w x)
    (cap : let B := family (cyclesOf c); let es := connecting B (physicalBag h c m x w)
      ∀v,OrdinaryTriangleQuotient.degree v (es.map (OrdinaryTriangleQuotient.project (idOf B)))≤5)
    (distinct : let ext := colors (family (cyclesOf c)) (physicalBag h c m x w); ∀i,(endpoints (ext i)).Nodup)
    (cycles : let H := physicalBag h c m x w; let ext := colors (family (cyclesOf c)) H
      ∀r∈cyclesOf c,(tightBlock H r.toFinset ∧ ∀i,degree r.toFinset (ext i)≤1) ∨
        (5≤r.length ∧ ∃b : Int,0≤b ∧ (∀e∈circuit (r.map Fin.val),b≤w e.1 e.2) ∧
        ∀e∈innerBag H r.toFinset,4*(r.length:Int)*w e.1 e.2≤(5*(r.length:Int)-5)*b)) :
    ∃t : Tour (List.range n),OrdinaryExteriorThroughAlgorithm.run? h c m x w=some t ∧
      4*cycleCost w (exact w (List.range n)).val≤5*cycleCost w t.val :=
  with_local h c m x w even sym nn co mo xo cap distinct (fun r hr => Or.inr (cycles r hr))

end OrdinaryExteriorThroughGuarantee
#print axioms OrdinaryExteriorThroughGuarantee.local_prices
#print axioms OrdinaryExteriorThroughGuarantee.four_fifths
#print axioms OrdinaryExteriorThroughGuarantee.with_local
