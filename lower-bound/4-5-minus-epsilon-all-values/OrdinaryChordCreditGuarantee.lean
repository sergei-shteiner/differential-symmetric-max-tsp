import OrdinaryChordCreditLong
import OrdinaryChordCreditAlgorithm

/-! A direct ordinary 4/5 statement for the supplied optimal matchings.
The partition and the degree at cities on long cycles are consequences of
source feasibility. The remaining hypotheses concern only chord prices
and the contracted graph. -/
namespace OrdinaryChordCreditGuarantee
open OrdinaryFactor OrdinaryInitialOptimization OrdinaryInitialPipeline OrdinaryRelaxedCover
  OrdinarySourceTightQuotient OrdinarySourceForestDensity OrdinarySourceTightSets OrdinarySourceOrientation
  OrdinaryTightRainbowExternal OrdinaryTightKiteGuarantee OrdinaryFiveSimpleSource OrdinaryColors
  TourAlgorithm PathSplice Finset
open OrdinaryUncoveredRimAlgorithm (family orderOf tightBlock)
open OrdinaryUncoveredRimSource (innerBag Compatible)
open private same_row from OrdinaryUncoveredLongDegree
variable {n : Nat}
attribute [local instance 2000] instBEqOfDecidableEq

theorem partition (c : First n 2) :
    Separate (family (cyclesOf c)) ∧ ∀v : Fin n,∃U∈family (cyclesOf c),v∈U := by
  constructor
  · intro U hu V hv ne
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hu)
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
    apply Finset.disjoint_left.mpr
    intro v vr vt
    exact ne (congrArg List.toFinset (same_row _ (cyclesOf_unique c) ht hr v (List.mem_toFinset.mp vt) (List.mem_toFinset.mp vr)))
  · intro v
    obtain ⟨i,hi⟩ := OrdinarySourceSmallClosed.covers c v
    let r := (cyclesOf c).get i
    have hr : r∈cyclesOf c := List.get_mem ..
    exact ⟨r.toFinset,List.mem_toFinset.mpr (List.mem_map.mpr ⟨r,hr,rfl⟩),List.mem_toFinset.mpr hi⟩

variable (h : 5≤n) (c : First n 2) (m : First n 1) (x : Third (relaxed h c m)) (w : Weights)

theorem four_fifths (even : n%2=0) (sym : ∀u v,w u v=w v u) (nn : ∀u v,0≤w u v)
    (co : OptimalFirst w c) (mo : OptimalFirst w m) (xo : OptimalThird (relaxed h c m) w x)
    (exterior : let C := edgeList (chosen c); let M := edgeList (chosen m); let B := family (cyclesOf c)
      let R := heavyBag (relaxed h c m) (chosen x) C M w; let outside := connecting B (physicalBag h c m x w)
      Compatible B C M R ∨ (OrdinaryExteriorPaletteAlgorithm.Bipartite B outside ∧ ∀U∈B,degree U outside≤5))
    (cycles : ∀r∈cyclesOf c,tightBlock (physicalBag h c m x w) r.toFinset ∨
      (5≤r.length ∧ ∃b : Int,0≤b ∧ (∀e∈circuit (r.map Fin.val),b≤w e.1 e.2) ∧
        ∀e∈OrdinaryChordCredit.chords (r.map Fin.val) (innerBag (physicalBag h c m x w) r.toFinset),
          2*(r.length:Int)*w e.1 e.2≤(3*(r.length:Int)-5)*b)) :
    ∃t : Tour (List.range n),OrdinaryChordCreditAlgorithm.run? h c m x w=some t ∧
      4*cycleCost w (exact w (List.range n)).val≤5*cycleCost w t.val := by
  obtain ⟨sep,cover⟩ := partition c
  have blocks (U : Finset (Fin n)) (hu : U∈family (cyclesOf c)) : tightBlock (physicalBag h c m x w) U ∨
      OrdinaryChordCreditChoice.Budget (physicalBag h c m x w) U (orderOf (cyclesOf c) U) w := by
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hu)
    rcases cycles r hr with tight|⟨long,b,pos,floor,lim⟩
    · exact .inl tight
    · right
      rw [OrdinaryChordCreditLong.order_selected c r hr (by omega)]
      exact OrdinaryChordCreditLong.physical h c m x w r hr long b pos floor lim
  have yes : (OrdinaryChordCreditAlgorithm.run? h c m x w).isSome=true := by
    rcases exterior with legacy|⟨bipartite,cap⟩
    · exact OrdinaryChordCreditAlgorithm.legacy_succeeds h c m x w sym nn sep cover legacy blocks
    · exact OrdinaryChordCreditAlgorithm.bipartite_succeeds h c m x w sym nn sep cover bipartite cap blocks
  cases eq : OrdinaryChordCreditAlgorithm.run? h c m x w with
  | none => rw [eq] at yes; contradiction
  | some t => exact ⟨t,rfl,OrdinaryChordCreditAlgorithm.correct h c m x w even sym nn co mo xo t eq⟩

end OrdinaryChordCreditGuarantee
#print axioms OrdinaryChordCreditGuarantee.partition
#print axioms OrdinaryChordCreditGuarantee.four_fifths
