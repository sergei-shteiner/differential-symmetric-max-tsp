import OrdinaryTightKitePhysical
import OrdinarySourceTightCandidates

/-! Recognition and ordinary approximation for physical sources whose cities
all lie in a tight triangle or square. The test scans the candidate blocks;
the optimum tour is used only as a benchmark in the conclusion. -/
namespace OrdinaryTightKiteGuarantee
open OrdinaryFactor OrdinaryInitialOptimization OrdinaryInitialPipeline OrdinaryRelaxedCover
  OrdinarySourceTightSets OrdinarySourceOrientation OrdinarySourceTightPacking
  OrdinarySourceTightQuotient OrdinarySourceTightCandidates OrdinaryColors
  TourAlgorithm PathSplice Finset
variable {n : Nat}
set_option maxHeartbeats 1500000

/-- Every city belongs to some tight set with at least three cities. The
shape theorem bounds every such set by four cities. -/
def Covered (n : Nat) (H : List Edge) :=
  ∀v : Fin n, ∃ U : Finset (Fin n), v∈U ∧ Tight H U ∧ 3≤U.card

/-- Only atoms of size at least three can cover cities in this branch. -/
def blocks (H : List Edge) (d : Data n) (M : List Edge) : Family n :=
  (atoms H d M).filter (fun U => 3≤U.card)

def recognizes (H : List Edge) (d : Data n) (M : List Edge) : Bool :=
  decide (joined (blocks H d M) = univ)

abbrev Third (d : Data n) := Perfect (network d) (required d)
abbrev OptimalThird (d : Data n) (w : Weights) (x : Third d) :=
  ∀z : Third d, matchingWeight (fun e => OrdinaryRelaxedCover.price d w e.1 e.2) z ≤
    matchingWeight (fun e => OrdinaryRelaxedCover.price d w e.1 e.2) x

variable (h : 5≤n) (c : First n 2) (m : First n 1) (x : Third (relaxed h c m)) (w : Weights)

theorem mem_blocks (U : Finset (Fin n)) :
    U∈blocks (physicalBag h c m x w) (relaxed h c m) (edgeList (chosen m)) ↔
      U∈maximalBlocks n (physicalBag h c m x w) ∧ 3≤U.card := by
  have computed := computes_maxima h c m x w
  dsimp only at computed
  rw [←computed]
  simp only [blocks,mem_filter]
  constructor
  · rintro ⟨hu,big⟩; exact ⟨⟨hu,by omega⟩,big⟩
  · rintro ⟨⟨hu,_⟩,big⟩; exact ⟨hu,big⟩

/-- The computed, disjoint maximal blocks meet the forest theorem's complete
input specification whenever each city has a tight triangle/square witness. -/
theorem partition (all : Covered n (physicalBag h c m x w)) :
    let H := physicalBag h c m x w
    let B := blocks H (relaxed h c m) (edgeList (chosen m))
    Separate B ∧ (∀v : Fin n,∃U∈B,v∈U) ∧ (∀U∈B,Tight H U) ∧ (∀U∈B,3≤U.card) := by
  let H := physicalBag h c m x w
  let B := blocks H (relaxed h c m) (edgeList (chosen m))
  have mem (U) : U∈B ↔ U∈maximalBlocks n H ∧ 3≤U.card := mem_blocks h c m x w U
  have properties (U) (hu : U∈B) := (mem_maximal H U).mp ((mem U).mp hu).1
  refine ⟨?_,?_,fun U hu => (properties U hu).1,fun U hu => ((mem U).mp hu).2⟩
  · intro U hu V hv ne
    obtain ⟨tu,mu⟩ := properties U hu
    obtain ⟨tv,mv⟩ := properties V hv
    rcases OrdinarySourceTightSets.laminar h c m x w U V tu tv with uv|vu|apart
    · exact (ne (mu V tv uv)).elim
    · exact (ne (mv U tu vu).symm).elim
    · exact apart
  · intro v
    obtain ⟨U,hu,tu,big⟩ := all v
    obtain ⟨V,hV,sub⟩ := contained H U tu
    exact ⟨V,(mem V).mpr ⟨hV,big.trans (card_le_card sub)⟩,sub hu⟩

private theorem joined_all (B : Family n) :
    joined B=univ ↔ ∀v : Fin n,∃ U∈B,v∈U := by
  constructor
  · intro full v
    have present : v∈joined B := by rw [full]; exact mem_univ v
    exact mem_biUnion.mp present
  · intro cover; exact eq_univ_of_forall (fun v => mem_biUnion.mpr (cover v))

/-- A Boolean test on the computed candidate atoms decides exactly the
structural hypothesis. No partition or kite labels are supplied. -/
theorem recognizes_iff :
    recognizes (physicalBag h c m x w) (relaxed h c m) (edgeList (chosen m)) = true ↔
      Covered n (physicalBag h c m x w) := by
  let H := physicalBag h c m x w
  let B := blocks H (relaxed h c m) (edgeList (chosen m))
  change decide (joined B=univ) = true ↔ _
  rw [decide_eq_true_eq,joined_all]
  constructor
  · intro full v
    obtain ⟨U,hu,hv⟩ := full v
    obtain ⟨maxi,big⟩ := (mem_blocks h c m x w U).mp hu
    exact ⟨U,hv,((mem_maximal H U).mp maxi).1,big⟩
  · intro all; exact (partition h c m x w all).2.1

/-- The chosen optimal source matchings pay four copies of the optimum tour. -/
theorem source_weight (even : n%2=0) (sym : ∀u v,w u v=w v u)
    (co : OptimalFirst w c) (mo : OptimalFirst w m) (xo : OptimalThird (relaxed h c m) w x) :
    4*cycleCost w (exact w (List.range n)).val ≤ edgeWeight w (physicalBag h c m x w) := by
  obtain ⟨_,bag,_,_,paid⟩ := OrdinaryFiveSimpleSource.source h even w sym c m x co mo xo
  have val := total_perm (fun e : Edge => w e.1 e.2) bag
  exact paid.trans val.le

/-- Forests of the actual physical source, together with the tour obtained
by closing the heaviest completed class. -/
def Certificate (n : Nat) (H : List Edge) (w : Weights) (out : List Forest) :=
  out.length=5 ∧ (∀ f∈out,(cities f).Perm (List.range n)) ∧ (out.flatMap classEdges).Perm H ∧
  (finish w (List.range n) out).Perm (List.range n) ∧
  4*cycleCost w (exact w (List.range n)).val ≤ 5*cycleCost w (finish w (List.range n) out)

/-- The ratio on a supplied physical partition, without a numerical
hypothesis about the output tour. -/
theorem four_fifths (even : n%2=0) (sym : ∀u v,w u v=w v u) (nn : ∀u v,0≤w u v)
    (co : OptimalFirst w c) (mo : OptimalFirst w m) (xo : OptimalThird (relaxed h c m) w x)
    (B : Family n) (sep : Separate B) (cover : ∀v : Fin n,∃U∈B,v∈U)
    (tight : ∀U∈B,Tight (physicalBag h c m x w) U) (sizes : ∀U∈B,3≤U.card) :
    ∃ out : List Forest, Certificate n (physicalBag h c m x w) w out := by
  obtain ⟨out,len,span,bag⟩ := OrdinaryTightKitePhysical.five h c m x w B sep cover tight sizes
  have all := all_charge w sym nn (List.range n) out
  rw [len] at all
  have eq := total_perm (fun e : Edge => w e.1 e.2) bag
  have paid := source_weight h c m x w even sym co mo xo
  exact ⟨out,len,span,bag,finish_tour w _ _ span,paid.trans (eq.symm.le.trans all)⟩

/-- On every source in which each city belongs to a tight set of size at
least three, ordinary four-fifths follows for the actual forest completion.
There is no externally supplied block family or path-coloring certificate. -/
theorem recognized (even : n%2=0) (sym : ∀u v,w u v=w v u) (nn : ∀u v,0≤w u v)
    (co : OptimalFirst w c) (mo : OptimalFirst w m) (xo : OptimalThird (relaxed h c m) w x)
    (all : Covered n (physicalBag h c m x w)) :
    ∃ out : List Forest, Certificate n (physicalBag h c m x w) w out := by
  obtain ⟨sep,cover,tight,sizes⟩ := partition h c m x w all
  exact four_fifths h c m x w even sym nn co mo xo _ sep cover tight sizes

/-- Entry point for the finite recognition test on the three selected
weighted matchings. -/
theorem from_scan (even : n%2=0) (sym : ∀u v,w u v=w v u) (nn : ∀u v,0≤w u v)
    (co : OptimalFirst w c) (mo : OptimalFirst w m) (xo : OptimalThird (relaxed h c m) w x)
    (accept : recognizes (physicalBag h c m x w) (relaxed h c m) (edgeList (chosen m))=true) :
    ∃ out : List Forest, Certificate n (physicalBag h c m x w) w out :=
  recognized h c m x w even sym nn co mo xo ((recognizes_iff h c m x w).mp accept)

end OrdinaryTightKiteGuarantee
#print axioms OrdinaryTightKiteGuarantee.recognizes_iff
#print axioms OrdinaryTightKiteGuarantee.recognized
#print axioms OrdinaryTightKiteGuarantee.from_scan
