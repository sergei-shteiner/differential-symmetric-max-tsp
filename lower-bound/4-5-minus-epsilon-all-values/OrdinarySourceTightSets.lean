import OrdinarySourceTightFamily
import OrdinarySourceFourSplit
import OrdinarySourceSparseBalance
import OrdinarySourceOrientation

/-! Classify the saturated non-singleton sets of the five-forest inequality
on the actual weighted choice of rounded source edges. -/
namespace OrdinarySourceTightSets
open OrdinaryFactor OrdinaryInitialOptimization OrdinaryInitialPipeline OrdinaryRelaxedCover
  OrdinarySourceForestDensity OrdinarySourceTightFamily OrdinarySourceOrientation
  OrdinaryColors OrdinaryCutDensity OrdinaryFiveSimpleSource TourAlgorithm Finset
variable {n : Nat}

def Tight (H : List Edge) (U : Finset (Fin n)) :=
  2≤U.card ∧ inner (labels U) H=5*(U.card-1)

private theorem square_bound (h : 5≤n) (c : First n 2) (m : First n 1)
    (x : Perfect (network (relaxed h c m)) (required (relaxed h c m))) (w : Weights)
    (U : Finset (Fin n)) (four : U.card=4) (cross : boundary (labels U) (edgeList (chosen c))=2) :
    inner (labels U) (heavyBag (relaxed h c m) (chosen x) (edgeList (chosen c)) (edgeList (chosen m)) w) ≤ 4 := by
  let d := relaxed h c m
  let R := heavyBag d (chosen x) (edgeList (chosen c)) (edgeList (chosen m)) w
  have sparse : OrdinarySourceSparseBalance.Sparse d U :=
    fun i hi ho => (OrdinarySourceFourSplit.four_split h c m U four cross i hi ho).le
  have cap := OrdinarySourceSparseBalance.physical h c m x w U sparse
  change (∑v∈U,(endpoints R).count v.val) ≤ 2*U.card+OrdinarySourceCutBalance.partialCount d U at cap
  rw [handshake_fin,four] at cap
  have pay := OrdinarySourceCutCover.partial_marked d U
  rw [OrdinarySourcePhysicalDensity.crossing_eq] at pay
  have same : boundary (labels U) (OrdinarySourceCutCover.coverEdges d)=boundary (labels U) (edgeList (chosen c)) :=
    ((OrdinarySourcePhysicalDensity.aligned_cover h c m).filter _).length_eq
  change 2*OrdinarySourceCutBalance.partialCount d U ≤ boundary (labels U) (OrdinarySourceCutCover.coverEdges d) at pay
  rw [same,cross] at pay
  change inner (labels U) R≤4
  omega

/-- The nontrivial equality cases are exactly a five-copy edge, a whole
triangle with two rounded internal edges, or a whole square with three. -/
theorem counts (h : 5≤n) (c : First n 2) (m : First n 1)
    (x : Perfect (network (relaxed h c m)) (required (relaxed h c m))) (w : Weights) (U : Finset (Fin n)) :
    let C := edgeList (chosen c); let M := edgeList (chosen m)
    let R := heavyBag (relaxed h c m) (chosen x) C M w; let S := labels U
    Tight (physicalBag h c m x w) U ↔
      (U.card=2 ∧ inner S C=1 ∧ inner S M=1 ∧ inner S R=1) ∨
      (U.card=3 ∧ inner S C=3 ∧ inner S M=1 ∧ inner S R=2) ∨
      (U.card=4 ∧ inner S C=4 ∧ inner S M=2 ∧ inner S R=3) := by
  let C := edgeList (chosen c); let M := edgeList (chosen m)
  let R := heavyBag (relaxed h c m) (chosen x) C M w
  let S := labels U
  dsimp only
  constructor
  · intro ⟨two,sat⟩
    rcases (OrdinarySourcePhysicalDensity.tight_profile h c m x w U two).mp sat with a|b|bad|d
    · exact Or.inl a
    · exact Or.inr (Or.inl b)
    · obtain ⟨four,ic,_,ir⟩ := bad
      have degree := hand_first U c
      dsimp only at degree
      have cross : boundary (labels U) (edgeList (chosen c))=2 := by rw [four,ic] at degree; omega
      have room := square_bound h c m x w U four cross
      rw [ir] at room; contradiction
    · exact Or.inr (Or.inr d)
  · intro casesU
    have two : 2≤U.card := by rcases casesU with h|h|h <;> have := h.1 <;> omega
    refine ⟨two,(OrdinarySourcePhysicalDensity.tight_profile h c m x w U two).mpr ?_⟩
    rcases casesU with a|a|a
    · exact Or.inl a
    · exact Or.inr (Or.inl a)
    · exact Or.inr (Or.inr (Or.inr a))

theorem shape (h : 5≤n) (c : First n 2) (m : First n 1)
    (x : Perfect (network (relaxed h c m)) (required (relaxed h c m))) (w : Weights) (U : Finset (Fin n))
    (tight : Tight (physicalBag h c m x w) U) :
    Shape (relaxed h c m) (edgeList (chosen c)) (edgeList (chosen m)) U := by
  rcases (counts h c m x w U).mp tight with a|b|z
  · exact pair_shape _ c m U a.1 a.2.1 a.2.2.1
  all_goals
    have info : inner (labels U) (edgeList (chosen c))=U.card ∧
        ((U.card=3 ∧ inner (labels U) (edgeList (chosen m))=1) ∨
          (U.card=4 ∧ inner (labels U) (edgeList (chosen m))=2)) := by
      first | exact ⟨b.2.1.trans b.1.symm,Or.inl ⟨b.1,b.2.2.1⟩⟩ | exact ⟨z.2.1.trans z.1.symm,Or.inr ⟨z.1,z.2.2.1⟩⟩
    have deg := hand_first U c
    dsimp only at deg; rw [info.1] at deg
    have closedC := closed (show boundary (labels U) (edgeList (chosen c))=0 by omega)
    obtain ⟨i,eq⟩ := OrdinarySourceSmallClosed.marked h c m U closedC info.2
    exact .kite i eq closedC

/-- Any two nontrivial tight sets are disjoint or nested. In particular
there are no crossing tight sets to reconcile when choosing local trees. -/
theorem laminar (h : 5≤n) (c : First n 2) (m : First n 1)
    (x : Perfect (network (relaxed h c m)) (required (relaxed h c m))) (w : Weights) (A B : Finset (Fin n))
    (a : Tight (physicalBag h c m x w) A) (b : Tight (physicalBag h c m x w) B) :
    A⊆B ∨ B⊆A ∨ Disjoint A B :=
  OrdinarySourceTightFamily.laminar ((projected_matching m).nodup_iff.mpr (List.nodup_range n))
    (shape h c m x w A a) (shape h c m x w B b)

end OrdinarySourceTightSets
#print axioms OrdinarySourceTightSets.counts
#print axioms OrdinarySourceTightSets.shape
#print axioms OrdinarySourceTightSets.laminar
