import OrdinarySourceForestDensity
import OrdinarySourceCutBalance
import OrdinarySourceCutCover
import OrdinarySourceSmallClosed

/-! The numerical forest-packing inequalities for the multigraph of the
three physical factors. Every parallel copy counts, for every city set. -/
namespace OrdinarySourcePhysicalDensity
open OrdinaryFactor OrdinaryInitialOptimization OrdinaryInitialPipeline OrdinaryRelaxedCover
  OrdinaryColors OrdinaryCutDensity OrdinaryFiveSimpleSource OrdinarySourceForestDensity
  TourAlgorithm Finset
variable {n : Nat}
set_option maxHeartbeats 1500000

private theorem rim_align (m : List Edge) (vs : List (Fin n)) :
    (circuit ((align m vs).map Fin.val)).Perm (circuit (vs.map Fin.val)) := by
  match vs with
  | [] | [_] | [_,_] | _::_::_::_::_ => exact .refl _
  | [a,b,c] =>
    simp only [align]
    split_ifs
    · exact List.perm_append_comm (l₁ := [edge c.val a.val]) (l₂ := [edge a.val b.val,edge b.val c.val])
    · exact List.perm_append_comm (l₁ := [edge b.val c.val,edge c.val a.val]) (l₂ := [edge a.val b.val])
    · exact .refl _

theorem aligned_cover (h : 5≤n) (c : First n 2) (m : First n 1) :
    (OrdinarySourceCutCover.coverEdges (relaxed h c m)).Perm (edgeList (chosen c)) := by
  apply List.Perm.trans _ (cyclesOf_edges c)
  let es := edgeList (chosen m)
  change (((cyclesOf c).map (align es)).flatMap _).Perm _
  generalize cyclesOf c = rows
  induction rows with
  | nil => exact .refl _
  | cons r rs ih => exact (rim_align es r).append ih

theorem crossing_eq (S : Finset Nat) (es : List Edge) :
    OrdinarySourceCutCover.crossing S es = boundary S es := by
  apply congrArg List.length
  apply List.filter_congr
  intro e _
  by_cases a : e.1∈S <;> by_cases b : e.2∈S <;> simp [a,b]

private theorem inside_sum (S : Finset Nat) (C M R : List Edge) :
    inner S (C++C++M++M++R)=2*inner S C+2*inner S M+inner S R := by
  simp [inner,List.filter_append]; omega

private theorem rounded_boundary (h : 5≤n) (c : First n 2) (m : First n 1)
    (x : Perfect (network (relaxed h c m)) (required (relaxed h c m)))
    (w : Weights) (U : Finset (Fin n)) :
    let C := edgeList (chosen c); let M := edgeList (chosen m)
    let R := heavyBag (relaxed h c m) (chosen x) C M w
    2*inner (labels U) R+boundary (labels U) R ≤ 2*U.card+boundary (labels U) C := by
  let C := edgeList (chosen c)
  let d := relaxed h c m
  let R := heavyBag d (chosen x) C (edgeList (chosen m)) w
  let S := labels U
  have pay : 2*OrdinarySourceCutBalance.partialCount d U ≤ boundary S C := by
    have cap := OrdinarySourceCutCover.partial_marked d U
    rw [crossing_eq] at cap
    exact cap.trans_eq (((aligned_cover h c m).filter _).length_eq)
  have deg := (OrdinarySourceCutBalance.physical h c m x w U).1
  change (∑v∈U,(endpoints R).count v.val) ≤ _ at deg
  rw [handshake_fin] at deg
  exact deg.trans (Nat.add_le_add_left pay _)

/-- Boundary edges give positive slack at every cut crossed by the source. -/
theorem boundary_budget (h : 5≤n) (c : First n 2) (m : First n 1)
    (x : Perfect (network (relaxed h c m)) (required (relaxed h c m)))
    (w : Weights) (U : Finset (Fin n)) :
    let C := edgeList (chosen c); let M := edgeList (chosen m)
    let R := heavyBag (relaxed h c m) (chosen x) C M w
    let S := labels U
    2*inner S (C++C++M++M++R)+boundary S C+2*boundary S M+boundary S R ≤ 8*U.card := by
  dsimp only
  rw [inside_sum]
  have hc := hand_first U c
  have hm := hand_first U m
  have hr := rounded_boundary h c m x w U
  dsimp only at hc hm hr
  omega

/-- Every nonempty city set U satisfies BOTH density inequalities for
the literal multigraph H = 2C+2M+R. The result holds for feasible input
factors, before any use of their weight optimality. -/
theorem physical (h : 5≤n) (c : First n 2) (m : First n 1)
    (x : Perfect (network (relaxed h c m)) (required (relaxed h c m)))
    (w : Weights) (U : Finset (Fin n)) (pos : 0<U.card) :
    let C := edgeList (chosen c); let M := edgeList (chosen m)
    let R := heavyBag (relaxed h c m) (chosen x) C M w
    let H := C++C++M++M++R
    inner (labels U) H ≤ 4*U.card ∧ inner (labels U) H ≤ 5*(U.card-1) := by
  let C := edgeList (chosen c)
  let M := edgeList (chosen m)
  let d := relaxed h c m
  let X := chosen x
  let R := heavyBag d X C M w
  let S := labels U
  have hc : 2*inner S C+boundary S C=2*U.card := hand_first U c
  have hm : 2*inner S M+boundary S M=U.card := (hand_first U m).trans (Nat.one_mul _)
  have strip := rounded_boundary h c m x w U
  change 2*inner S R+boundary S R ≤ 2*U.card+boundary S C at strip
  have cut : 2*inner S R ≤ 2*U.card+boundary S C := by omega
  have small (sm : U.card≤2) : 2*inner S C+2*inner S M+inner S R ≤5*(U.card-1) := by
    have first (k) (f : First n k) := tiny U (edgeList (chosen f)) pos sm (unique_list _) (edgeList_strict _)
    have a := first 2 c
    have b := first 1 m
    have z := tiny U R pos sm (heavy_simple d X C M w) (fun e he => (heavy_shape d X C M w e he).1)
    change inner S C ≤ _ at a
    change inner S M ≤ _ at b
    change inner S R ≤ _ at z
    omega
  have kite (zero : boundary S C=0) (tight : (U.card=3 ∧ inner S M=1) ∨ (U.card=4 ∧ inner S M=2)) :
      inner S R<U.card := by
    obtain ⟨i,eq⟩ := OrdinarySourceSmallClosed.marked h c m U (closed zero) tight
    have cap := OrdinarySourceCutCover.heavy_marked d X (projection x) i C M w
    change inner (labels U) R < U.card
    rw [eq]
    exact cap
  have pack := density _ _ _ _ _ _ hc hm cut small kite
  change inner S (C++C++M++M++R) ≤ _ ∧ inner S (C++C++M++M++R) ≤ _
  rw [inside_sum]
  exact ⟨by omega,pack⟩

/-- The nontrivial vertex sets tight for five forests have size at most
four. The four alternatives list the exact induced counts of C, M and R.
Consequently all tight sets can be enumerated using O(n^4) candidate sets. -/
theorem tight_profile (h : 5≤n) (c : First n 2) (m : First n 1)
    (x : Perfect (network (relaxed h c m)) (required (relaxed h c m)))
    (w : Weights) (U : Finset (Fin n)) (two : 2≤U.card) :
    let C := edgeList (chosen c); let M := edgeList (chosen m)
    let R := heavyBag (relaxed h c m) (chosen x) C M w
    let S := labels U
    inner S (C++C++M++M++R)=5*(U.card-1) ↔
      (U.card=2 ∧ inner S C=1 ∧ inner S M=1 ∧ inner S R=1) ∨
      (U.card=3 ∧ inner S C=3 ∧ inner S M=1 ∧ inner S R=2) ∨
      (U.card=4 ∧ inner S C=3 ∧ inner S M=2 ∧ inner S R=5) ∨
      (U.card=4 ∧ inner S C=4 ∧ inner S M=2 ∧ inner S R=3) := by
  let C := edgeList (chosen c); let M := edgeList (chosen m)
  let R := heavyBag (relaxed h c m) (chosen x) C M w
  let S := labels U
  dsimp only; rw [inside_sum]
  have hc : 2*inner S C+boundary S C=2*U.card := hand_first U c
  have hm : 2*inner S M+boundary S M=U.card := (hand_first U m).trans (Nat.one_mul _)
  have cut : 2*inner S R+boundary S R≤2*U.card+boundary S C := rounded_boundary h c m x w U
  have prop (V : List Edge) (nd : V.Nodup) (lt : ∀e∈V,e.1<e.2) : 2*inner S V≤U.card*U.card-U.card := by
    have est := OrdinaryCutDensity.simple_bound S V (simple_of_strict V nd lt)
    have card : S.card=U.card := Finset.card_image_of_injective _ Fin.val_injective
    rwa [card] at est
  have capC := prop C (unique_list _) (edgeList_strict _)
  have capR := prop R (heavy_simple _ _ _ _ _) (fun e he => (heavy_shape _ _ _ _ _ e he).1)
  change 2*inner S C+2*inner S M+inner S R = 5*(U.card-1) ↔
      (U.card=2 ∧ inner S C=1 ∧ inner S M=1 ∧ inner S R=1) ∨
      (U.card=3 ∧ inner S C=3 ∧ inner S M=1 ∧ inner S R=2) ∨
      (U.card=4 ∧ inner S C=3 ∧ inner S M=2 ∧ inner S R=5) ∨
      (U.card=4 ∧ inner S C=4 ∧ inner S M=2 ∧ inner S R=3)
  constructor
  · intro eq
    have casesU : U.card=2 ∨ U.card=3 ∨ U.card=4 := by omega
    rcases casesU with sz|sz|sz <;> rw [sz] at capC capR hc hm cut eq ⊢ <;> omega
  · intro casesU
    rcases casesU with h|h|h|h <;> obtain ⟨s,a,b,z⟩ := h <;> omega

end OrdinarySourcePhysicalDensity
#print axioms OrdinarySourcePhysicalDensity.physical
#print axioms OrdinarySourcePhysicalDensity.boundary_budget
#print axioms OrdinarySourcePhysicalDensity.tight_profile
