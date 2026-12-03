import OrdinarySourceTightSets

/-! Boundary sizes of the tight sets after the internal paths are
contracted. Crossing copies are counted at their original multiplicity. -/
namespace OrdinarySourceTightBoundary
open OrdinaryFactor OrdinaryInitialOptimization OrdinaryInitialPipeline OrdinaryRelaxedCover
  OrdinarySourceForestDensity OrdinarySourceTightSets OrdinarySourceOrientation
  OrdinaryColors OrdinaryCutDensity OrdinaryFiveSimpleSource TourAlgorithm Finset
variable {n : Nat}

private theorem round_whole (d : Data n) (X : TagSet d) (ok : OrdinaryDual.Feasible (network d) (required d) X)
    (C M : List Edge) (w : Weights) (i : K d) :
    (∑v∈OrdinarySourceCutBalance.body d i,(endpoints (heavyBag d X C M w)).count v.val) =
      2*(OrdinarySourceCutBalance.body d i).card := by
  unfold heavyBag OrdinaryColors.heavier
  dsimp only
  split
  · exact OrdinarySourceCutBalance.whole_balance d X ok true i
  · exact OrdinarySourceCutBalance.whole_balance d X ok false i

theorem physical (h : 5≤n) (c : First n 2) (m : First n 1)
    (x : Perfect (network (relaxed h c m)) (required (relaxed h c m))) (w : Weights) (U : Finset (Fin n))
    (tight : Tight (physicalBag h c m x w) U) :
    let b := boundary (labels U) (physicalBag h c m x w)
    (U.card=2 ∧ 4≤b ∧ b≤8) ∨ (U.card=3 ∧ b=4) ∨ (U.card=4 ∧ b=2) := by
  let d := relaxed h c m
  let C := edgeList (chosen c); let M := edgeList (chosen m)
  let R := heavyBag d (chosen x) C M w; let H := physicalBag h c m x w
  let S := labels U
  have sum : boundary S H=2*boundary S C+2*boundary S M+boundary S R := by
    change boundary S (C++C++M++M++R)=_
    simp [boundary,List.filter_append]; omega
  have hc : 2*inner S C+boundary S C=2*U.card := hand_first U c
  have hm : 2*inner S M+boundary S M=U.card := (hand_first U m).trans (Nat.one_mul _)
  have casesU := (counts h c m x w U).mp tight
  change (U.card=2 ∧ inner S C=1 ∧ inner S M=1 ∧ inner S R=1) ∨
    (U.card=3 ∧ inner S C=3 ∧ inner S M=1 ∧ inner S R=2) ∨
    (U.card=4 ∧ inner S C=4 ∧ inner S M=2 ∧ inner S R=3) at casesU
  change (U.card=2 ∧ 4≤boundary S H ∧ boundary S H≤8) ∨ (U.card=3 ∧ boundary S H=4) ∨
    (U.card=4 ∧ boundary S H=2)
  rcases casesU with pair|tri|sq
  · have degree := (source_facts h c m x w).2.2
    have cap : (∑v∈U,(endpoints H).count v.val) ≤ 9*U.card := by
      simpa [Nat.mul_comm] using sum_le_sum (s:=U) (g:=fun _ => 9) (fun v _ => degree v)
    rw [handshake_fin] at cap
    change 2*inner S H+boundary S H ≤ 9*U.card at cap
    have sat : inner S H=5*(U.card-1) := tight.2
    obtain ⟨two,ic,im,_⟩ := pair
    rw [two] at sat cap hc hm
    exact Or.inl ⟨two,by omega,by omega⟩
  all_goals
    have info : inner S C=U.card ∧ inner S R+1=U.card ∧
        ((U.card=3 ∧ inner S M=1) ∨ (U.card=4 ∧ inner S M=2)) := by
      first | exact ⟨tri.2.1.trans tri.1.symm,by omega,Or.inl ⟨tri.1,tri.2.2.1⟩⟩
            | exact ⟨sq.2.1.trans sq.1.symm,by omega,Or.inr ⟨sq.1,sq.2.2.1⟩⟩
    have zero : boundary S C=0 := by omega
    obtain ⟨i,ui⟩ := OrdinarySourceSmallClosed.marked h c m U (closed zero) info.2.2
    have mass : (∑v∈U,(endpoints R).count v.val)=2*U.card := by
      rw [ui]; exact round_whole d (chosen x) (projection x) C M w i
    rw [handshake_fin] at mass
    change 2*inner S R+boundary S R=2*U.card at mass
    rcases info.2.2 with three|four
    · exact Or.inr (Or.inl ⟨three.1,by omega⟩)
    · exact Or.inr (Or.inr ⟨four.1,by omega⟩)

end OrdinarySourceTightBoundary
#print axioms OrdinarySourceTightBoundary.physical
