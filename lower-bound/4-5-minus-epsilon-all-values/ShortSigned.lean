import ShortRational
import TourAlgorithm

/-! Switch between the finite edge-list price and an arbitrary signed matrix.
Only distinct in-range endpoints are ever used by an actual tour. -/
namespace CappedShortSigned
open CheapForest PathSplice CappedShortTour CappedShortLaw TourAlgorithm
open scoped BigOperators

private def edgesOfClip (n : ℕ) (s : Weights) := MeanBridge.edgesOf n
  (fun i j => (clip s i j).toNat)

private theorem edge_price {n : ℕ} (s : Weights)
    (sym : ∀ i < n, ∀ j < n, s i j = s j i)
    (i j : ℕ) (hi : i < n) (hj : j < n) (ne : i ≠ j) :
    price (edgesOfClip n s) i j = clip s i j := by
  let w := fun i j => (clip s i j).toNat
  have above (a b : ℕ) (h : a < b) (hb : b < n) :
      CheapSplice.graph (MeanBridge.edgesOf n w) a b = w a b := by
    simp [MeanBridge.edgesOf, MeanBridge.triangle_value _ _ _ _ _ _ h,hb]
  have equal : CheapSplice.graph (MeanBridge.edgesOf n w) i j = w i j := by
    by_cases h : i < j
    · exact above i j h hj
    · rw [CheapSplice.graph_symmetric,above j i (by omega) hi]
      simp only [w,clip,sym i hi j hj]
  change ((CheapSplice.graph (MeanBridge.edgesOf n w) i j : ℕ) : ℤ) = _
  rw [equal]; exact Int.toNat_of_nonneg (Int.le_max_left ..)

private theorem same_cycle {n : ℕ} (hn : 2 ≤ n) (s : Weights)
    (sym : ∀ i < n, ∀ j < n, s i j = s j i) (t : List ℕ) (perm : t.Perm (List.range n)) :
    cycleCost (price (edgesOfClip n s)) t = cycleCost (clip s) t := by
  simpa using MeanBridge.map_cycle id (clip s) (price (edgesOfClip n s))
    n hn (fun i hi j hj ne => edge_price s sym i j hi hj ne) t perm

/-- Rational matching laws produce an actual signed tour satisfying the
short-tour inequality, for any signed integer weights on distinct pairs. -/
theorem signed_short_tour {A : Type*} [Fintype A] {n L : ℕ} (s : Weights)
    (sym : ∀ i < n, ∀ j < n, s i j = s j i) (draw : A → Draw n L (clip s))
    (mass : A → ℚ) (nn : ∀ x, 0 ≤ mass x) (total : ∑ x, mass x = 1)
    (hL : 0 < L) (large : 2*L ≤ n)
    (boundaries : ∀ i < n, ∀ j < n, i ≠ j →
      (L:ℚ)^2*(∑ x, mass x * (boundary L ((draw x).layer i) * boundary L ((draw x).layer j) : ℕ)) ≤ 4)
    (deficit : ∀ i < n, (L:ℚ)^2*(∑ x, mass x * (missing (draw x) i : ℕ)) ≤ 2) :
    ∃ t : Tour (List.range n), (L:ℤ)*cycleCost s t.val ≤
      6*cycleCost (clip s) (exact (clip s) (List.range n)).val := by
  let edges := edgesOfClip n s
  let alter (o : Draw n L (clip s)) : Draw n L (price edges) :=
    { layer := o.layer, arcs := o.arcs, levels := o.levels, sources := o.sources,
      targets := o.targets, valid := fun e he => by
        obtain ⟨hl,hr,rise,zero⟩ := o.valid e he
        have ne : e.1 ≠ e.2 := by intro bad; rw [bad] at rise; omega
        exact ⟨hl,hr,rise,(edge_price s sym _ _ hl hr ne).trans zero⟩ }
  let H := cycleCost (clip s) (exact (clip s) (List.range n)).val
  have positive : 0 ≤ H := clip_nonneg _ _
  have hn : 2 ≤ n := by omega
  obtain ⟨t,perm,bound⟩ := CappedShortRational.short_tour_of_rational_law edges
    (fun x => alter (draw x)) mass nn total hL large boundaries deficit H.toNat (by
      intro t perm
      rw [same_cycle hn s sym t perm,Int.toNat_of_nonneg positive]
      exact exact_max (clip s) (List.range n) ⟨t,perm⟩)
  rw [same_cycle hn s sym t perm,Int.toNat_of_nonneg positive] at bound
  exact ⟨⟨t,perm⟩,le_trans (Int.mul_le_mul_of_nonneg_left
    (cycle_mono s (clip s) (fun _ _ => Int.le_max_right ..) t) (Int.ofNat_zero_le _)) bound⟩

end CappedShortSigned
#print axioms CappedShortSigned.signed_short_tour
