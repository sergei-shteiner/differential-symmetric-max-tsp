import Main

/-! A per-input correctness theorem for the differential reduction. The ordinary tour
is required to meet a target-dependent score on the single clipped query that is
actually asked. The upper bound and the tour can be certified independently. -/
namespace TransferQuerySlack
open TourAlgorithm PathSplice FourFifthsSolver RationalInput
set_option maxHeartbeats 900000

def query (k n : Nat) (w : Weights) : Weights :=
  clip (residual w (cappedCenter n (capacity k) w))

private theorem account (a b L H M m Q A : Int) (a0 : 0 ≤ a) (ab : a ≤ b) (lpos : 0 < L)
    (hn : 0 ≤ H) (hi : M ≤ H) (lo : L*m ≤ 6*H) (repair : L*Q ≤ L*A+H)
    (enough : (a*L+7*b)*H ≤ b*L*Q) : a*M+(b-a)*m ≤ b*A := by
  have high := mul_le_mul_of_nonneg_left hi (mul_nonneg a0 lpos.le)
  have short := mul_le_mul_of_nonneg_left lo (sub_nonneg.mpr ab)
  have safe := mul_le_mul_of_nonneg_left repair (a0.trans ab)
  apply le_of_mul_le_mul_left (a := L) _ lpos
  nlinarith only [high,short,safe,enough,mul_nonneg a0 hn]

/-- Every sufficient score in this theorem refers to the actual query on this
input. No specification of the tour-producing function on other inputs is needed. -/
theorem integer_transfer (a b k n : Nat) (ab : a ≤ b) (layers_ok : 4 ≤ layers k)
    (w : Weights) (sym : ∀ i j, w i j = w j i) (ordinary : Ordinary)
    (enough : cutoff k ≤ n →
      let h := query k n w
      ((a:Int)*(layers k:Int)+7*b)*cycleCost h (exact h (List.range n)).val ≤
        (b:Int)*(layers k:Int)*cycleCost h (ordinary (List.range n) h).val) :
    (a:Int)*cycleCost w (exact w (List.range n)).val +
      ((b:Int)-a)*cycleCost w (low w (List.range n)).val ≤
      (b:Int)*cycleCost w (solveWithOrdinary k ordinary n w).val := by
  let vs := List.range n
  let u := exact w vs
  let v := low w vs
  have amin : (0:Int) ≤ a := by omega
  have order : (a:Int) ≤ b := by omega
  by_cases small : n < cutoff k
  · have top := exact_max (double w) vs u
    rw [cycle_double,cycle_double] at top
    have hu : cycleCost w u.val ≤ cycleCost w (exact (double w) vs).val := by omega
    have hv := (low_min w vs u).trans hu
    have x := mul_le_mul_of_nonneg_left hu amin
    have y := mul_le_mul_of_nonneg_left hv (sub_nonneg.mpr order)
    change _ ≤ (b:Int)*cycleCost w (solve k _ vs (double w)).val
    rw [solve,if_pos (show vs.length < cutoff k by simpa [vs])]
    change (a:Int)*cycleCost w u.val + ((b:Int)-a)*cycleCost w v.val ≤ _
    dsimp only [v] at *
    nlinarith only [x,y]
  · have run : cutoff k ≤ n := Nat.le_of_not_gt small
    let L : Int := layers k
    let c := cappedCenter n (capacity k) w
    let s := residual w c
    let h := query k n w
    let H := cycleCost h (exact h vs).val
    let out := large k cappedCenter ordinary w vs
    have lpos : 0 < L := by dsimp [L]; omega
    obtain ⟨⟨t,tshort⟩,safe⟩ := query_estimates k n cappedCenter ordinary w
      cappedCenter_correct (short_of_normalized normalized_short) sym layers_ok run
    change L*cycleCost s t.val ≤ 6*H at tshort
    change L*cycleCost h (ordinary vs h).val ≤ L*cycleCost s out.val + H at safe
    have shift (x : Tour vs) : cycleCost s x.val =
        2*cycleCost w x.val - 2*DifferentialTSP.vertexSum (extend c.potential) vs := by
      change cycleCost (DifferentialTSP.shifted (double w) (extend c.potential)) x.val = _
      rw [center_cost (double w) _ vs x,cycle_double]
    have low : cycleCost s v.val ≤ cycleCost s t.val := by
      rw [shift,shift]
      have := low_min w vs t
      dsimp only [v]; omega
    have lo := (mul_le_mul_of_nonneg_left low lpos.le).trans tshort
    have hi : cycleCost s u.val ≤ H :=
      (cycle_mono s h (fun i j => le_max_right ..) _).trans (exact_max h vs u)
    have bound := account (a:Int) b L H _ _ _ _ amin order lpos (clip_nonneg s _) hi lo safe (enough run)
    rw [shift,shift,shift] at bound
    change _ ≤ (b:Int)*cycleCost w (solve k _ vs (double w)).val
    rw [solve,if_neg (show ¬vs.length < cutoff k by simpa [vs])]
    change (a:Int)*cycleCost w u.val + ((b:Int)-a)*cycleCost w v.val ≤ (b:Int)*cycleCost w out.val
    nlinarith only [bound]

/-- Using twice the target denominator, a clipped tour of ordinary ratio
(10a+1)/(10b) suffices for differential target a/b. On the exact branch the
single-query hypothesis is vacuous. -/
theorem rational_transfer (a b : Nat) (strict : 5*a < 4*b) {n : Nat}
    (w : Instance n) (sym : ∀ i j, w i j = w j i) (ordinary : Ordinary)
    (enough : cutoff (2*b) ≤ n →
      let h := query (2*b) n (integerEdge w (denominator w))
      (10*(a:Int)+1)*cycleCost h (exact h (List.range n)).val ≤
        (10*(b:Int))*cycleCost h (ordinary (List.range n) h).val) :
    score w (shortest w).val + (a:ℚ)/b * (score w (longest w).val - score w (shortest w).val) ≤
      score w (DifferentialMaxTSP.solveRational (2*b) ordinary w).val := by
  apply lift_ratio w _ a b (by omega)
  apply integer_transfer a b (2*b) n (by omega)
    (by unfold layers; omega) _ (symmetry w sym _) ordinary
  intro big
  have pay := enough big
  let h := query (2*b) n (integerEdge w (denominator w))
  change (10*(a:Int)+1)*cycleCost h (exact h (List.range n)).val ≤
    (10*(b:Int))*cycleCost h (ordinary (List.range n) h).val at pay
  have scale := mul_le_mul_of_nonneg_left pay (show (0:Int) ≤ 7*b by omega)
  change _ ≤ _ * cycleCost h (ordinary (List.range n) h).val
  change ((a:Int)*(layers (2*b):Int)+7*b)*cycleCost h (exact h (List.range n)).val ≤ _
  simp only [layers,Nat.cast_mul,Nat.cast_ofNat]
  nlinarith only [scale]

end TransferQuerySlack
#print axioms TransferQuerySlack.integer_transfer
#print axioms TransferQuerySlack.rational_transfer
