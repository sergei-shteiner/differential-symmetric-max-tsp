import OrdinaryTransferFallback

/-! Sensitivity of the five-choice tour construction to approximate degree
factors. On all the long cover cycles together, the proof spends the cover's
global optimality deficit once. The replacement rows below are witnesses in
the proof only. The tour program still enumerates paths only on short rows. -/
namespace OrdinaryFallbackApproximate
open TourAlgorithm PathSplice OrdinaryKiteFree OrdinaryColors OrdinaryBlockPaths
  OrdinaryTransferInternal OrdinaryComponentPaths
open private proper_rows open_price from OrdinaryTransferInternal
open private sum_within from OrdinaryComponentPaths

def CoverGap (w : Weights) (vs : List Nat) (cs : List (List Nat)) (gap : Int) : Prop :=
  ∀ ds : List (List Nat), ds.flatten.Perm vs → (∀ d ∈ ds, 3 ≤ d.length) →
    coverValue w ds ≤ coverValue w cs + gap

private def upgrade (K : Nat) (w : Weights) (c : List Nat) : List Nat :=
  if K ≤ c.length ∧ cycleCost w c < cycleCost w (localBest w c).val
  then (localBest w c).val else c

private theorem upgrade_perm (K : Nat) (w : Weights) (c : List Nat) :
    (upgrade K w c).Perm c := by
  unfold upgrade
  split
  · exact (localBest w c).property
  · exact .refl _

private def gain (K : Nat) (w : Weights) (c : List Nat) : Int :=
  cycleCost w (upgrade K w c) - cycleCost w c

private theorem gain_total (K : Nat) (w : Weights) (cs : List (List Nat)) :
    total (gain K w) cs = coverValue w (cs.map (upgrade K w)) - coverValue w cs := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    change gain K w c + total (gain K w) cs =
      cycleCost w (upgrade K w c) + coverValue w (cs.map (upgrade K w))
        - (cycleCost w c + coverValue w cs)
    rw [ih,gain]; omega

private theorem gain_budget (K : Nat) (w : Weights) (cs : List (List Nat)) (vs : List Nat)
    (span : cs.flatten.Perm vs) (size : ∀ c ∈ cs, 3 ≤ c.length)
    (gap : Int) (approx : CoverGap w vs cs gap) : total (gain K w) cs ≤ gap := by
  have perm (ds : List (List Nat)) : (ds.map (upgrade K w)).flatten.Perm ds.flatten := by
    induction ds with
    | nil => exact .nil
    | cons c ds ih => exact (upgrade_perm K w c).append ih
  have sz (d : List Nat) (hd : d ∈ cs.map (upgrade K w)) : 3 ≤ d.length := by
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hd
    rw [(upgrade_perm K w c).length_eq]
    exact size c hc
  have cmp := approx _ ((perm cs).trans span) sz
  rw [gain_total]
  omega

private theorem row_budget (K : Nat) (room : 5 ≤ K) (w : Weights)
    (nn : ∀ a b, 0 ≤ w a b) (c : List Nat) (size : 3 ≤ c.length) :
    (routeAt K w c).Perm c ∧
      ((K:Int)-1) * pathPay w (localBest w c).val ≤
      K * pathPay w (routeAt K w c) + ((K:Int)-1) * gain K w c := by
  by_cases small : c.length < K
  · have zero : gain K w c = 0 := by simp [gain,upgrade,Nat.not_le.mpr small]
    have nonneg (a : Nat) (xs : List Nat) : 0 ≤ tailPay w a xs := by
      induction xs generalizing a with
      | nil => rfl
      | cons x xs ih => exact add_nonneg (nn a x) (ih x)
    have pos : 0 ≤ pathPay w (localBest w c).val := by
      cases (localBest w c).val with | nil => rfl | cons a xs => exact nonneg a xs
    simp only [routeAt,if_pos small,zero,mul_zero,add_zero]
    exact ⟨(localBest w c).property,mul_le_mul_of_nonneg_right (by omega) pos⟩
  · obtain ⟨perm,score,avg⟩ := choose_spec w c (by intro h; simp [h] at size)
    have close := close_path w nn (localBest w c).val
    have cap : pathPay w (localBest w c).val ≤ cycleCost w c + gain K w c := by
      unfold gain upgrade
      split
      · omega
      · rename_i h; have := Nat.le_of_not_gt small; omega
    have loss := (mul_le_mul_of_nonneg_right (show (K:Int) ≤ c.length by omega)
      (nn (chooseCut w c).last (chooseCut w c).first)).trans avg
    rw [open_price] at score
    have bill := congrArg (fun x : Int => (K:Int)*x) score
    have use := mul_le_mul_of_nonneg_left cap (show 0 ≤ (K:Int)-1 by omega)
    simp only [routeAt,if_neg small]
    refine ⟨perm,?_⟩
    dsimp only at bill
    change (K:Int)*price w (chooseCut w c) ≤ _ at loss
    linarith only [use,bill,loss]

/-- Internal tour bound for a feasible cover within one additive gap of
maximum. The gap term is independent of the number of cycles. -/
theorem internal (K : Nat) (room : 5 ≤ K) (vs : List Nat) (w : Weights)
    (cs : List (List Nat)) (span : cs.flatten.Perm vs) (size : ∀ c ∈ cs, 3 ≤ c.length)
    (gap : Int) (approx : CoverGap w vs cs gap) (no : vs.Nodup)
    (nn : ∀ a b, 0 ≤ w a b) (t : Tour vs) :
    (candidateAt K w cs).Perm vs ∧ ((K:Int)-1)*cycleCost (internalPrices cs w) t.val ≤
      K*cycleCost w (candidateAt K w cs) + ((K:Int)-1)*gap := by
  have gp : 0 ≤ gap := by have := approx cs span size; omega
  have kp : (0:Int) ≤ K-1 := by omega
  cases cs with
  | nil =>
    have empty : vs = [] := (List.Perm.nil_eq span).symm
    subst vs
    have et := t.property.eq_nil
    simpa [et,candidateAt,cycleCost] using mul_nonneg kp gp
  | cons c cs =>
    cases cs with
    | nil =>
      have perm : c.Perm vs := by simpa using span
      have sz : 3 ≤ t.val.length := by rw [t.property.length_eq,← perm.length_eq]; exact size c (by simp)
      have bound := approx [t.val] (by simpa using t.property) (by simpa using sz)
      simp [coverValue,total] at bound
      have dom := cycle_mono (internalPrices [c] w) w (by
        intro i j
        simp only [internalPrices,total,within]
        split <;> simp [nn]) t.val
      have pos : 0 ≤ cycleCost w c := by
        have h := clip_nonneg w c
        rwa [show clip w=w by funext a b; exact max_eq_right (nn a b)] at h
      refine ⟨perm,?_⟩
      change ((K:Int)-1)*cycleCost _ _ ≤ K*cycleCost w c + _
      linarith only [mul_le_mul_of_nonneg_left (dom.trans bound) kp,pos]
    | cons d cs =>
      let rs := c :: d :: cs
      have outside := proper_rows rs vs span no (by simp [rs]) size
      have nd := List.nodup_flatten.mp (span.nodup_iff.mpr no)
      have each (r : List Nat) (hr : r∈rs) : (routeAt K w r).Perm r ∧
          ((K:Int)-1)*cycleCost (within r w) t.val ≤
          K*pathPay w (routeAt K w r) + ((K:Int)-1)*gain K w r := by
        have u := block_ceiling w nn vs r t.val no (nd.1 r hr)
          (fun v hv => span.mem_iff.mp (List.mem_flatten.mpr ⟨r,hr,hv⟩)) (outside r hr) t.property
        have ⟨p,h⟩ := row_budget K room w nn r (size r hr)
        exact ⟨p,(mul_le_mul_of_nonneg_left u kp).trans h⟩
      have collect (ds : List (List Nat)) (sub : ds⊆rs) :
          (ds.flatMap (routeAt K w)).Perm ds.flatten ∧
          ((K:Int)-1)*total (fun r => cycleCost (within r w) t.val) ds ≤
          K*pathPay w (ds.flatMap (routeAt K w)) + ((K:Int)-1)*total (gain K w) ds := by
        induction ds with
        | nil => exact ⟨.nil,by simp [total,pathPay]⟩
        | cons r ds ih =>
          obtain ⟨hp,hb⟩ := each r (sub (.head _))
          obtain ⟨tp,tb⟩ := ih (fun _ hm => sub (.tail _ hm))
          have join := mul_le_mul_of_nonneg_left (path_append w nn (routeAt K w r) (ds.flatMap (routeAt K w))) (Int.natCast_nonneg K)
          refine ⟨hp.append tp,?_⟩
          simp only [total,List.flatMap_cons]
          linarith only [hb,tb,join]
      have ⟨perm,bill⟩ := collect rs (fun _ h => h)
      refine ⟨perm.trans span,?_⟩
      change ((K:Int)-1)*cycleCost (internalPrices rs w) t.val ≤ K*cycleCost w (rs.flatMap (routeAt K w)) + _
      rw [sum_within]
      exact bill.trans (add_le_add (mul_le_mul_of_nonneg_left (close_path w nn _) (Int.natCast_nonneg K))
        (mul_le_mul_of_nonneg_left (gain_budget K w rs vs span size gap approx) kp))

open OrdinaryFactor OrdinaryDual OrdinaryInitialOptimization OrdinaryInitialPipeline
  OrdinaryTransferFactors OrdinaryTransferFallback FourFifthsSolver RationalInput
open OrdinaryTransferMatchings (masked outside)
open private selectTour from OrdinaryTransferFallback
set_option maxHeartbeats 1500000
attribute [local irreducible] OrdinaryTransferTours.raw candidateAt circuits

def optimum (n : Nat) (w : Weights) := cycleCost w (exact w (List.range n)).val

/-- This contract is imposed only on the feasible degree-one and degree-two
queries that the tour algorithm actually makes. Its slack is measured in
units of the maximum tour for the queried prices. -/
def ApproxFactors (backend : Backend) : Prop :=
  ∀ n k w, 3 ≤ n → n % 2 = 0 → (k = 1 ∨ k = 2) →
    (∀ i j, w i j = w j i) → (∀ i j, 0 ≤ w i j) →
    let x := backend n k w
    Feasible (complete n) (fun _ => k) x ∧
      ∀ y, Feasible (complete n) (fun _ => k) y →
        edgeWeight w (edgeList y) ≤ edgeWeight w (edgeList x) + optimum n w / 10000

private theorem cover_score {n : Nat} (w : Weights) (sym : ∀ i j, w i j = w j i)
    (c : First n 2) : coverValue w (OrdinaryTransferMatchings.rows c) = edgeWeight w (edgeList (chosen c)) := by
  rw [OrdinaryEulerianSwap.score_cycles w sym,OrdinaryTransferMatchings.rows,List.flatMap_map]
  exact total_perm (fun e : Edge => w e.1 e.2) (cyclesOf_edges c)

private theorem masked_optimum (n : Nat) (rs : List (List Nat)) (w : Weights)
    (nn : ∀ i j, 0 ≤ w i j) : optimum n (masked rs w) ≤ optimum n w := by
  apply (cycle_mono _ w _ _).trans (exact_max w _ (exact (masked rs w) _))
  intro i j
  unfold masked
  split <;> simp [nn]

private theorem trade (S I c m e t₁ t₂ g : Int) (s0 : 0 ≤ S)
    (cover : S ≤ c + g) (matching : S ≤ 2*(m+g)) (masked : S ≤ I+2*(e+g))
    (first : 99*I ≤ 100*t₁+99*g) (second : 100*(c+m)+2*e ≤ 200*t₂)
    (budget : 10000*g ≤ S) : 7511*S ≤ 10000*max t₁ t₂ := by
  have f := le_max_left t₁ t₂
  have h := le_max_right t₁ t₂
  linarith

theorem even (backend : Backend) (ok : ApproxFactors backend) :
    OrdinaryParity.EvenRatio 7511 10000 (evenSolver 100 backend) := by
  intro n w size even sym nn
  let S := optimum n w
  let g := S / 10000
  have ⟨cf,cnear⟩ := ok n 2 w size even (Or.inr rfl) sym nn
  obtain ⟨c,hc⟩ := (feasible_iff _ _ _).mp cf
  let rs := OrdinaryTransferMatchings.rows c
  have hp := OrdinaryTransferMatchings.rows_perm c
  have hs := (OrdinaryTransferMatchings.rows_shape c).2
  have ⟨mf,mnear⟩ := ok n 1 w size even (Or.inl rfl) sym nn
  obtain ⟨m,hm⟩ := (feasible_iff _ _ _).mp mf
  have sym' := OrdinaryTransferMatchings.masked_sym rs w sym
  have nn' := OrdinaryTransferMatchings.masked_nonnegative rs w nn
  have ⟨xf,xnear⟩ := ok n 1 (masked rs w) size even (Or.inl rfl) sym' nn'
  obtain ⟨x,hx⟩ := (feasible_iff _ _ _).mp xf
  obtain ⟨bc,bcmax⟩ := cover_exists w size
  obtain ⟨bm,bmmax⟩ := matching_exists w even
  obtain ⟨bx,bxmax⟩ := matching_exists (masked rs w) even
  have cgap : CoverGap w (List.range n) rs g := by
    intro ds pd sz
    have cmp := cover_max w bc bcmax ds pd sz
    have slack := cnear (chosen bc) (projection bc)
    rw [← hc] at slack
    rw [OrdinaryEulerianSwap.score_cycles w sym]
    exact cmp.trans ((cover_score w sym c).symm ▸ slack)
  let t := exact w (List.range n)
  have cg : S ≤ coverValue w rs + g := by
    have s := cgap [t.val] (by simpa using t.property) (by simpa [t.property.length_eq] using size)
    simpa [coverValue,total,S,t,optimum] using s
  have mg := OrdinaryTransferMatchings.matching_half w sym (by omega) even bm bmmax t
  have mslack := mnear (chosen bm) (projection bm)
  rw [← hm] at mslack
  have eg := OrdinaryTransferMatchings.external_half rs hp w sym (by omega) even bx bxmax t
  have eslack := xnear (chosen bx) (projection bx)
  rw [← hx,OrdinaryTransferMatchings.outside_weight,OrdinaryTransferMatchings.outside_weight] at eslack
  have egap : optimum n (masked rs w) / 10000 ≤ g := by
    have := masked_optimum n rs w nn
    dsimp [g,S]; omega
  have ⟨fp,fb⟩ := internal 100 (by decide) _ w rs hp hs g cgap (List.nodup_range n) nn t
  have ⟨sp,sb⟩ := OrdinaryTransferTours.bound w c m x sym nn
  let f := candidateAt 100 w rs
  let s := OrdinaryTransferTours.tour w c m x
  change 99*cycleCost (internalPrices rs w) t.val ≤ 100*cycleCost w f+99*g at fb
  rw [← OrdinaryEulerianSwap.score_cycles w sym] at sb
  have S0 : 0 ≤ S := by
    have p := clip_nonneg w t.val
    rwa [show clip w=w by funext a b; exact max_eq_right (nn a b)] at p
  have mag : 10000*g ≤ S := by dsimp [g]; omega
  change S ≤ _ at mg eg
  change _ ≤ _ + g at mslack
  have bd := trade S (cycleCost (internalPrices rs w) t.val) (coverValue w rs)
    (edgeWeight w (edgeList (chosen m))) (edgeWeight w (outside rs (edgeList (chosen x))))
    (cycleCost w f) (cycleCost w s) g S0 cg (by omega) (by omega) fb sb mag
  have cr : circuits (edgeList (backend n 2 w)) = rs := hc ▸ (cyclesOf_labels c).symm
  have computed : compute 100 backend n w = selectTour w f s := by
    rw [compute,cr,← hm,← hx]; rfl
  have span : (selectTour w f s).Perm (List.range n) := by
    unfold selectTour; split
    · exact sp
    · exact fp
  have perm : (compute 100 backend n w).isPerm (List.range n) :=
    List.isPerm_iff.mpr (computed ▸ span)
  simp only [evenSolver,List.length_range,dif_pos perm]
  rw [computed]
  change 7511*S ≤ 10000*cycleCost w (selectTour w f s)
  unfold selectTour
  split
  · rename_i h; rwa [max_eq_right h] at bd
  · rename_i h; rwa [max_eq_left (le_of_not_ge h)] at bd

/-- At a 1/10000 additive factor error in units of the instance's best tour,
the same tour program still has a strict margin for differential 75.1%. -/
theorem differential (backend : Backend) (ok : ApproxFactors backend)
    {n : Nat} (w : Instance n) (sym : ∀ i j, w i j=w j i) :
    score w (shortest w).val + (751/1000 : ℚ)*(score w (longest w).val-score w (shortest w).val) ≤
      score w (DifferentialMaxTSP.solveRational (1000*10000) (solverAt 100 backend) w).val :=
  TransferAnyOrdinary.rational_transfer 751 1000 7511 10000 (by decide) (by decide)
    (by decide) _ (OrdinaryParity.fromEven_ratio 7511 10000 (by decide) _ (even backend ok)) w sym

end OrdinaryFallbackApproximate
#print axioms OrdinaryFallbackApproximate.internal
#print axioms OrdinaryFallbackApproximate.differential
