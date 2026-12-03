import OrdinaryFallbackStreamed

/-! The even solver reads a finite matrix. Zero extension at both the original
dimension and a contracted dimension preserves every tour score. -/
namespace OrdinaryFiniteOracle
open TourAlgorithm PathSplice FourFifthsSolver RationalInput

def normal (n : Nat) (w : Weights) : Weights :=
  fun i j => if i<n ∧ j<n then w i j else 0

theorem idempotent (n : Nat) (w : Weights) : normal n (normal n w)=normal n w := by
  funext i j; unfold normal; split <;> rfl

theorem symmetric (n : Nat) (w : Weights) (h : ∀ i j,w i j=w j i) :
    ∀ i j,normal n w i j=normal n w j i := by
  intro i j
  by_cases a : i<n <;> by_cases b : j<n <;> simp [normal,a,b,h i j]

theorem nonnegative (n : Nat) (w : Weights) (h : ∀ i j,0≤w i j) :
    ∀ i j,0≤normal n w i j := by
  intro i j; unfold normal; split <;> first | apply h | rfl

private theorem walk_eq (n : Nat) (w : Weights) (a b : Nat) (xs : List Nat)
    (ha : a<n) (hb : b<n) (room : ∀i∈xs,i<n) :
    walk (normal n w) a xs b=walk w a xs b := by
  induction xs generalizing a with
  | nil => simp [walk,normal,ha,hb]
  | cons i xs ih =>
    have hi := room i (.head _)
    simp only [walk,normal,if_pos (And.intro ha hi)]
    rw [ih i hi (fun j hj => room j (.tail _ hj))]

theorem score_eq (n : Nat) (w : Weights) (t : Tour (List.range n)) :
    cycleCost (normal n w) t.val=cycleCost w t.val := by
  obtain ⟨xs,perm⟩ := t
  cases xs with
  | nil => rfl
  | cons a xs =>
    have h : ∀v∈a::xs,v<n := fun v hv => List.mem_range.mp (perm.mem_iff.mp hv)
    exact walk_eq n w a a xs (h a (.head _)) (h a (.head _)) (fun v hv => h v (.tail _ hv))

private theorem transferScore (n : Nat) (w : Weights) (t : Tour (List.range n))
    (ok : (7511:Int)*cycleCost (normal n w) (exact (normal n w) (List.range n)).val ≤
      10000*cycleCost (normal n w) t.val) :
    (7511:Int)*cycleCost w (exact w (List.range n)).val ≤ 10000*cycleCost w t.val := by
  have cmp := exact_max (normal n w) (List.range n) (exact w (List.range n))
  rw [score_eq] at cmp
  rw [score_eq n w t] at ok
  omega

def even (vs : List Nat) (w : Weights) : Tour vs :=
  OrdinaryTransferFallback.evenSolver 100 OrdinaryFallbackStreamed.backend vs (normal vs.length w)

theorem even_ratio : OrdinaryParity.EvenRatio 7511 10000 even := by
  intro n w size parity sym nn
  apply transferScore
  simpa only [even,List.length_range] using
    OrdinaryFallbackApproximate.even _ OrdinaryFallbackStreamed.approximate n (normal n w)
      size parity (symmetric n w sym) (nonnegative n w nn)

def ordinary (vs : List Nat) (w : Weights) : Tour vs :=
  OrdinaryParity.fromEven even vs (normal vs.length w)

theorem ratio : CenteredQueryConverse.OrdinaryRatio 7511 10000 ordinary := by
  intro n w size sym nn
  apply transferScore
  simpa only [ordinary,List.length_range] using
    OrdinaryParity.fromEven_ratio 7511 10000 (by decide) even even_ratio n (normal n w)
      size (symmetric n w sym) (nonnegative n w nn)

theorem rational {n : Nat} (w : Instance n) (sym : ∀i j,w i j=w j i) :
    score w (shortest w).val + (751/1000 : ℚ)*(score w (longest w).val-score w (shortest w).val) ≤
      score w (DifferentialMaxTSP.solveRational (1000*10000) ordinary w).val :=
  TransferAnyOrdinary.rational_transfer 751 1000 7511 10000 (by decide) (by decide) (by decide)
    ordinary ratio w sym

end OrdinaryFiniteOracle
#print axioms OrdinaryFiniteOracle.rational
