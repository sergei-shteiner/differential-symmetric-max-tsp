import TransferCycleClasses

/-! A class can pay for opening its cycles using edges between their endpoints.
The bound adds these independently computed credits across five classes and
also allows surplus weight in the original multigraph. -/
namespace TransferConnectorBudget
open OrdinaryKiteFree OrdinaryColors TransferCycleClasses TourAlgorithm PathSplice
set_option maxHeartbeats 900000

def arrange (w : Weights) : Forest → Forest
  | a::b::xs => (greedyGlue (fun i j => -w i j) a b xs).map orient
  | f => f

/-- The ceiling of the average weight of the joining edges. With a single
path the closing edge is forced, including for a spanning opened cycle. -/
def credit (w : Weights) : Forest → Int
  | [] => 0
  | [p] => w p.last p.first
  | a::b::xs => -((-directedPairs (four w) a b xs) / (4*((xs.length:Int)+1)))

private theorem arrangement (w : Weights) (sym : ∀ i j,w i j=w j i) (f : Forest) :
    (cities (arrange w f)).Perm (cities f) ∧
    insides w f + credit w f ≤ cycleCost w (cities (arrange w f)) := by
  match f with
  | [] => exact ⟨.refl _,le_rfl⟩
  | [p] =>
    refine ⟨.refl _,?_⟩
    change inside w p + 0 + w p.last p.first ≤ cycleCost w (cities [p])
    rw [cycle_decomposition]; simp [connectors,insides]
  | a::b::xs =>
    obtain ⟨order,le⟩ := greedy_splice_above w sym a b xs
    refine ⟨(orient_blocks_perm _).trans (order.flatMap_right Path.vertices),?_⟩
    let d := 4*((xs.length:Int)+1)
    let t := cycleCost w (cities (arrange w (a::b::xs))) - insides w (a::b::xs)
    let c := directedPairs (four w) a b xs
    change c ≤ d*t at le
    have dn : 0 < d := by unfold d; omega
    have low : (-t)*d ≤ -c := by rw [neg_mul,mul_comm t]; omega
    have := (Int.le_ediv_iff_mul_le dn).mpr low
    change insides w (a::b::xs) + -((-c)/d) ≤ cycleCost w (cities (arrange w (a::b::xs)))
    dsimp only [t] at this
    omega

def netLoss (w : Weights) (c : Class) :=
  loss w c.cycles - credit w (openClass w c)

def tour (w : Weights) (vs : List Nat) (cs : List Class) :=
  finish w vs (cs.map (fun c => arrange w (openClass w c)))

private theorem paid (w : Weights) (sym : ∀ i j,w i j=w j i)
    (c : Class) (nonempty : ∀ r ∈ c.cycles, r ≠ []) :
    let f := arrange w (openClass w c)
    (cities f).Perm (vertices c) ∧ edgeWeight w (edges c) - netLoss w c ≤ cycleCost w (cities f) := by
  obtain ⟨perm,eq⟩ := OrdinaryKiteFree.forest_spec w c.cycles nonempty
  obtain ⟨reorder,guarantee⟩ := arrangement w sym (openClass w c)
  constructor
  · apply reorder.trans
    simpa only [OrdinaryKiteFree.tour,openClass,vertices,cities,List.flatMap_append]
      using perm.append_left (cities c.paths)
  · rw [openClass,inside_append] at guarantee
    have cs := OrdinaryEulerianSwap.score_cycles w sym c.cycles
    have ps := forest_score w sym c.paths
    change edgeWeight w (classEdges c.paths ++ c.cycles.flatMap circuit) -
      (loss w c.cycles - credit w (openClass w c)) ≤ _
    rw [show ∀ x y, edgeWeight w (x++y) = edgeWeight w x + edgeWeight w y from total_append _,←cs,ps]
    change insides w c.paths + insides w (opened w c.cycles) + credit w (openClass w c) ≤
      cycleCost w (cities (arrange w (openClass w c))) at guarantee
    omega

/-- For five supplied classes a sufficient four-fifths certificate is
total net loss at most W − 4U, where W is the full edge-bag weight and
U is any upper bound on the optimum. No minimum cycle length is assumed. -/
theorem four_fifths (w : Weights) (sym : ∀ i j,w i j=w j i)
    (vs : List Nat) (cs : List Class) (U : Int) (five : cs.length=5)
    (span : ∀ c ∈ cs, (vertices c).Perm vs) (ne : ∀ c ∈ cs, ∀ r ∈ c.cycles, r ≠ [])
    (budget : total (netLoss w) cs + 4*U ≤ edgeWeight w (cs.flatMap edges)) :
    (tour w vs cs).Perm vs ∧ 4*U ≤ 5*cycleCost w (tour w vs cs) := by
  let A := cycleCost w (tour w vs cs)
  have pay (c) (hc : c ∈ cs) : edgeWeight w (edges c) - netLoss w c ≤ A := by
    apply (paid w sym c (ne c hc)).2.trans
    exact (best_spec _ vs _).2 _ (List.mem_cons_of_mem _ (List.mem_map.mpr
      ⟨_,List.mem_map.mpr ⟨c,hc,rfl⟩,rfl⟩))
  have sum := total_bound (fun c => edgeWeight w (edges c) - netLoss w c) cs A pay
  have add (l : List Class) : total (fun c => edgeWeight w (edges c) - netLoss w c) l =
      edgeWeight w (l.flatMap edges) - total (netLoss w) l := by
    induction l with
    | nil => rfl
    | cons c cs ih =>
      change (edgeWeight w (edges c) - netLoss w c) + total _ cs =
        edgeWeight w (edges c ++ cs.flatMap edges) - (netLoss w c + total (netLoss w) cs)
      rw [ih,show ∀ x y, edgeWeight w (x++y) = edgeWeight w x + edgeWeight w y from total_append _]
      omega
  rw [add,five] at sum
  refine ⟨finish_tour w vs _ ?_,?_⟩
  · intro f mem
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp mem
    exact (paid w sym c (ne c hc)).1.trans (span c hc)
  · change 4*U ≤ 5*A
    push_cast at sum
    omega

end TransferConnectorBudget
#print axioms TransferConnectorBudget.four_fifths
