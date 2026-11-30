import cheap_splice
import tour_bridge
import assignment_center

namespace MeanBridge
open CheapForest CheapSplice PathSplice DifferentialTSP

def row {n : Nat} (w : Nat → Nat → Nat) (v : Fin n) : (k : Nat) → k ≤ v.val → List (WeightedEdge n)
  | 0, _ => []
  | j+1, h =>
    {u := ⟨j,by omega⟩, v := v, different := by intro e; have := congrArg Fin.val e; simp at this; omega,
     weight := w j v.val} :: row w v j (by omega)

def triangle (n : Nat) (w : Nat → Nat → Nat) : (k : Nat) → k ≤ n → List (WeightedEdge n)
  | 0, _ => []
  | j+1, h => row w (⟨j,by omega⟩ : Fin n) j (Nat.le_refl _) ++ triangle n w j (by omega)

def edgesOf (n : Nat) (w : Nat → Nat → Nat) := triangle n w n (Nat.le_refl _)

theorem graph_append {n : Nat} (E F : List (WeightedEdge n)) (a b : Nat) :
    graph (E++F) a b = graph E a b + graph F a b := by
  induction E with
  | nil => simp [graph, edgeSum]
  | cons e E ih =>
    change _ + graph (E++F) a b = (_ + graph E a b) + graph F a b
    rw [ih]
    simp [Nat.add_assoc]

theorem row_value {n : Nat} (w : Nat → Nat → Nat) (v : Fin n)
    (k a b : Nat) (hk : k ≤ v.val) (lt : a < b) :
    graph (row w v k hk) a b = if b = v.val ∧ a < k then w a b else 0 := by
  induction k with
  | zero => simp [row, graph, edgeSum]
  | succ j ih =>
    change (arc j v.val (w j v.val) a b + arc v.val j (w j v.val) a b) +
      graph (row w v j (by omega)) a b = _
    rw [ih]
    have hjv : j ≠ v.val := by omega
    by_cases hv : b=v.val <;> by_cases hj : a=j <;> by_cases hj' : a<j <;>
      by_cases hx : a=v.val <;> by_cases hy : b=j <;>
      simp [arc, hv, hj, hj', hx, hy, hjv, Ne.symm hjv] <;> (first | omega | (split <;> omega))

theorem triangle_value (n : Nat) (w : Nat → Nat → Nat) (k a b : Nat) (hk : k ≤ n) (lt : a < b) :
    graph (triangle n w k hk) a b = if b < k then w a b else 0 := by
  induction k with
  | zero => simp [triangle, graph, edgeSum]
  | succ j ih =>
    simp only [triangle, graph_append, row_value _ _ _ _ _ _ lt, ih]
    by_cases hb : b=j <;> by_cases ha : a<j <;> by_cases hb' : b<j <;>
      simp [hb,ha,hb'] <;> (first | omega | (split <;> omega))

theorem edges_value (n : Nat) (w : Nat → Nat → Nat) (sym : ∀ i j, w i j = w j i)
    (i j : Nat) (hi : i<n) (hj : j<n) (ne : i≠j) :
    graph (edgesOf n w) i j = w i j := by
  by_cases h : i < j
  · simp [edgesOf, triangle_value _ _ _ _ _ _ h, hj]
  · have back : j < i := by omega
    rw [graph_symmetric, sym]
    simp [edgesOf, triangle_value _ _ _ _ _ _ back, hi]

theorem map_walk {V : Type} (label : Nat → V) (w : V → V → Int) (r : Nat → Nat → Int)
    (n : Nat) (matchCost : ∀ i<n, ∀ j<n, i≠j → r i j = w (label i) (label j))
    (ys : List Nat) (a z : Nat) (bounded : ∀ i ∈ a::ys, i<n) (hz : z<n)
    (distinct : (a::ys).Nodup) (lastFresh : z ∉ ys) (closed : ys=[] → a≠z) :
    PathSplice.walk r a ys z = PathSplice.walk w (label a) (ys.map label) (label z) := by
  induction ys generalizing a with
  | nil => exact matchCost a (bounded a (by simp)) z hz (closed rfl)
  | cons b ys ih =>
    have nd := List.nodup_cons.mp distinct
    have ab : a ≠ b := fun h => nd.1 (by simp [h])
    have bz : b ≠ z := fun h => lastFresh (by simp [h])
    have hh := ih b (fun i hi => bounded i (by simp [hi])) nd.2
      (fun hi => lastFresh (by simp [hi])) (fun _ => bz)
    simp only [PathSplice.walk, List.map_cons]
    rw [hh, matchCost a (bounded a (by simp)) b (bounded b (by simp)) ab]

theorem map_cycle {V : Type} (name : Nat → V) (w : V → V → Int) (r : Nat → Nat → Int)
    (n : Nat) (hn : 2 ≤ n) (matchCost : ∀ i<n, ∀ j<n, i≠j → r i j = w (name i) (name j))
    (L : List Nat) (tour : L.Perm (List.range n)) :
    PathSplice.cycleCost r L = PathSplice.cycleCost w (L.map name) := by
  have nd := tour.symm.nodup (List.nodup_range n)
  have size : L.length = n := by simpa using tour.length_eq
  have bound := fun i hi => List.mem_range.mp (tour.mem_iff.mp (show i ∈ L from hi))
  cases L with
  | nil => simp at size; omega
  | cons a L =>
    exact map_walk name w r n matchCost L a a bound (bound a (by simp)) nd
      (List.nodup_cons.mp nd).1 (fun eq => by subst L; simp at size; omega)

theorem nonnegative_walk (w : Nat → Nat → Nat) (a z : Nat) (xs : List Nat) :
    0 ≤ PathSplice.walk (fun i j => (w i j : Int)) a xs z := by
  induction xs generalizing a with
  | nil => change 0 ≤ (w a z : Int); omega
  | cons b xs ih => exact Int.add_nonneg (by omega : 0 ≤ (w a b : Int)) (ih b)

def natMatrix {V : Type} (name : Nat → V) (r : V → V → Int) (i j : Nat) :=
  (r (name i) (name j)).toNat

def edgeNumerator {V : Type} (n : Nat) (name : Nat → V) (r : V → V → Int) : Int :=
  (edgeSum (edgesOf n (natMatrix name r)) WeightedEdge.weight : Int)

-- Without division: score(lo)*(n−2) is at most the total unordered
-- residual edge weight over the actual depot and stops.
theorem rooted_minimum {V : Type} (r : V → V → Int) (sym : ∀ a b, r a b = r b a)
    (n : Nat) (hn : 4≤n) (depot : V) (stops : List V) (name : Nat → V)
    (names : ((List.range n).map name).Perm (depot::stops))
    (pos : ∀ i<n, ∀ j<n, i≠j → 0 ≤ r (name i) (name j))
    (d : Nat → Nat) (permutation : ((List.range n).map d).Perm (List.range n))
    (derange : ∀ x<n, x≠d x) (zero : ∀ x<n, r (name x) (name (d x))=0)
    (lo : Tour stops) (minimum : ∀ t : Tour stops, tourCost r depot lo ≤ tourCost r depot t) :
    ((n:Int)-2)*tourCost r depot lo ≤ edgeNumerator n name r := by
  let W := natMatrix name r
  let E := edgesOf n W
  have sw (i j : Nat) : W i j = W j i := congrArg Int.toNat (sym _ _)
  have agrees (i : Nat) (hi : i<n) (j : Nat) (hj : j<n) (ne : i≠j) :
      (graph E i j : Int) = r (name i) (name j) := by
    rw [edges_value n W sw i j hi hj ne]
    exact Int.toNat_of_nonneg (pos i hi j hj ne)
  have cheap (i : Nat) (hi : i<n) : graph E i (d i) = 0 := by
    have ti := List.mem_range.mp (permutation.mem_iff.mp (List.mem_map.mpr ⟨i,List.mem_range.mpr hi,rfl⟩))
    have h := agrees i hi (d i) ti (derange i hi)
    rw [zero i hi] at h
    omega
  let m := tourCost r depot lo
  have lower (L : List Nat) (p : L.Perm (List.range n)) :
      (m.toNat:Int) ≤ PathSplice.cycleCost (fun i j => (graph E i j:Int)) L := by
    obtain ⟨t,ct⟩ := TourBridge.root r depot stops (L.map name) ((p.map name).trans names)
    have hc := minimum t
    rw [ct, ← map_cycle name r _ n (by omega) agrees L p] at hc
    have zp : 0 ≤ PathSplice.cycleCost (fun i j => (graph E i j:Int)) L := by
      cases L with
      | nil => exact Int.le_refl 0
      | cons a L => exact nonnegative_walk (graph E) a a L
    change m ≤ _ at hc
    omega
  have result := CheapSplice.minimum_of_derangement n hn E d permutation derange cheap m.toNat lower
  have z : (0:Int) ≤ (n:Int)-2 := by omega
  have hleft : ((n:Int)-2)*m ≤ ((n:Int)-2)*(m.toNat:Int) :=
    Int.mul_le_mul_of_nonneg_left (by omega) z
  have transfer : ((n:Int)-2)*(m.toNat:Int) ≤ (edgeSum E WeightedEdge.weight:Int) := by
    have h := Int.ofNat_le.mpr result
    have sn : ((n-2:Nat):Int) = (n:Int)-2 := by omega
    simpa only [Int.natCast_mul, sn, Int.mul_comm] using h
  exact Int.le_trans hleft transfer

theorem integer_mean_premise (n : Nat) (m mu total : Int)
    (minimum : ((n:Int)-2)*m ≤ total) (mean : ((n:Int)-1)*mu = 2*total) :
    ((n:Int)-1)*(2*m-mu) ≤ 2*m := by
  have expanded : ((n:Int)-1)*(2*m-mu) = 2*(((n:Int)-2)*m) + 2*m - (n-1:Int)*mu := by
    simp [Int.mul_sub, Int.sub_mul, Int.mul_left_comm, Int.mul_assoc]
    omega
  rw [expanded, mean]
  omega

theorem nodup_images {V : Type} (name : Nat → V) (L : List Nat) (nd : (L.map name).Nodup)
    (i j : Nat) (hi : i ∈ L) (hj : j ∈ L) (eq : name i = name j) : i=j := by
  induction L with
  | nil => simp at hi
  | cons a L ih =>
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp nd
    rcases List.mem_cons.mp hi with hi|hi <;> rcases List.mem_cons.mp hj with hj|hj
    · exact hi.trans hj.symm
    · subst i; exact False.elim (fresh (List.mem_map.mpr ⟨j,hj,eq.symm⟩))
    · subst j; exact False.elim (fresh (List.mem_map.mpr ⟨i,hi,eq⟩))
    · exact ih tail hi hj

theorem residual_numerator {V : Type} (w : V → V → Int) (sym : ∀ a b, w a b = w b a)
    (u v : V → Int) (dual : ∀ a b, a≠b → u a+v b ≤ w a b)
    (n : Nat) (hn : 4≤n) (depot : V) (stops : List V) (name : Nat → V)
    (names : ((List.range n).map name).Perm (depot::stops)) (distinct : (depot::stops).Nodup)
    (d : Nat → Nat) (D : V → V) (permutation : ((List.range n).map d).Perm (List.range n))
    (represents : ∀ i<n, name (d i) = D (name i))
    (noFix : ∀ a ∈ depot::stops, a ≠ D a)
    (attains : AssignmentCenter.total (fun a => w a (D a)) (depot::stops) =
      AssignmentCenter.total u (depot::stops) + AssignmentCenter.total v (depot::stops))
    (lo : Tour stops)
    (minimum : ∀ t : Tour stops, tourCost (AssignmentCenter.residual w u v) depot lo ≤
      tourCost (AssignmentCenter.residual w u v) depot t) :
    ((n:Int)-2)*tourCost (AssignmentCenter.residual w u v) depot lo ≤
      edgeNumerator n name (AssignmentCenter.residual w u v) := by
  have sameMap : (List.range n).map (fun i => D (name i)) =
      (List.range n).map (fun i => name (d i)) := by
    apply List.map_congr_left
    intro i hi
    exact (represents i (List.mem_range.mp hi)).symm
  have boundPerm : ((depot::stops).map D).Perm (depot::stops) := by
    refine (names.symm.map D).trans ?_
    rw [List.map_map]
    change ((List.range n).map (fun i => D (name i))).Perm _
    rw [sameMap]
    simpa only [List.map_map, Function.comp_def] using (permutation.map name).trans names
  obtain ⟨feasible,zeros⟩ := AssignmentCenter.zero_derangement sym dual boundPerm noFix attains
  have mem (i : Nat) (hi : i<n) : name i ∈ depot::stops :=
    names.mem_iff.mp (List.mem_map.mpr ⟨i,List.mem_range.mpr hi,rfl⟩)
  have rs (a b : V) : AssignmentCenter.residual w u v a b = AssignmentCenter.residual w u v b a := by
    unfold AssignmentCenter.residual; rw [sym a b]; omega
  apply rooted_minimum _ rs n hn depot stops name names _ d permutation _ _ lo minimum
  · intro i hi j hj ne
    exact feasible _ _ (fun eq => ne (nodup_images name (List.range n) (names.symm.nodup distinct)
      i j (List.mem_range.mpr hi) (List.mem_range.mpr hj) eq))
  · intro i hi eq
    exact noFix _ (mem i hi) ((congrArg name eq).trans (represents i hi))
  · intro i hi
    rw [represents i hi]
    exact zeros _ (mem i hi)

/-- Numerator form of the exact hypothesis of FiniteGuarantee.finite77,
once the rational mean is jointly scaled to an integer. -/
theorem mean_from_residual {V : Type} (r : V → V → Int) (n : Nat)
    (depot : V) (stops : List V) (name : Nat → V) (lo : Tour stops)
    (mu : Int) (average : ((n:Int)-1)*mu = 2*edgeNumerator n name r)
    (num : ((n:Int)-2)*tourCost r depot lo ≤ edgeNumerator n name r)
    (size : n = stops.length+1) :
    (stops.length:Int)*(2*tourCost r depot lo-mu) ≤ 2*tourCost r depot lo := by
  have h := integer_mean_premise n _ mu _ num average
  have eq : (n:Int)-1 = (stops.length:Int) := by omega
  simpa only [eq] using h

theorem graph_diagonal {n : Nat} (es : List (WeightedEdge n)) (x : Nat) : graph es x x = 0 := by
  induction es with
  | nil => rfl
  | cons e tail ih =>
    have ne : e.u.val ≠ e.v.val := fun h => e.different (Fin.ext h)
    change (arc e.u e.v e.weight x x + arc e.v e.u e.weight x x) + graph tail x x = 0
    rw [ih]
    by_cases hu : x=e.u.val <;> by_cases hv : x=e.v.val <;>
      simp [arc,hu,hv,ne,Ne.symm ne] <;> omega

theorem edgeSum_congr {n : Nat} (es : List (WeightedEdge n)) (f g : WeightedEdge n → Nat)
    (eq : ∀ e, f e = g e) : edgeSum es f = edgeSum es g := by
  rw [show f=g from funext eq]

theorem directed_numerator (n : Nat) (es : List (WeightedEdge n)) (a b : Nat) (xs : List Nat)
    (indices : (a::b::xs).Perm (List.range n)) :
    PathSplice.directedPairs (fun i j => (graph es i j:Int)) a b xs =
      2*(edgeSum es WeightedEdge.weight:Int) := by
  let L := a::b::xs
  have diag := CheapSplice.directed_diag (fun i j => (graph es i j:Int)) a b xs
  have d0 : (fun i => (graph es i i:Int)) = fun _ => (0:Int) :=
    funext (fun i => by simp only [graph_diagonal, Int.natCast_zero])
  have zero (vs : List Nat) : PathSplice.total (fun _ => (0:Int)) vs = 0 := by
    induction vs <;> simp_all [PathSplice.total]
  rw [d0,zero,Int.add_zero,CheapSplice.grid_cast,CheapSplice.graph_grid] at diag
  have one (i : Fin n) : L.count i.val = 1 := by
    change (a::b::xs).count i.val = 1
    rw [indices.count_eq, CheapForest.range_count_at, if_pos i.isLt]
  have simpEdges := edgeSum_congr es (fun e => e.weight*(L.count e.u.val*L.count e.v.val))
    WeightedEdge.weight (fun e => by simp [one])
  change (↑(2 * edgeSum es (fun e => e.weight*(L.count e.u.val*L.count e.v.val))) : Int) = _ at diag
  rw [simpEdges] at diag
  simpa using diag.symm

/-- The actual finite mean numerator: the costs are computed on real city
labels in genuine Hamiltonian listings. The enumerated indexed orders run
once through every permutation of the nondepot cities. -/
theorem actual_mean_numerator {V : Type} (r : V → V → Int) (sym : ∀ a b, r a b=r b a)
    (n : Nat) (hn : 4≤n) (name : Nat → V) (a b : Nat) (xs : List Nat)
    (indices : (a::b::xs).Perm (List.range n))
    (pos : ∀ i<n, ∀ j<n, i≠j → 0 ≤ r (name i) (name j)) :
    ((n:Int)-1) * PathSplice.total (fun ys => PathSplice.cycleCost r ((a::ys).map name))
      (PathSplice.orders b xs) =
    ((PathSplice.orders b xs).length:Int) * (2*edgeNumerator n name r) := by
  let W := natMatrix name r
  let E := edgesOf n W
  let iw := fun i j => (graph E i j : Int)
  have sw (i j : Nat) : W i j = W j i := congrArg Int.toNat (sym _ _)
  have agrees (i : Nat) (hi : i<n) (j : Nat) (hj : j<n) (ne : i≠j) :
      iw i j = r (name i) (name j) := by
    change (graph (edgesOf n W) i j : Int) = _
    rw [edges_value n W sw i j hi hj ne]
    exact Int.toNat_of_nonneg (pos i hi j hj ne)
  have equal := PathSplice.total_congr_mem
    (fun ys => PathSplice.cycleCost r ((a::ys).map name))
    (fun ys => PathSplice.walk iw a ys a) (PathSplice.orders b xs)
    (fun ys hy => (map_cycle name r iw n (by omega) agrees (a::ys)
      (((PathSplice.order_perm hy).trans (List.perm_append_singleton b xs)).cons a |>.trans indices)).symm)
  have sz := indices.length_eq
  simp only [List.length_cons, List.length_range] at sz
  have nk : (n:Int)-1 = (xs.length:Int)+1 := by omega
  rw [equal,nk,PathSplice.directed_order_average]
  exact congrArg (fun z : Int => ((PathSplice.orders b xs).length:Int)*z)
    (directed_numerator n E a b xs indices)

/-- FiniteGuarantee's route-level mean inequality with the actual uniform
tour mean supplied by its defining identity. All scores can be jointly scaled
to integers. An optimal assignment and dual certify the centering. -/
theorem residual_mean {V : Type} (w : V → V → Int) (sym : ∀ a b, w a b = w b a)
    (u v : V → Int) (dual : ∀ a b, a≠b → u a+v b ≤ w a b)
    (n : Nat) (hn : 4≤n) (depot : V) (stops : List V) (name : Nat → V)
    (names : ((List.range n).map name).Perm (depot::stops)) (distinct : (depot::stops).Nodup)
    (d : Nat → Nat) (D : V → V) (permutation : ((List.range n).map d).Perm (List.range n))
    (represents : ∀ i<n, name (d i) = D (name i))
    (noFix : ∀ a ∈ depot::stops, a ≠ D a)
    (attains : AssignmentCenter.total (fun a => w a (D a)) (depot::stops) =
      AssignmentCenter.total u (depot::stops) + AssignmentCenter.total v (depot::stops))
    (lo : Tour stops)
    (minimum : ∀ t : Tour stops, tourCost (AssignmentCenter.residual w u v) depot lo ≤
      tourCost (AssignmentCenter.residual w u v) depot t)
    (a b : Nat) (xs : List Nat) (indices : (a::b::xs).Perm (List.range n))
    (mu : Int) (meanValue : ((PathSplice.orders b xs).length:Int)*mu =
      PathSplice.total (fun ys => PathSplice.cycleCost (AssignmentCenter.residual w u v)
        ((a::ys).map name)) (PathSplice.orders b xs)) :
    (stops.length:Int)*(2*tourCost (AssignmentCenter.residual w u v) depot lo-mu) ≤
      2*tourCost (AssignmentCenter.residual w u v) depot lo := by
  let r := AssignmentCenter.residual w u v
  have rs (i j : V) : r i j=r j i := by
    simp only [r,AssignmentCenter.residual]; rw [sym i j]; omega
  have pos (i : Nat) (hi : i<n) (j : Nat) (hj : j<n) (ne : i≠j) :
      0 ≤ r (name i) (name j) := by
    have nij : name i ≠ name j := fun eq => ne (nodup_images name (List.range n)
      (names.symm.nodup distinct) i j (List.mem_range.mpr hi) (List.mem_range.mpr hj) eq)
    have f := dual _ _ nij
    have g := dual _ _ (Ne.symm nij)
    rw [← sym (name i) (name j)] at g
    simp only [r,AssignmentCenter.residual]; omega
  have actual := actual_mean_numerator r rs n hn name a b xs indices pos
  change ((PathSplice.orders b xs).length:Int)*mu = PathSplice.total
    (fun ys => PathSplice.cycleCost r ((a::ys).map name)) (PathSplice.orders b xs) at meanValue
  rw [← meanValue, Int.mul_left_comm] at actual
  have cnt : ((PathSplice.orders b xs).length:Int) ≠ 0 := by
    have h := PathSplice.canonical_order b xs
    cases eq : PathSplice.orders b xs with
    | nil => rw [eq] at h; simp at h
    | cons head tail => simp only [List.length_cons]; omega
  have num := residual_numerator w sym u v dual n hn depot stops name names distinct d D
    permutation represents noFix attains lo minimum
  apply mean_from_residual r n depot stops name lo mu (Int.eq_of_mul_eq_mul_left cnt actual) num
  simpa using names.length_eq

end MeanBridge
