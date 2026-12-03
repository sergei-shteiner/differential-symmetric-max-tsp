import TransferQuerySlack
import OrdinaryKiteFree
import OrdinaryEulerianSwap

/-! Rounding five classes of paths and long cycles. Only the cheap cut on
each cyclic component is lost. No global forest condition is required by
the rounding algorithm. -/
namespace TransferCycleClasses
open OrdinaryColors OrdinaryKiteFree TourAlgorithm PathSplice
set_option maxHeartbeats 900000

structure Class where
  paths : Forest
  cycles : List (List Nat)
  deriving Inhabited

def vertices (c : Class) := cities c.paths ++ c.cycles.flatten
def edges (c : Class) := classEdges c.paths ++ c.cycles.flatMap circuit
def openClass (w : Weights) (c : Class) := c.paths ++ opened w c.cycles

private theorem component_budget (w : Weights) (nn : ∀ i j, 0 ≤ w i j) (k : Nat) (kp : 0 < k)
    (rs : List (List Nat)) (girth : ∀ r ∈ rs, k ≤ r.length) :
    (cities (opened w rs)).Perm rs.flatten ∧
    insides w (opened w rs) + loss w rs = coverValue w rs ∧
    (k:Int)*loss w rs ≤ coverValue w rs := by
  induction rs with
  | nil => simp [opened,cities,insides,loss,coverValue,total]
  | cons r rs ih =>
    have len := girth r (by simp)
    have ne : r ≠ [] := by intro nil; simp [nil] at len; omega
    obtain ⟨perm,eq,avg⟩ := choose_spec w r ne
    obtain ⟨rest,pay,budget⟩ := ih (fun s hs => girth s (by simp [hs]))
    have pk : (k:Int)*price w (chooseCut w r) ≤ (r.length:Int)*price w (chooseCut w r) :=
      mul_le_mul_of_nonneg_right (by omega) (nn _ _)
    refine ⟨perm.append rest,?_,?_⟩
    · change inside w (chooseCut w r) + insides w (opened w rs) +
        (price w (chooseCut w r)+loss w rs) = cycleCost w r + coverValue w rs
      omega
    · change (k:Int)*(price w (chooseCut w r)+loss w rs) ≤ cycleCost w r + coverValue w rs
      rw [mul_add]; omega

theorem inside_append (w : Weights) (f g : Forest) :
    insides w (f++g)=insides w f + insides w g := by
  induction f with
  | nil => simp [insides]
  | cons p ps ih =>
    change inside w p + insides w (ps++g) = (inside w p + insides w ps) + insides w g
    rw [ih,add_assoc]

private theorem edge_nonneg (w : Weights) (nn : ∀ i j, 0 ≤ w i j) (es : List Edge) :
    0 ≤ edgeWeight w es := by
  induction es with
  | nil => exact le_rfl
  | cons e es ih => exact add_nonneg (nn e.1 e.2) ih

private theorem rounded (w : Weights) (sym : ∀ i j, w i j=w j i) (nn : ∀ i j, 0≤w i j)
    (k : Nat) (kp : 0 < k) (c : Class) (girth : ∀ r ∈ c.cycles, k ≤ r.length) :
    (cities (openClass w c)).Perm (vertices c) ∧
      ((k:Int)-1)*edgeWeight w (edges c) ≤ (k:Int)*cycleCost w (cities (openClass w c)) := by
  obtain ⟨perm,eq,budget⟩ := component_budget w nn k kp c.cycles girth
  have score := OrdinaryColors.completion w nn (openClass w c)
  have sides := OrdinaryColors.forest_score w sym c.paths
  have cycles := OrdinaryEulerianSwap.score_cycles w sym c.cycles
  have pos := edge_nonneg w nn (classEdges c.paths)
  have bag : edgeWeight w (edges c) = edgeWeight w (classEdges c.paths) + coverValue w c.cycles := by
    change edgeWeight w (_ ++ _) = _
    rw [show ∀ x y, edgeWeight w (x++y) = edgeWeight w x + edgeWeight w y from total_append _,cycles]
  constructor
  · simpa only [cities,openClass,vertices,List.flatMap_append] using perm.append_left (cities c.paths)
  · rw [bag]
    rw [openClass,inside_append,←sides] at score
    have pay := mul_le_mul_of_nonneg_left score (Int.natCast_nonneg k)
    have equiv := congrArg (fun x : Int => (k:Int)*x) eq
    unfold openClass
    dsimp only at equiv
    nlinarith only [budget,pay,equiv,pos]

def answer (w : Weights) (vs : List Nat) (cs : List Class) := finish w vs (cs.map (openClass w))

/-- If five spanning classes cover edge weight at least 4H and their cycles
have length ≥ k, opening them gives at least (4/5)(1-1/k) times H. -/
theorem long_cycles (w : Weights) (sym : ∀ i j,w i j=w j i) (nn : ∀ i j,0≤w i j)
    (vs : List Nat) (cs : List Class) (k : Nat) (kp : 0 < k) (H : Int)
    (five : cs.length=5) (span : ∀ c ∈ cs, (vertices c).Perm vs)
    (girth : ∀ c ∈ cs, ∀ r ∈ c.cycles, k ≤ r.length)
    (weight : 4*H ≤ edgeWeight w (cs.flatMap edges)) :
    (answer w vs cs).Perm vs ∧ 4*((k:Int)-1)*H ≤ 5*(k:Int)*cycleCost w (answer w vs cs) := by
  have each (c) (hc : c ∈ cs) := rounded w sym nn k kp c (girth c hc)
  let A := cycleCost w (answer w vs cs)
  have cap (c) (hc : c ∈ cs) : ((k:Int)-1)*edgeWeight w (edges c) ≤ (k:Int)*A := by
    apply (each c hc).2.trans
    apply mul_le_mul_of_nonneg_left _ (Int.natCast_nonneg k)
    exact (best_spec _ vs _).2 _ (List.mem_cons_of_mem _ (List.mem_map.mpr
      ⟨_,List.mem_map.mpr ⟨c,hc,rfl⟩,rfl⟩))
  have sum := total_bound (fun c => ((k:Int)-1)*edgeWeight w (edges c)) cs ((k:Int)*A) cap
  have linear (s : List Class) : total (fun c => ((k:Int)-1)*edgeWeight w (edges c)) s =
      ((k:Int)-1)*edgeWeight w (s.flatMap edges) := by
    induction s with
    | nil => simp [total,edgeWeight]
    | cons c s ih =>
      change _ + total _ s = _ * edgeWeight w (edges c ++ _)
      rw [ih,show ∀ x y, edgeWeight w (x++y) = edgeWeight w x + edgeWeight w y from total_append _,mul_add]
      rfl
  rw [linear,five] at sum
  have hf := mul_le_mul_of_nonneg_left weight (show 0 ≤ (k:Int)-1 by omega)
  refine ⟨finish_tour w vs _ ?_,?_⟩
  · intro f mem
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp mem
    exact (each c hc).1.trans (span c hc)
  · change 4*((k:Int)-1)*H ≤ 5*(k:Int)*A
    push_cast at sum
    nlinarith only [hf,sum]

/-- At fixed differential target a/b, girth 8b suffices. Forests have no
cyclic components and satisfy the girth requirement for every b. -/
theorem query_price (a b : Nat) (strict : 5*a < 4*b) (w : Weights)
    (sym : ∀ i j,w i j=w j i) (nn : ∀ i j,0≤w i j) (vs : List Nat) (cs : List Class)
    (H : Int) (positive : 0 ≤ H) (five : cs.length=5)
    (span : ∀ c ∈ cs, (vertices c).Perm vs)
    (girth : ∀ c ∈ cs, ∀ r ∈ c.cycles, 8*b ≤ r.length)
    (weight : 4*H ≤ edgeWeight w (cs.flatMap edges)) :
    (answer w vs cs).Perm vs ∧
      (10*(a:Int)+1)*H ≤ 10*(b:Int)*cycleCost w (answer w vs cs) := by
  obtain ⟨spanT,score⟩ := long_cycles w sym nn vs cs (8*b) (by omega) H five span girth weight
  have gap := mul_le_mul_of_nonneg_right (show 10*(a:Int)+1 ≤ 8*(b:Int)-1 by omega) positive
  push_cast at score
  exact ⟨spanT,by nlinarith only [gap,score]⟩

end TransferCycleClasses
#print axioms TransferCycleClasses.long_cycles
#print axioms TransferCycleClasses.query_price
