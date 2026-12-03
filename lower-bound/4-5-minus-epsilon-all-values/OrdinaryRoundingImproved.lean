import OrdinaryEulerianSwap
import OrdinaryCoverTour
import OrdinaryMixedPipeline

/-! Bounded branching on a short cycle with a positive opening cost.
Zeroing an edge outside a comparator tour preserves its full price.
The search tries at most four alternatives at each internal node. -/
namespace OrdinaryRoundingImproved
open TourAlgorithm PathSplice OrdinaryColors OrdinaryKiteFree
set_option maxHeartbeats 1100000

abbrev Symmetric (w : Weights) := ∀ i j, w i j = w j i
abbrev Nonnegative (w : Weights) := ∀ i j, 0 ≤ w i j

def remove (w : Weights) (e : Edge) : Weights := fun i j => if edge i j=e then 0 else w i j

private theorem comm (i j : Nat) : edge i j=edge j i := by simp [edge,Nat.min_comm,Nat.max_comm]

theorem remove_sym (w : Weights) (sym : Symmetric w) (e : Edge) : Symmetric (remove w e) := by
  intro i j; simp only [remove,comm i j,sym i j]

theorem remove_nn (w : Weights) (nn : Nonnegative w) (e : Edge) : Nonnegative (remove w e) := by
  intro i j; unfold remove; split <;> first | exact nn .. | exact le_rfl

private theorem remove_le (w : Weights) (nn : Nonnegative w) (e : Edge) (t : List Nat) :
    cycleCost (remove w e) t ≤ cycleCost w t := by
  have point (i j) : remove w e i j ≤ w i j := by unfold remove; split <;> first | exact nn .. | exact le_rfl
  have path (i j : Nat) (xs : List Nat) : walk (remove w e) i xs j ≤ walk w i xs j := by
    induction xs generalizing i with
    | nil => exact point ..
    | cons h xs ih => exact add_le_add (point ..) (ih _)
  cases t with | nil => rfl | cons i xs => exact path i i xs

theorem remove_unused (w : Weights) (e : Edge) (t : List Nat) (free : e∉circuit t) :
    cycleCost (remove w e) t = cycleCost w t := by
  have path (i j : Nat) (xs : List Nat) (away : e∉walkEdges i xs j) :
      walk (remove w e) i xs j=walk w i xs j := by
    induction xs generalizing i with
    | nil => simp only [walkEdges,List.mem_singleton] at away; simp [walk,remove,Ne.symm away]
    | cons h xs ih =>
      have ab : edge i h ≠ e := fun eq => away (List.mem_cons.mpr (Or.inl eq.symm))
      rw [walk,walk,ih h (fun hm => away (List.mem_cons_of_mem _ hm))]
      simp [remove,ab]
  cases t with | nil => rfl | cons a xs => exact path a a xs free

private theorem cut_price_le (w : Weights) (c : List Nat) (p : Path Nat) (mem : p∈cuts c) :
    price w (chooseCut w c) ≤ price w p := by
  unfold chooseCut
  cases h : cuts c with
  | nil => simp [h] at mem
  | cons a rs =>
    rw [h] at mem
    have := (best_spec (fun t => -price w t) a rs).2 p mem
    simp only [selectBest]
    omega

private theorem short_prices (w : Weights) (sym : Symmetric w) (c : List Nat)
    (lo : 3≤c.length) (hi : c.length≤4) :
    (cuts c).map (price w) = (circuit c).map (fun e => w e.1 e.2) := by
  rcases c with _|⟨a,_|⟨b,_|⟨d,_|⟨f,_|⟨g,rest⟩⟩⟩⟩⟩ <;> simp only [List.length_cons,List.length_nil] at lo hi <;> try omega
  · change [w a b,w b d,w d a]=[w (edge a b).1 (edge a b).2,w (edge b d).1 (edge b d).2,w (edge d a).1 (edge d a).2]
    simp [edge_score w sym]
  · change [w a b,w b d,w d f,w f a]=[w (edge a b).1 (edge a b).2,w (edge b d).1 (edge b d).2,w (edge d f).1 (edge d f).2,w (edge f a).1 (edge f a).2]
    simp [edge_score w sym]

private def dangerous (w : Weights) (c : List Nat) : Bool := decide (c.length≤4 ∧ 0<price w (chooseCut w c))

private theorem all_positive (w : Weights) (sym : Symmetric w) (c : List Nat) (lo : 3≤c.length)
    (yes : dangerous w c) (e : Edge) (mem : e∈circuit c) : 0 < w e.1 e.2 := by
  obtain ⟨len,pos⟩ := of_decide_eq_true yes
  have h : w e.1 e.2 ∈ (cuts c).map (price w) := (short_prices w sym c lo len) ▸ List.mem_map.mpr ⟨e,mem,rfl⟩
  obtain ⟨p,hp,equal⟩ := List.mem_map.mp h
  exact equal ▸ pos.trans_le (cut_price_le w c p hp)

private theorem opens (w : Weights) (nn : Nonnegative w) (cs : List (List Nat)) (lo : ∀ c∈cs,3≤c.length)
    (good : cs.find? (dangerous w)=none) : 5*loss w cs ≤ coverValue w cs := by
  have no := List.find?_eq_none.mp good
  clear good
  induction cs with
  | nil => exact le_rfl
  | cons c cs ih =>
    have len := lo c (by simp)
    have ne : c≠[] := by rintro rfl; simp at len
    obtain ⟨_,_,avg⟩ := choose_spec w c ne
    have pos : 0 ≤ price w (chooseCut w c) := nn _ _
    have nohead := no c (by simp)
    have head : 5*price w (chooseCut w c) ≤ cycleCost w c := by
      by_cases lg : 5≤c.length
      · exact (mul_le_mul_of_nonneg_right (by exact_mod_cast lg : (5:Int)≤c.length) pos).trans avg
      · have hp : price w (chooseCut w c)=0 := by
          simp [dangerous,show c.length≤4 by omega] at nohead; omega
        rw [hp] at avg ⊢; simpa using avg
    have tail := ih (fun q hq => lo q (by simp [hq])) (fun q hq => no q (by simp [hq]))
    change 5*(price w (chooseCut w c) + loss w cs) ≤ cycleCost w c + coverValue w cs
    omega

abbrev Oracle := Weights → List (List Nat)
def Correct (vs : List Nat) (get : Oracle) := ∀ w, Symmetric w → Nonnegative w → MaximumCover w vs (get w)

/-- At depth zero the raw rounded tour is returned. Internal nodes also
retain this candidate, scoring each child's answer with the parent's weights. -/
def search (get : Oracle) : Nat → Weights → List Nat
  | 0,w => tour w (get w)
  | k+1,w =>
    let rows := get w
    let base := tour w rows
    match rows.find? (dangerous w) with
    | none => base
    | some row => best (cycleCost w) base ((circuit row).map fun e => search get k (remove w e))

theorem spans (vs : List Nat) (get : Oracle) (ok : Correct vs get) (k : Nat) (w : Weights)
    (sym : Symmetric w) (nn : Nonnegative w) : (search get k w).Perm vs := by
  have base (w : Weights) (sym : Symmetric w) (nn : Nonnegative w) : (tour w (get w)).Perm vs :=
    (forest_spec w _ (by intro c hc emp; have := (ok w sym nn).2.1 c hc; simp [emp] at this)).1.trans (ok w sym nn).1
  induction k generalizing w with
  | zero => exact base w sym nn
  | succ k ih =>
    simp only [search]; split
    · exact base w sym nn
    · rename_i row _
      rcases List.mem_cons.mp (best_spec (cycleCost w) (tour w (get w)) ((circuit row).map fun e => search get k (remove w e))).1 with h|h
      · rw [h]; exact base w sym nn
      · obtain ⟨e,_,h⟩ := List.mem_map.mp h
        rw [←h]; exact ih _ (remove_sym w sym e) (remove_nn w nn e)

/-- An edge transversal is disjoint from the comparator tour and meets
every strictly positive triangle or square on these cities. The algorithm
does not receive this transversal or the comparator. -/
def Hits (vs : List Nat) (w : Weights) (es : List Edge) := ∀ c : List Nat,
  c ⊆ vs → c.Nodup → 3≤c.length → c.length≤4 → (∀ e∈circuit c, 0 < w e.1 e.2) →
  ∃ e∈circuit c, e∈es

private theorem ordered (c : List Nat) (e : Edge) (he : e∈circuit c) : edge e.1 e.2=e := by
  have walkOrd (a z : Nat) (xs : List Nat) (e : Edge) (he : e∈walkEdges a xs z) : e.1≤e.2 := by
    induction xs generalizing a with
    | nil => obtain rfl := List.mem_singleton.mp he; exact (min_le_left ..).trans (le_max_left ..)
    | cons x xs ih =>
      rcases List.mem_cons.mp he with rfl|hs
      · exact (min_le_left ..).trans (le_max_left ..)
      · exact ih x hs
  have le : e.1≤e.2 := by cases c with | nil => contradiction | cons a xs => exact walkOrd a a xs e he
  simp [edge,Nat.min_eq_left le,Nat.max_eq_right le]

private theorem erases (vs : List Nat) (w : Weights) (es : List Edge) (e : Edge) (h : Hits vs w es) :
    Hits vs (remove w e) (es.erase e) := by
  intro c sub nd lo hi pos
  have less (x) (hx : x∈circuit c) : x≠e ∧ 0<w x.1 x.2 := by
    have p := pos x hx
    rw [remove,ordered c x hx] at p
    split at p <;> simp_all
  obtain ⟨q,hq,p⟩ := h c sub nd lo hi (fun x hx => (less x hx).2)
  exact ⟨q,hq,(List.mem_erase_of_ne (less q hq).1).mpr p⟩

theorem bounded (vs : List Nat) (nd : vs.Nodup) (lt : 5≤vs.length) (get : Oracle)
    (ok : Correct vs get) (k : Nat) (w : Weights) (sym : Symmetric w) (nn : Nonnegative w)
    (t : Tour vs) (es : List Edge) (size : es.length≤k) (hits : Hits vs w es)
    (free : ∀ e∈es, e∉circuit t.val) :
    4*cycleCost w t.val ≤ 5*cycleCost w (search get k w) := by
  induction k generalizing w es with
  | zero =>
    have empty : es=[] := List.length_eq_zero.mp (by omega)
    have clearRows : (get w).find? (dangerous w)=none := by
      apply List.find?_eq_none.mpr
      intro c hc danger
      have mx := ok w sym nn
      have sub (v) (hv : v∈c) : v∈vs := mx.1.mem_iff.mp (List.mem_flatten.mpr ⟨c,hc,hv⟩)
      obtain ⟨e,_,he⟩ := hits c sub ((List.nodup_flatten.mp (mx.1.nodup_iff.mpr nd)).1 c hc)
        (mx.2.1 c hc) (of_decide_eq_true danger).1 (all_positive w sym c (mx.2.1 c hc) danger)
      simp [empty] at he
    have mx := ok w sym nn
    have f := four_fifths_of_small_loss w vs (get w) nn mx.1 (by
      intro c hc emp; have := mx.2.1 c hc; simp [emp] at this)
      (upper_bound w vs (get w) (by omega) mx) (opens w nn (get w) mx.2.1 clearRows)
    exact (mul_le_mul_of_nonneg_left (exact_max w vs t) (by decide : (0:Int)≤4)).trans f.2
  | succ k ih =>
    cases h : (get w).find? (dangerous w) with
    | none =>
      have mx := ok w sym nn
      have f := four_fifths_of_small_loss w vs (get w) nn mx.1 (by
        intro c hc emp; have := mx.2.1 c hc; simp [emp] at this)
        (upper_bound w vs (get w) (by omega) mx) (opens w nn (get w) mx.2.1 h)
      simpa only [search,h] using (mul_le_mul_of_nonneg_left (exact_max w vs t) (by decide : (0:Int)≤4)).trans f.2
    | some c =>
      have mx := ok w sym nn
      have hc := List.mem_of_find?_eq_some h
      have danger := List.find?_some h
      have sub (v) (hv : v∈c) : v∈vs := mx.1.mem_iff.mp (List.mem_flatten.mpr ⟨c,hc,hv⟩)
      obtain ⟨e,he,hin⟩ := hits c sub ((List.nodup_flatten.mp (mx.1.nodup_iff.mpr nd)).1 c hc)
        (mx.2.1 c hc) (of_decide_eq_true danger).1 (all_positive w sym c (mx.2.1 c hc) danger)
      have small : (es.erase e).length≤k := by have := List.length_erase_of_mem hin; omega
      have step := ih (remove w e) (remove_sym w sym e) (remove_nn w nn e) (es.erase e)
        small (erases vs w es e hits) (fun u hu => free u (List.mem_of_mem_erase hu))
      rw [remove_unused w e t.val (free e hin)] at step
      have keep := remove_le w nn e (search get k (remove w e))
      have pick := (best_spec (cycleCost w) (tour w (get w)) ((circuit c).map fun x => search get k (remove w x))).2
        _ (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨e,he,rfl⟩))
      simp only [search,h]; omega

open OrdinaryCoverTour OrdinaryCoverGadgets

/-- A longer Hamiltonian cycle must leave an edge of every short cycle
unused, including cycles encountered in weight queries after branching. -/
theorem omits (t c : List Nat) (nd : t.Nodup) (lt : 5≤t.length) (sub : c⊆t)
    (simple : c.Nodup) (lo : 3≤c.length) (hi : c.length≤4) :
    ∃ e∈circuit c, e∉circuit t := by
  by_contra! h
  have asUsed (a b : Nat) (edgeIn : edge a b ∈ circuit c) : used t a b := by
    apply (used_iff ..).mpr
    have := h _ edgeIn
    cases t <;> exact this
  rcases c with _|⟨a,_|⟨b,_|⟨d,_|⟨f,_|⟨g,rest⟩⟩⟩⟩⟩ <;> simp only [List.length_cons,List.length_nil] at lo hi <;> try omega
  · have ab := asUsed a b (by simp [circuit,walkEdges])
    have ad := asUsed a d (by simp [circuit,walkEdges,comm a d])
    have bd := asUsed b d (by simp [circuit,walkEdges])
    have lin := (triangle_linear t nd (by omega) a b d).2
    rw [triangleSelection,ab,ad,bd] at lin
    contradiction
  · have ab := asUsed a b (by simp [circuit,walkEdges])
    have bd := asUsed b d (by simp [circuit,walkEdges])
    have df := asUsed d f (by simp [circuit,walkEdges])
    have fa := asUsed f a (by simp [circuit,walkEdges])
    have lin := (square_linear t nd (by omega) a b d f sub simple).2
    rw [squareSelection,ab,bd,df,fa] at lin
    have bad (i j : Bool) : linear .square (squareMask true true true true i j) = false := by cases i <;> cases j <;> decide
    rw [bad] at lin; contradiction

theorem city_support (vs c : List Nat) (h : c⊆vs) (e : Edge) (he : e∈circuit c) :
    e.1∈vs ∧ e.2∈vs := by
  have walkCase (a z : Nat) (xs : List Nat) (hx : xs⊆vs) (ha : a∈vs) (hz : z∈vs) (mem : e∈walkEdges a xs z) :
      e.1∈vs ∧ e.2∈vs := by
    have prop (i j : Nat) (hi : i∈vs) (hj : j∈vs) : (edge i j).1∈vs ∧ (edge i j).2∈vs := by
      by_cases le : i≤j
      · simp [edge,Nat.min_eq_left le,Nat.max_eq_right le,hi,hj]
      · have ge : j ≤ i := by omega
        simp [edge,Nat.min_eq_right ge,Nat.max_eq_left ge,hi,hj]
    induction xs generalizing a with
    | nil => obtain rfl := List.mem_singleton.mp mem; exact prop a z ha hz
    | cons b xs ih =>
      have hb := hx (List.mem_cons_self ..)
      rcases List.mem_cons.mp mem with rfl|hs
      · exact prop a b ha hb
      · exact ih b (fun _ hl => hx (List.mem_cons_of_mem _ hl)) hb hs
  cases c with
  | nil => contradiction
  | cons a xs => exact walkCase a a xs (fun _ hi => h (List.mem_cons_of_mem _ hi)) (h (by simp)) (h (by simp)) he

/-- Only positive edges outside the comparator can be used as deletion
witnesses. Counting each unordered edge once gives an a priori depth. -/
def spare (vs t : List Nat) (w : Weights) := (vs.product vs).filter fun e =>
  decide (e.1<e.2 ∧ 0<w e.1 e.2 ∧ e∉circuit t)

private theorem spare_hits (vs : List Nat) (nd : vs.Nodup) (lt : 5≤vs.length) (w : Weights) (t : Tour vs) :
    Hits vs w (spare vs t.val w) := by
  intro c sub simple lo hi pos
  obtain ⟨e,he,away⟩ := omits t.val c (t.property.nodup_iff.mpr nd) (by rwa [t.property.length_eq])
    (fun _ hv => t.property.mem_iff.mpr (sub hv)) simple lo hi
  have both := city_support vs c sub e he
  have ord := ordered c e he
  have strict : e.1<e.2 := by
    have ineg (x y : Nat) (ne : x≠y) : (edge x y).1<(edge x y).2 := by
      unfold edge; simp only; omega
    rcases c with _|⟨a,_|⟨b,_|⟨d,_|⟨f,_|⟨g,rest⟩⟩⟩⟩⟩ <;> simp only [List.length_cons,List.length_nil] at lo hi <;> try omega
    all_goals
      simp only [List.nodup_cons,List.mem_cons,List.mem_singleton,List.not_mem_nil,not_false_eq_true,
        and_true,not_or] at simple
      simp only [circuit,walkEdges,List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at he
      first | (rcases he with rfl|rfl|rfl <;> apply ineg <;> omega) | (rcases he with rfl|rfl|rfl|rfl <;> apply ineg <;> omega)
  exact ⟨e,he,List.mem_filter.mpr ⟨List.mem_product.mpr both,decide_eq_true ⟨strict,pos e he,away⟩⟩⟩

/-- It suffices to bound the number of positive edges outside some
optimal tour. In particular unbounded depth gives a guarantee on all inputs. -/
theorem positive_surplus (vs : List Nat) (nd : vs.Nodup) (lt : 5≤vs.length) (get : Oracle)
    (ok : Correct vs get) (k : Nat) (w : Weights) (sym : Symmetric w) (nn : Nonnegative w)
    (t : Tour vs) (size : (spare vs t.val w).length≤k) :
    4*cycleCost w t.val ≤ 5*cycleCost w (search get k w) :=
  bounded vs nd lt get ok k w sym nn t _ size (spare_hits vs nd lt w t)
    (fun _ h => (of_decide_eq_true (List.mem_filter.mp h).2).2.2)

private def peak : List Int → Int
  | [] => 0
  | z::zs => max z (peak zs)

private theorem le_peak (x : Int) (xs : List Int) (mem : x∈xs) : x≤peak xs := by
  induction xs with
  | nil => contradiction
  | cons z zs ih =>
    rcases List.mem_cons.mp mem with rfl|hs
    · exact le_max_left ..
    · exact (ih hs).trans (le_max_right ..)

/-- An independent price certificate from the truncated search tree. A
short cycle cannot be wholly contained in any Hamiltonian tour, so the
maximum of the child caps is valid already at fixed bounded depth. -/
def cap (get : Oracle) : Nat → Weights → Int
  | 0,w => coverValue w (get w)
  | k+1,w =>
    let rows := get w
    let upper := coverValue w rows
    match rows.find? (dangerous w) with
    | none => upper
    | some row => min upper (peak ((circuit row).map fun e => cap get k (remove w e)))

theorem cap_valid (vs : List Nat) (nd : vs.Nodup) (lt : 5≤vs.length) (get : Oracle)
    (ok : Correct vs get) (k : Nat) (w : Weights) (sym : Symmetric w) (nn : Nonnegative w)
    (t : Tour vs) : cycleCost w t.val ≤ cap get k w := by
  induction k generalizing w with
  | zero => exact (exact_max w vs t).trans (upper_bound w vs _ (by omega) (ok w sym nn))
  | succ k ih =>
    have mx := ok w sym nn
    have orig := (exact_max w vs t).trans (upper_bound w vs _ (by omega) mx)
    simp only [cap]; split
    · exact orig
    · rename_i c found
      have hc := List.mem_of_find?_eq_some found
      obtain ⟨e,he,unused⟩ := omits t.val c (t.property.nodup_iff.mpr nd) (by rwa [t.property.length_eq])
        (fun v hv => t.property.mem_iff.mpr (mx.1.mem_iff.mp (List.mem_flatten.mpr ⟨c,hc,hv⟩)))
        ((List.nodup_flatten.mp (mx.1.nodup_iff.mpr nd)).1 c hc)
        (mx.2.1 c hc) (show c.length≤4 ∧ 0<price w (chooseCut w c) from of_decide_eq_true (show dangerous w c=true from List.find?_some found)).1
      have child := ih (remove w e) (remove_sym w sym e) (remove_nn w nn e)
      rw [remove_unused w e t.val unused] at child
      exact le_min orig (child.trans (le_peak _ _ (List.mem_map.mpr ⟨e,he,rfl⟩)))

/-- Number of cover optimizations in either the search or the cap calculation.
A joint evaluation can reuse the same cover at each node. -/
def calls (get : Oracle) : Nat → Weights → Nat
  | 0,_ => 1
  | k+1,w => match (get w).find? (dangerous w) with
    | none => 1
    | some row => 1 + ((circuit row).map fun e => calls get k (remove w e)).sum

def nodeLimit : Nat → Nat
  | 0 => 1
  | k+1 => 1 + 4*nodeLimit k

theorem call_bound (get : Oracle) (k : Nat) (w : Weights) : calls get k w ≤ nodeLimit k := by
  induction k generalizing w with
  | zero => rfl
  | succ k ih =>
    simp only [calls,nodeLimit]; split
    · omega
    · rename_i c found
      have short := (show c.length≤4 ∧ 0<price w (chooseCut w c) from of_decide_eq_true (show dangerous w c=true from List.find?_some found)).1
      have count : (circuit c).length=c.length := by simpa using OrdinaryColors.cover_length [c]
      have sums (es : List Edge) : (es.map fun e => calls get k (remove w e)).sum ≤ es.length*nodeLimit k := by
        induction es with
        | nil => simp
        | cons e es h =>
          simpa only [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul,Nat.add_comm] using add_le_add (ih (remove w e)) h
      have upper := Nat.mul_le_mul_right (nodeLimit k) (count ▸ short : (circuit c).length≤4)
      exact Nat.add_le_add_left ((sums _).trans upper) 1

open OrdinaryFactor OrdinaryInitialOptimization OrdinaryInitialPipeline OrdinaryMixedPipeline

def fromInitial (initial : InitialSolver) (n : Nat) (large : 5≤n) (even : n%2=0) : Oracle :=
  fun w => cs (initial n large even w)

theorem fromInitial_correct (initial : InitialSolver) (n : Nat)
    (large : 5≤n) (even : n%2=0)
    (correct : ∀ w, Symmetric w → Nonnegative w → OptimalFirst w (initial n large even w).1) : Correct (List.range n) (fromInitial initial n large even) := by
  intro w sym nn
  let p := initial n large even w
  have proj := projected_cover p.1
  refine ⟨proj.2.1,proj.2.2,?_⟩
  intro ds pd sz
  rw [OrdinaryEulerianSwap.score_cycles w sym,OrdinaryEulerianSwap.score_cycles w sym]
  have same := total_perm (fun e : Edge => w e.1 e.2) proj.1
  change edgeWeight w ((cs p).flatMap circuit) = edgeWeight w (edgeList (chosen p.1)) at same
  change _ ≤ edgeWeight w ((cs p).flatMap circuit)
  rw [same]
  exact cover_max w p.1 (correct w sym nn) ds pd sz

end OrdinaryRoundingImproved
#print axioms OrdinaryRoundingImproved.spans
#print axioms OrdinaryRoundingImproved.bounded
#print axioms OrdinaryRoundingImproved.omits
#print axioms OrdinaryRoundingImproved.positive_surplus
#print axioms OrdinaryRoundingImproved.cap_valid
#print axioms OrdinaryRoundingImproved.call_bound
#print axioms OrdinaryRoundingImproved.fromInitial_correct
