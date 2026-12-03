import OrdinaryDegreeTwoDecode
import OrdinaryTransferFactors

/-! Completing a simple partial degree-two factor of a complete graph. Close
the paths together if they contain at least three cities. For one or two
leftover cities, open one cycle at the cheapest edge of all cycles and splice
its path into theirs. -/
namespace OrdinaryFactorCompletion
open OrdinaryFactor OrdinaryDual OrdinaryInitialOptimization OrdinaryDegreeTwoDecode
open TourAlgorithm PathSplice OrdinaryColors TransferCycleClasses
open OrdinaryKiteFree (chooseCut choose_spec coverValue)
open private incidence realizes_degree label_inj from OrdinaryInitialOptimizationFactor
open private edge_nonneg from TransferCycleClasses

private def cutCost (w : Weights) (r : List Nat) := OrdinaryKiteFree.price w (chooseCut w r)

private def least (w : Weights) (rs : List (List Nat)) :=
  selectBest (fun r => -cutCost w r) [] rs

private theorem least_spec (w : Weights) (rs : List (List Nat)) (ne : rs≠[]) :
    least w rs ∈ rs ∧ ∀ r∈rs, cutCost w (least w rs) ≤ cutCost w r := by
  cases rs with
  | nil => exact False.elim (ne rfl)
  | cons r rs =>
    let score := fun r => -cutCost w r
    have H := best_spec score r rs
    exact ⟨H.1,fun t ht => by have h := H.2 t ht; change -cutCost w t ≤ -cutCost w (least w (r::rs)) at h; omega⟩

private theorem cut_budget (w : Weights) (rs : List (List Nat)) (long : ∀r∈rs,3≤r.length)
    (v : Int) (lower : ∀r∈rs,v≤cutCost w r) : (rs.flatten.length:Int)*v ≤ coverValue w rs := by
  induction rs with
  | nil => simp [coverValue,total]
  | cons r rs ih =>
    have len := long r (by simp)
    have head := (choose_spec w r (by rintro rfl; simp at len)).2.2
    have a := mul_le_mul_of_nonneg_left (lower r (by simp)) (show (0:Int)≤r.length by positivity)
    change (r.length:Int)*cutCost w r ≤ cycleCost w r at head
    have b := ih (fun t ht => long t (by simp [ht])) (fun t ht => lower t (by simp [ht]))
    simp only [List.flatten_cons,List.length_append,Nat.cast_add,add_mul]
    change _ ≤ cycleCost w r + coverValue w rs
    omega

private def join (w : Weights) (c : Class) (r : List Nat) :=
  cities (c.paths ++ [chooseCut w r]) :: @List.erase (List Nat) instBEqOfDecidableEq c.cycles r

def completeRows (w : Weights) (c : Class) : List (List Nat) :=
  if (cities c.paths).isEmpty then c.cycles
  else if 3 ≤ (cities c.paths).length then cities c.paths :: c.cycles
  else join w c (least w c.cycles)

private theorem class_score (w : Weights) (sym : ∀ i j,w i j=w j i) (c : Class) :
    edgeWeight w (edges c) = insides w c.paths + coverValue w c.cycles := by
  rw [edges,show ∀ x y, edgeWeight w (x++y) = edgeWeight w x + edgeWeight w y from total_append _,
      forest_score w sym,← OrdinaryEulerianSwap.score_cycles w sym]

private theorem score_nonneg (w : Weights) (sym : ∀ i j,w i j=w j i) (nn : ∀i j,0≤w i j) (c : Class) :
    coverValue w c.cycles ≤ edgeWeight w (edges c) := by
  have h := edge_nonneg w nn (classEdges c.paths)
  rw [forest_score w sym] at h
  rw [class_score w sym]; omega

private theorem bill {n loss old new : Int} (hn : 4≤n) (budget : (n-2)*loss ≤ old)
    (paid : old ≤ new + loss) : (n-3)*old ≤ (n-2)*new := by
  have h := mul_le_mul_of_nonneg_left paid (show 0≤n-2 by omega)
  nlinarith only [budget,h]

/-- The selected cycles cover the same cities and consist of simple cycles
of length at least three whenever the input class partitions the cities. -/
theorem completeRows_spec {n : Nat} (hn : 4≤n) (w : Weights) (sym : ∀i j,w i j=w j i)
    (nn : ∀i j,0≤w i j) (c : Class) (span : (vertices c).Perm (List.range n))
    (long : ∀r∈c.cycles,3≤r.length) :
    (completeRows w c).flatten.Perm (List.range n) ∧ (∀ r∈completeRows w c,3≤r.length) ∧
      ((n:Int)-3)*edgeWeight w (edges c) ≤ ((n:Int)-2)*coverValue w (completeRows w c) := by
  have size := span.length_eq.trans (List.length_range n)
  simp only [vertices,List.length_append] at size
  have nonneg := edge_nonneg w nn (edges c)
  have ins := OrdinaryColors.completion w nn c.paths
  by_cases empty : cities c.paths = []
  · simp only [completeRows,empty,List.isEmpty_nil,if_true]
    have pe : c.cycles.flatten.Perm (List.range n) := by simpa [vertices,empty] using span
    refine ⟨pe,long,bill (loss:=0) (by omega) (by simpa using nonneg) ?_⟩
    rw [class_score w sym]
    rw [empty] at ins
    change insides w c.paths ≤ 0 at ins
    omega
  · have ne : (cities c.paths).isEmpty = false := by cases h : cities c.paths <;> simp_all
    simp only [completeRows,ne,Bool.false_eq_true,if_false]
    by_cases large : 3≤(cities c.paths).length
    · rw [if_pos large]
      refine ⟨span,fun r h => ?_,bill (loss:=0) (by omega) (by simpa using nonneg) ?_⟩
      · rcases List.mem_cons.mp h with rfl|h
        · exact large
        · exact long r h
      · rw [class_score w sym]; change _ ≤ (cycleCost w (cities c.paths) + coverValue w c.cycles) + 0; omega
    · rw [if_neg large]
      have has : c.cycles≠[] := by intro nil; simp [nil] at size; omega
      let r := least w c.cycles
      let p := chooseCut w r
      let rest := @List.erase (List Nat) instBEqOfDecidableEq c.cycles r
      obtain ⟨member,minimal⟩ := least_spec w c.cycles has
      change r ∈ c.cycles at member
      have len := long r member
      obtain ⟨perm,cut,_⟩ := choose_spec w r (by rintro eq; simp [eq] at len)
      have ord : c.cycles.Perm (r::rest) := by simpa only [rest] using List.perm_cons_erase (a:=r) member
      have joinCities : cities (c.paths++[p]) = cities c.paths ++ p.vertices := by simp [cities]
      have cityPerm : (cities (c.paths++[p]) ++ rest.flatten).Perm (vertices c) := by
        rw [joinCities,List.append_assoc]
        exact List.Perm.append_left _ (((perm.append_right _).trans ord.flatten.symm))
      refine ⟨cityPerm.trans span,?_,?_⟩
      · intro t h
        rcases List.mem_cons.mp h with rfl|h
        · change 3≤(cities (c.paths++[p])).length
          rw [joinCities,List.length_append]
          have plen := perm.length_eq
          change p.vertices.length=r.length at plen
          omega
        · exact long t (ord.mem_iff.mpr (List.mem_cons_of_mem r h))
      · have coverEq : coverValue w c.cycles = cycleCost w r + coverValue w rest :=
          total_perm (cycleCost w) ord
        have lim := cut_budget w c.cycles long (cutCost w r) minimal
        have N := score_nonneg w sym nn c
        have z : 0≤cutCost w r := nn ..
        have scale := mul_le_mul_of_nonneg_right (show (n:Int)-2≤c.cycles.flatten.length by omega) z
        have paid := OrdinaryColors.completion w nn (c.paths++[p])
        rw [inside_append] at paid
        change insides w c.paths + (inside w p + 0) ≤ _ at paid
        change inside w p + cutCost w r = cycleCost w r at cut
        apply bill (loss:=cutCost w r) (by omega) (scale.trans (lim.trans N))
        rw [class_score w sym,coverEq]
        change _ ≤ (cycleCost w (cities (c.paths++[p])) + coverValue w rest) + cutCost w r
        omega

/-- The selected subset of canonical complete-graph edges. -/
def asSet (n : Nat) (bag : List Edge) : Finset (EdgeId n) :=
  Finset.univ.filter fun i => label i ∈ bag

private theorem mem_list {n : Nat} (x : Finset (EdgeId n)) (e : EdgeId n) :
    label e ∈ edgeList x ↔ e ∈ x := by
  constructor
  · intro h
    obtain ⟨i,hi,eq⟩ := List.mem_map.mp h
    obtain rfl := label_inj eq
    exact (Finset.mem_sort _).mp hi
  · intro h
    exact List.mem_map.mpr ⟨e,(Finset.mem_sort _).mpr h,rfl⟩

private theorem set_of_bag {n k : Nat} (bag : List Edge) (strict : ∀e∈bag,e.1<e.2)
    (unique : bag.Nodup) (degree : ∀ v, (endpoints bag).count v = k*(List.range n).count v) :
    (edgeList (asSet n bag)).Perm bag ∧ Feasible (complete n) (fun _ => k) (asSet n bag) := by
  obtain ⟨x,pm,ok⟩ := realizes_degree bag strict unique degree
  have eq : asSet n bag = x := by
    ext e
    simp only [asSet,Finset.mem_filter,Finset.mem_univ,true_and]
    exact (pm.mem_iff.symm).trans (mem_list x e)
  exact eq ▸ ⟨pm,ok⟩

private theorem decoded_cap {n k : Nat} (x : Finset (EdgeId n))
    (h : ∀ v, ∑ e∈x, degreeAt (complete n) v e ≤ k) (a : Nat) :
    (endpoints (edgeList x)).count a ≤ k := by
  rw [incidence]
  by_cases ha : a<n
  · convert h ⟨a,ha⟩ using 1
    apply Finset.sum_congr rfl
    intro e _
    simp [label,degreeAt,Fin.ext_iff,eq_comm]
  · have zero (e : EdgeId n) :
        ((if (label e).1 = a then 1 else 0 : Nat) + (if (label e).2 = a then 1 else 0)) = 0 := by
      have hl := (complete n |>.left e).isLt
      have hr := (complete n |>.right e).isLt
      simp [label,show ((complete n).left e).val ≠ a by omega,show ((complete n).right e).val ≠ a by omega]
    simp [zero]

private theorem decoded_valid {n : Nat} (x : Finset (EdgeId n)) {e : Edge} (h : e ∈ edgeList x) :
    e.1<e.2 ∧ e.2<n := by
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
  exact ⟨i.property,((complete n).right i).isLt⟩

/-- Executable completion on the exact factor type used by the local search. -/
def completeTwo {n : Nat} (w : Weights) (x : Finset (EdgeId n)) : Finset (EdgeId n) :=
  asSet n ((completeRows w (decode n (edgeList x))).flatMap circuit)

theorem completeTwo_spec {n : Nat} (hn : 4≤n) (w : Weights) (sym : ∀i j,w i j=w j i)
    (nn : ∀i j,0≤w i j) (x : Finset (EdgeId n)) (partialDegree : ∀v,∑e∈x,degreeAt (complete n) v e ≤ 2) :
    Feasible (complete n) (fun _ => 2) (completeTwo w x) ∧
      ((n:Int)-3)*edgeWeight w (edgeList x) ≤ ((n:Int)-2)*edgeWeight w (edgeList (completeTwo w x)) := by
  let c := decode n (edgeList x)
  let rs := completeRows w c
  have valid (e) (he : e ∈ edgeList x) := decoded_valid x he
  obtain ⟨span,per,long⟩ := decode_spec n (edgeList x) (unique_list _) valid (fun v => by
    rw [row_eq _ (fun e he => (valid e he).1)]; exact decoded_cap x partialDegree v)
  obtain ⟨cover,sizes,bound⟩ := completeRows_spec hn w sym nn c span long
  obtain ⟨strict,simple⟩ := cover_simple rs cover sizes
  have degree (v : Nat) := (cover_incidence rs v).trans (congrArg (2*·) (cover.count_eq v))
  obtain ⟨eq,feasible⟩ := set_of_bag (rs.flatMap circuit) strict simple degree
  have costNew := (total_perm (fun e : Edge => w e.1 e.2) eq).trans (OrdinaryEulerianSwap.score_cycles w sym rs).symm
  have costOld := total_perm (fun e : Edge => w e.1 e.2) per
  change edgeWeight w (edgeList (completeTwo w x)) = coverValue w rs at costNew
  change edgeWeight w (edges c) = edgeWeight w (edgeList x) at costOld
  refine ⟨feasible,?_⟩
  rw [←costOld,costNew]; exact bound

open private canonical canon_endpoints canon_score ordered_edge endpoints_nodup_edges from OrdinaryInitialOptimizationFactor
open private pair_nodes from OrdinaryColors

private def uncovered (n : Nat) (bag : List Edge) :=
  (List.range n).filter fun v => v ∉ endpoints bag

private def together (n : Nat) (bag : List Edge) := bag ++ pairs (uncovered n bag)

/-- Pair the uncovered cities in label order. Even order guarantees that no
city is left over, and all old matching edges are retained. -/
def completeOne {n : Nat} (x : Finset (EdgeId n)) : Finset (EdgeId n) :=
  asSet n ((together n (edgeList x)).map canonical)

theorem completeOne_spec {n : Nat} (even : n%2=0) (w : Weights) (sym : ∀i j,w i j=w j i)
    (nn : ∀i j,0≤w i j) (x : Finset (EdgeId n)) (partialDegree : ∀v,∑e∈x,degreeAt (complete n) v e ≤ 1) :
    Feasible (complete n) (fun _ => 1) (completeOne x) ∧
      edgeWeight w (edgeList x) ≤ edgeWeight w (edgeList (completeOne x)) := by
  let bag := edgeList x
  let missing := uncovered n bag
  let allEdges := together n bag
  have nd : (endpoints bag).Nodup := List.nodup_iff_count_le_one.mpr (decoded_cap x partialDegree)
  have sub (v) (hv : v ∈ endpoints bag) : v<n := by
    obtain ⟨e,he,hv⟩ := List.mem_flatMap.mp hv
    have ok := decoded_valid x he
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hv
    omega
  have miss (v) : v∈missing ↔ v<n ∧ v∉endpoints bag := by simp [missing,uncovered]
  have unique : (endpoints bag ++ missing).Nodup := List.nodup_append.mpr
    ⟨nd,(List.nodup_range n).filter _, List.disjoint_left.mpr (fun v hm hm' => ((miss v).mp hm').2 hm)⟩
  have span : (endpoints bag ++ missing).Perm (List.range n) :=
    (List.perm_ext_iff_of_nodup unique (List.nodup_range n)).mpr (by
      intro v; rw [List.mem_append,List.mem_range,miss]; exact ⟨fun h => h.elim (sub _) And.left,fun hv => by tauto⟩)
  have twice (es : List Edge) : (endpoints es).length=2*es.length := by
    induction es with
    | nil => rfl
    | cons e es ih => change (e.1::e.2::endpoints es).length = _; simp; omega
  have ssize := span.length_eq.trans (List.length_range n)
  rw [List.length_append,twice] at ssize
  have ep : (endpoints allEdges).Perm (List.range n) := by
    change (endpoints (bag ++ pairs missing)).Perm _
    rw [endpoints,List.flatMap_append]
    exact ((pair_nodes missing (by omega)).append_left _).trans span
  have nodes := (canon_endpoints allEdges).trans ep
  have simple := ep.nodup_iff.mpr (List.nodup_range n)
  have strict : ∀e∈allEdges.map canonical,e.1<e.2 := by
    intro e he
    obtain ⟨f,hf,rfl⟩ := List.mem_map.mp he
    have two := (List.nodup_flatMap.mp simple).1 f hf
    apply ordered_edge; simpa using two
  obtain ⟨order,feasible⟩ := set_of_bag (n:=n) (k:=1) (allEdges.map canonical) strict
    (endpoints_nodup_edges (nodes.nodup_iff.mpr (List.nodup_range n))) (fun v => by simpa using nodes.count_eq v)
  have costNew := (total_perm (fun e : Edge => w e.1 e.2) order).trans (canon_score w sym allEdges)
  change edgeWeight w (edgeList (completeOne x)) = edgeWeight w (bag ++ pairs missing) at costNew
  refine ⟨feasible,?_⟩
  rw [costNew,show ∀ u v,edgeWeight w (u++v) = edgeWeight w u + edgeWeight w v from total_append _]
  exact le_add_of_nonneg_right (edge_nonneg w nn _)

end OrdinaryFactorCompletion
#print axioms OrdinaryFactorCompletion.completeTwo_spec

#print axioms OrdinaryFactorCompletion.completeOne_spec
