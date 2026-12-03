import OrdinaryFactorCompletion
import OrdinaryFallbackLocal

/-! Measured operations for completing partial factors. The counters record
path endpoint tests, city/edge equality tests in membership searches and
price reads used in choosing the cycle edge to open. -/
namespace OrdinaryFactorCompletionWork
open TourAlgorithm PathSplice OrdinaryColors OrdinaryInitialOptimization OrdinaryDual OrdinaryFactor
open OrdinaryFactorCompletion OrdinaryDegreeTwoDecode OrdinaryTwoColors TransferCycleClasses
open OrdinaryKiteFree (chooseCut cuts)
open private atEnd searchWork insertionWork from OrdinaryDegreeTwoDecode
open private canonical from OrdinaryInitialOptimizationFactor
open private uncovered together least least_spec cutCost join decoded_cap decoded_valid from OrdinaryFactorCompletion
open private cuts_spec from OrdinaryKiteFree
set_option maxHeartbeats 1500000

private def takeMeasured (v : Nat) : Forest → Option (Path Nat × Forest) × Nat
  | [] => (none,0)
  | p::ps => if atEnd v p then (some (p,ps),1) else
    let z := takeMeasured v ps
    (z.1.map (fun (q,rest) => (q,p::rest)),1+z.2)

private theorem take_eq (v : Nat) (ps : Forest) :
    takeMeasured v ps = (takePath v ps,searchWork v ps) := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    have iff : atEnd v p = true ↔ endpoint v p := by simp [atEnd,endpoint]
    by_cases hit : endpoint v p
    · simp [takeMeasured,takePath,searchWork,hit,iff.mpr hit]
    · have h : atEnd v p = false := Bool.eq_false_iff.mpr (fun z => hit (iff.mp z))
      simp [takeMeasured,takePath,searchWork,hit,h,ih]

private def addMeasured (e : Edge) (c : Class) : Class × Nat :=
  let first := takeMeasured e.1 c.paths
  match first.1 with
  | none => (c,first.2)
  | some (p,ps) =>
    if atEnd e.2 p then (⟨ps,p.vertices::c.cycles⟩,first.2+1)
    else let second := takeMeasured e.2 ps
         let out := match second.1 with
           | none => c
           | some (q,rest) => ⟨splice e.1 e.2 p q rest,c.cycles⟩
         (out,first.2+(1+second.2))

private theorem add_eq (e : Edge) (c : Class) : addMeasured e c = (add e c,insertionWork e c) := by
  unfold addMeasured add insertionWork
  simp only [take_eq]
  cases t : takePath e.1 c.paths with
  | none => simp
  | some pair =>
    rcases pair with ⟨p,ps⟩
    cases h : atEnd e.2 p <;> simp [h]
    cases takePath e.2 ps <;> rfl

def decodeMeasured (n : Nat) : List Edge → Class × Nat
  | [] => (⟨(List.range n).map Path.single,[]⟩,0)
  | e::es => let t := decodeMeasured n es
             let u := addMeasured e t.1
             (u.1,t.2+u.2)

theorem decode_eq (n : Nat) (es : List Edge) : decodeMeasured n es = (decode n es,inspections n es) := by
  induction es with
  | nil => rfl
  | cons e es ih => simp [decodeMeasured,ih,add_eq,inspections,decode]

private def seek {B : Type} [DecidableEq B] (y : B) : List B → Bool × Nat
  | [] => (false,0)
  | b::bs => if y=b then (true,1) else
             let t := seek y bs
             (t.1,t.2+1)

private theorem seek_spec {B : Type} [DecidableEq B] (b : B) (bs : List B) :
    (seek b bs).1 = decide (b∈bs) ∧ (seek b bs).2 ≤ bs.length := by
  induction bs with
  | nil => simp [seek]
  | cons a bs ih =>
    by_cases eq : b=a
    · simp [seek,eq]
    · simp [seek,eq,ih.1]; omega

private def filtered {A B : Type} [DecidableEq B] (keep : Bool) (key : A → B) (bag : List B) : List A → List A × Nat
  | [] => ([],0)
  | a::xs => let t := filtered keep key bag xs
             let probe := seek (key a) bag
             (if probe.1=keep then a::t.1 else t.1,probe.2+t.2)

private theorem filter_spec {A B : Type} [DecidableEq B] (keep : Bool) (key : A → B) (bag : List B) (xs : List A) :
    (filtered keep key bag xs).1 = xs.filter (fun a => decide (key a ∈ bag) == keep) ∧
    (filtered keep key bag xs).2 ≤ xs.length*bag.length := by
  induction xs with
  | nil => simp [filtered]
  | cons a xs ih =>
    have probe := seek_spec (key a) bag
    simp only [filtered,probe.1,ih.1,List.filter_cons,List.length_cons,Nat.add_mul,Nat.one_mul]
    constructor
    · simp
    · omega

private def collect (n : Nat) (bag : List Edge) : Finset (EdgeId n) × Nat :=
  let t := filtered true label bag (OrdinaryFactorLocalSearch.labels n)
  (t.1.toFinset,t.2)

private theorem collect_spec (n : Nat) (bag : List Edge) :
    (collect n bag).1 = asSet n bag ∧ (collect n bag).2 ≤ n^2*bag.length := by
  have h := filter_spec true label bag (OrdinaryFactorLocalSearch.labels n)
  constructor
  · simp only [collect,h.1]
    ext e
    simp [asSet,OrdinaryFactorLocalSearch.labels]
  · exact h.2.trans (Nat.mul_le_mul_right _ (OrdinaryFactorLocalSearch.labels_size n))

private def bestM {A : Type} (score : A → Int × Nat) (a : A) : List A → A × Nat
  | [] => (a,0)
  | b::bs => let tail := bestM score b bs
             let l := score tail.1
             let r := score a
             (if l.1≤r.1 then a else tail.1,tail.2+l.2+r.2)

private theorem bestM_spec {A : Type} (score : A → Int × Nat) (a : A) (xs : List A) (K : Nat)
    (bounded : ∀u∈a::xs,(score u).2 ≤ K) :
    (bestM score a xs).1 = best (fun u => (score u).1) a xs ∧ (bestM score a xs).2 ≤ (2*K)*xs.length := by
  induction xs generalizing a with
  | nil => simp [bestM,best]
  | cons b bs ih =>
    have ht := ih b (fun u hu => bounded u (List.mem_cons_of_mem _ hu))
    have old := bounded a (List.mem_cons_self ..)
    have win := bounded _ (List.mem_cons_of_mem _ (best_spec (fun u => (score u).1) b bs).1)
    simp only [bestM,best,ht.1,List.length_cons,Nat.mul_add,Nat.mul_one]
    exact ⟨True.intro,by omega⟩

private def selectM {A : Type} (score : A → Int × Nat) (a : A) : List A → A × Nat
  | [] => (a,0)
  | x::xs => bestM score x xs

private theorem selectM_spec {A : Type} (score : A → Int × Nat) (a : A) (xs : List A) (K : Nat)
    (bounded : ∀u∈xs,(score u).2 ≤ K) :
    (selectM score a xs).1 = selectBest (fun u => (score u).1) a xs ∧ (selectM score a xs).2 ≤ (2*K)*xs.length := by
  cases xs with
  | nil => simp [selectM,selectBest]
  | cons b bs =>
    have eq := bestM_spec score b bs K bounded
    exact ⟨eq.1,eq.2.trans (Nat.mul_le_mul_left _ (Nat.le_succ _))⟩

private def cutM (w : Weights) (r : List Nat) :=
  selectM (fun p => (-OrdinaryKiteFree.price w p,1)) (.single 0) (cuts r)

private theorem cutM_spec (w : Weights) (r : List Nat) :
    (cutM w r).1 = chooseCut w r ∧ (cutM w r).2 ≤ 2*r.length := by
  have h := selectM_spec (fun p => (-OrdinaryKiteFree.price w p,1)) (.single 0) (cuts r) 1 (by simp)
  simpa only [(cuts_spec w r).1,Nat.mul_one] using h

private def charge (w : Weights) (r : List Nat) : Int × Nat :=
  let p := cutM w r
  (-OrdinaryKiteFree.price w p.1,p.2+1)

private theorem charge_eq (w : Weights) : (fun r => (charge w r).1) = fun r => -cutCost w r := by
  funext r; simp [charge,(cutM_spec w r).1,cutCost]

private def measuredRows (w : Weights) (c : Class) : List (List Nat) × Nat :=
  if (cities c.paths).isEmpty then (c.cycles,0)
  else if 3≤(cities c.paths).length then (cities c.paths :: c.cycles,0)
  else let selected := selectM (charge w) [] c.cycles
       let cut := cutM w selected.1
       (cities (c.paths ++ [cut.1]) :: @List.erase (List Nat) instBEqOfDecidableEq c.cycles selected.1,
        selected.2+cut.2)

private theorem rows_spec (w : Weights) (c : Class) (n : Nat)
    (bound : ∀ r∈c.cycles,r.length≤n) (count : c.cycles.length≤n) :
    (measuredRows w c).1 = completeRows w c ∧ (measuredRows w c).2 ≤ (2*(2*n+1))*n + 2*n := by
  have h := selectM_spec (charge w) [] c.cycles (2*n+1) (by
    intro r hr
    have cut := (cutM_spec w r).2
    have sz := bound r hr
    change (cutM w r).2+1 ≤ 2*n+1; omega)
  rw [charge_eq] at h
  have eq : (selectM (charge w) [] c.cycles).1 = least w c.cycles := h.1
  have len : (least w c.cycles).length≤n := by
    cases hh:c.cycles with
    | nil => simp [least,hh,selectBest]
    | cons x xs => apply bound; rw [hh]; apply (best_spec ..).1
  unfold measuredRows completeRows
  split <;> try exact ⟨rfl,Nat.zero_le _⟩
  split <;> try exact ⟨rfl,Nat.zero_le _⟩
  simp only [eq,(cutM_spec ..).1]
  refine ⟨rfl,add_le_add (h.2.trans (Nat.mul_le_mul_left _ count)) ?_⟩
  exact (cutM_spec ..).2.trans (Nat.mul_le_mul_left 2 len)

private theorem ends_length (es : List Edge) : (endpoints es).length=2*es.length := by
  induction es with
  | nil => rfl
  | cons e es ih => change (e.1::e.2::endpoints es).length = _; simp; omega

private theorem bag_size {n : Nat} (x : Finset (EdgeId n)) : (edgeList x).length ≤ n^2 := by
  simp only [edgeList,List.length_map,Finset.length_sort]
  have cap := Finset.card_le_card (Finset.subset_univ x)
  have size := OrdinaryFactorLocalSearch.labels_size n
  simp only [OrdinaryFactorLocalSearch.labels,Finset.length_sort] at size
  exact cap.trans size

private theorem pair_length (xs : List Nat) : (pairs xs).length≤xs.length := by
  induction xs using pairs.induct with
  | case1 a b xs ih => simp only [pairs,List.length_cons]; omega
  | case2 xs h => cases xs with | nil => simp [pairs] | cons x t => cases t with | nil => simp [pairs] | cons y ys => exact False.elim (h x y ys rfl)

/-- City comparisons while finding uncovered vertices and edge comparisons
while reconstructing the final subset. -/
def one (n : Nat) (x : Finset (EdgeId n)) : Finset (EdgeId n) × Nat :=
  let es := edgeList x
  let missing := filtered false id (endpoints es) (List.range n)
  let res := collect n ((es ++ pairs missing.1).map canonical)
  (res.1, missing.2 + res.2)

def completionBound (n : Nat) := 30*(n+1)^4

theorem one_spec (n : Nat) (x : Finset (EdgeId n)) :
    (one n x).1 = completeOne x ∧ (one n x).2 ≤ completionBound n := by
  let es := edgeList x
  let m := filtered false id (endpoints es) (List.range n)
  have scan := filter_spec false id (endpoints es) (List.range n)
  have eq : m.1=uncovered n es := by simpa [m,uncovered] using scan.1
  have lm : m.1.length≤n := by rw [eq]; exact (List.length_filter_le ..).trans_eq (List.length_range _)
  have a : m.2 ≤ n*(2*es.length) := by simpa [m,ends_length] using scan.2
  have c := collect_spec n ((es ++ pairs m.1).map canonical)
  refine ⟨?_,?_⟩
  · change (collect n _).1 = _
    rw [c.1,eq]; rfl
  · change m.2 + (collect n _).2 ≤ _
    have h := c.2
    simp only [List.length_map,List.length_append] at h
    have p := (pair_length m.1).trans lm
    have b : es.length≤n^2 := bag_size x
    have h1 := mul_le_mul_left' b (2*n)
    have h2 := Nat.mul_le_mul_left (n^2) (Nat.add_le_add b p)
    unfold completionBound
    nlinarith only [h1,h2,h,a]

private theorem rows_fit (rs : List (List Nat)) (long : ∀ r∈rs,3≤r.length) :
    rs.length≤rs.flatten.length ∧ ∀ r∈rs,r.length≤rs.flatten.length := by
  induction rs with
  | nil => simp
  | cons r rs ih =>
    have head := long r (by simp)
    obtain ⟨h,hh⟩ := ih (fun t ht => long t (by simp [ht]))
    simp only [List.flatten_cons,List.length_append,List.length_cons]
    refine ⟨by omega,?_⟩
    intro t ht
    rcases List.mem_cons.mp ht with rfl|ht
    · omega
    · have h' := hh t ht; omega

/-- The city-level factor decoder is run once. Its edge and path tests, the
cycle-opening price reads and the final filtering comparisons are returned
alongside the completed edge set. -/
def two (n : Nat) (w : Weights) (x : Finset (EdgeId n)) : Finset (EdgeId n) × Nat :=
  let parsed := decodeMeasured n (edgeList x)
  let rows := measuredRows w parsed.1
  let out := collect n (rows.1.flatMap circuit)
  (out.1,parsed.2+rows.2+out.2)

private theorem span_only {n : Nat} (hn : 4≤n) (w : Weights) (c : Class)
    (span : (vertices c).Perm (List.range n)) (long : ∀s∈c.cycles,3≤s.length) : (completeRows w c).flatten.Perm (List.range n) := by
  have size := span.length_eq.trans (List.length_range n)
  simp only [vertices,List.length_append] at size
  unfold completeRows
  split
  · rename_i h; have nil := List.isEmpty_iff.mp h
    simpa [vertices,nil] using span
  · split
    · exact span
    · rename_i short
      have ne : c.cycles≠[] := by intro nil; simp [nil] at size; omega
      let r := least w c.cycles
      let p := chooseCut w r
      let rs := @List.erase (List Nat) instBEqOfDecidableEq c.cycles r
      have hr : r∈c.cycles := (least_spec w c.cycles ne).1
      have len := long r hr
      have perm : p.vertices.Perm r := (OrdinaryKiteFree.choose_spec w r (by rintro eq; simp [eq] at len)).1
      have order : c.cycles.Perm (r::rs) := List.perm_cons_erase hr
      change (cities (c.paths++[p]) ++ rs.flatten).Perm _
      have eq : cities (c.paths++[p]) = cities c.paths ++ p.vertices := by simp [cities]
      rw [eq,List.append_assoc]
      exact ((List.Perm.append_left _ ((perm.append_right _).trans order.flatten.symm))).trans span

theorem two_spec {n : Nat} (hn : 4≤n) (w : Weights) (x : Finset (EdgeId n)) (partialDegree : OrdinaryFactorLocalSearch.Partial 2 x) :
    (two n w x).1 = completeTwo w x ∧ (two n w x).2 ≤ completionBound n := by
  let es := edgeList x
  let c := decode n es
  let rows := measuredRows w c
  have valid (e) (he : e ∈ edgeList x) := decoded_valid x he
  obtain ⟨span,_,long⟩ := decode_spec n es (unique_list _) valid (fun v => by
    rw [row_eq _ (fun e he => (valid e he).1)]; exact decoded_cap x partialDegree v)
  have city := span.length_eq.trans (List.length_range n)
  change (cities c.paths ++ c.cycles.flatten).length=n at city
  rw [List.length_append] at city
  have space : c.cycles.flatten.length≤n := by omega
  obtain ⟨count,bnd⟩ := rows_fit c.cycles long
  have r := rows_spec w c n (fun t ht => (bnd t ht).trans space) (count.trans space)
  have ov := (span_only hn w c span long).length_eq.trans (List.length_range n)
  have collectEq := collect_spec n ((completeRows w c).flatMap circuit)
  have ic := inspection_bound n es
  have rc : (measuredRows w c).2 ≤ (2*(2*n+1))*n + 2*n := r.2
  have cc := collectEq.2
  rw [cover_length,ov] at cc
  unfold two
  simp only [decode_eq]
  change (collect n (rows.1.flatMap circuit)).1 = _ ∧ inspections n es + rows.2 + (collect n (rows.1.flatMap circuit)).2 ≤ _
  have e : rows.1 = completeRows w c := r.1
  rw [e]
  refine ⟨collectEq.1,?_⟩
  have cap := Nat.mul_le_mul_right (2*n+1) (bag_size x)
  change es.length*(2*n+1) ≤ n^2*(2*n+1) at cap
  change rows.2 ≤ _ at rc
  unfold completionBound
  nlinarith only [cap,ic,rc,cc]

open OrdinaryFallbackLocal (backend roundedEdge trialBound radius)
open OrdinaryFactorLocalSearch (solve solve_spec)
open private rounded_bound from OrdinaryFallbackLocal

/-- Small queries use the exact subset count. The two query types used by the
tour algorithm add the inspected completion operations to their exchange count. -/
def measuredFactor (n k : Nat) (w : Weights) : Finset (EdgeId n) × Nat :=
  if n<radius then OrdinaryFallbackLocal.measured n k w
  else if k=1 then
    let a := solve radius 1 (roundedEdge (n:=n) w)
    let t := one n a.1
    (t.1,a.2+t.2)
  else if k=2 then
    let a := solve radius 2 (roundedEdge (n:=n) w)
    let t := two n w a.1
    (t.1,a.2+t.2)
  else OrdinaryFallbackLocal.measured n k w

theorem factor_spec (n k : Nat) (w : Weights) :
    (measuredFactor n k w).1 = backend n k w ∧
      (measuredFactor n k w).2 ≤ trialBound n + completionBound n := by
  have legacy := OrdinaryFallbackLocal.measured_spec n k w
  have cap := OrdinaryFallbackLocal.measured_bound n k w
  unfold measuredFactor
  by_cases small : n<radius
  · simp only [if_pos small]; exact ⟨legacy.1,cap.trans (Nat.le_add_right ..)⟩
  rw [if_neg small]
  have search (k : Nat) := solve_spec radius k (roundedEdge (n:=n) w) (OrdinaryMatchingRounding.precision n) (rounded_bound w)
  have searchCap (k : Nat) : (solve radius k (roundedEdge (n:=n) w)).2 ≤ trialBound n :=
    (search k).2.2.trans (Nat.le_add_left ..)
  by_cases h : k=1
  · subst k
    simp only [if_true]
    have t := one_spec n (solve radius 1 (roundedEdge w)).1
    exact ⟨by simpa only [backend,if_neg small,if_true] using t.1,Nat.add_le_add (searchCap _) t.2⟩
  rw [if_neg h]
  by_cases twoK : k=2
  · subst k; rw [if_pos rfl]
    have large : 4≤n := by have x : 1000000≤n := Nat.le_of_not_gt small; omega
    have t := two_spec large w _ (search 2).1
    exact ⟨by simpa only [backend,if_neg small,if_neg h] using t.1,Nat.add_le_add (searchCap _) t.2⟩
  rw [if_neg twoK]
  exact ⟨legacy.1,cap.trans (Nat.le_add_right ..)⟩

end OrdinaryFactorCompletionWork
#print axioms OrdinaryFactorCompletionWork.decode_eq
#print axioms OrdinaryFactorCompletionWork.one_spec
#print axioms OrdinaryFactorCompletionWork.two_spec

#print axioms OrdinaryFactorCompletionWork.factor_spec
