import OrdinaryCircuit
import OrdinaryCoverCatalogue

/-! Lift an actual tour into the relaxed graph. The original catalogue has
one active slot per plain edge or kite edge. A complete catalogue names
each undirected city pair exactly once. -/
namespace OrdinaryTourLift
open OrdinaryCircuit OrdinaryColors OrdinaryCoverTour OrdinaryCoverGraph OrdinaryCoverGadgets
open OrdinaryDual OrdinaryCoverCatalogue OrdinaryCoverAssembly TourAlgorithm PathSplice Finset
open scoped BigOperators

private def smallFin (u : Nat) : Fin 4 := ⟨u%4,Nat.mod_lt _ (by decide)⟩
def endsOf (k : Kite) (e : Fin 6) : Fin 4 × Fin 4 :=
  let ab := ((edges k)[e.val]?).getD (0,0)
  (smallFin ab.1,smallFin ab.2)

private def pack (k : Kite) (f : Fin 6 → Bool) : Nat := match k with
  | .triangle => triangleMask (f 0) (f 1) (f 2)
  | .square => squareMask (f 0) (f 1) (f 2) (f 3) (f 4) (f 5)

set_option maxHeartbeats 2600000 in
private theorem pack_spec (k : Kite) (f : Fin 6 → Bool) (e : Fin 6) (he : e.val < (edges k).length) :
    (pack k f).testBit e.val = f e := by
  have static : ∀ (k : Kite) (a b c d e f : Bool) (j : Fin 6), j.val < (edges k).length →
      (pack k (![a,b,c,d,e,f])).testBit j.val = (![a,b,c,d,e,f] : Fin 6 → Bool) j := by
    intro k; cases k <;> decide
  have eq : (![f 0,f 1,f 2,f 3,f 4,f 5] : Fin 6 → Bool) = f := by funext j; fin_cases j <;> rfl
  simpa only [eq] using static k (f 0) (f 1) (f 2) (f 3) (f 4) (f 5) e he

variable {n : Nat} {P I : Type} [Fintype P] [DecidableEq P] [Fintype I] [DecidableEq I]

def kiteEdge (k : Kite) (label : Fin 4 → Fin n) (e : Fin 6) : Edge :=
  edge (label (endsOf k e).1).val (label (endsOf k e).2).val

def mask (t : List Nat) (k : Kite) (label : Fin 4 → Fin n) :=
  pack k (fun e => used t (label (endsOf k e).1) (label (endsOf k e).2))

omit [Fintype P] [DecidableEq P] [Fintype I] [DecidableEq I] in
theorem mask_linear (t : Tour (List.range n)) (large : 4 < n)
    (k : Kite) (label : Fin 4 → Fin n) (distinct : Function.Injective label) :
    mask t.val k label < 2^(edges k).length ∧ linear k (mask t.val k label) = true := by
  let v (i : Fin 4) := (label i).val
  have eqs (i j : Fin 4) : v i = v j → i=j := fun h => distinct (Fin.ext h)
  have simple := t.property.nodup_iff.mpr (List.nodup_range n)
  have size := t.property.length_eq.trans (List.length_range n)
  cases k with
  | triangle => exact triangle_linear t.val simple (by omega) (v 0) (v 1) (v 2)
  | square =>
    have members : ∀ u ∈ [v 0,v 1,v 2,v 3], u ∈ t.val := by
      intro u h
      rw [t.property.mem_iff,List.mem_range]
      simp only [List.mem_cons,List.not_mem_nil,or_false] at h
      rcases h with rfl|rfl|rfl|rfl <;> exact (label _).isLt
    have nd : [v 0,v 1,v 2,v 3].Nodup := by
      exact (show ([0,1,2,3] : List (Fin 4)).Nodup by decide).map (fun _ _ h => eqs _ _ h)
    exact square_linear t.val simple (by omega) _ _ _ _ members nd

def plainEdge (p : Ends (Fin n) P) (a : P) := edge (p.left a).val (p.right a).val

def key (p : Ends (Fin n) P) (k : I → Kite) (label : I → Fin 4 → Fin n) : P ⊕ (I × Fin 6) → Edge
  | .inl a => plainEdge p a
  | .inr (i,e) => kiteEdge (k i) (label i) e

def liveSlots (P : Type*) [Fintype P] (k : I → Kite) : Finset (P ⊕ (I × Fin 6)) :=
  univ.filter (fun a => (match a with | .inl _ => true | .inr (i,e) => decide (e.val < (edges (k i)).length)) = true)

def plainSelection (p : Ends (Fin n) P) (t : List Nat) :=
  univ.filter (fun a => plainEdge p a ∈ cycleEdges t)

def Complete (p : Ends (Fin n) P) (k : I → Kite) (label : I → Fin 4 → Fin n) : Prop :=
  Set.InjOn (key p k label) ↑(liveSlots P k) ∧
  ∀ i j : Fin n, i ≠ j → ∃ a ∈ liveSlots P k, key p k label a = edge i.val j.val

/-- All named slots have a single objective accounting identity, for
arbitrary additive edge charges (in particular prices and degrees). -/
theorem sum_selected {R : Type*} [AddCommMonoid R] (p : Ends (Fin n) P) (k : I → Kite)
    (label : I → Fin 4 → Fin n) (t : List Nat) (nd : t.Nodup) (large : 3 ≤ t.length)
    (inj : Set.InjOn (key p k label) ↑(liveSlots P k))
    (covers : ∀ e ∈ cycleEdges t, ∃ a ∈ liveSlots P k, key p k label a = e) (f : Edge → R) :
    (∑ a ∈ plainSelection p t, f (plainEdge p a)) + (∑ i, ∑ e : Fin 6,
      if e.val < (edges (k i)).length ∧ (mask t (k i) (label i)).testBit e.val = true
      then f (kiteEdge (k i) (label i) e) else 0) = ((cycleEdges t).map f).sum := by
  rw [← catalogue_sum (liveSlots P k) (key p k label) inj t nd large covers]
  simp only [plainSelection,liveSlots,Finset.sum_filter,Fintype.sum_sum_type,Fintype.sum_prod_type,key]
  congr 1
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro e _
  by_cases h : e.val < (edges (k i)).length
  · simp [mask,pack_spec _ _ e h,h,used_iff,kiteEdge]
  · simp [h]

private theorem support_path (a z : Nat) (xs : List Nat) (nd : (a :: (xs ++ [z])).Nodup)
    (e : Edge) (mem : e ∈ walkEdges a xs z) :
    ∃ i ∈ a :: (xs ++ [z]), ∃ j ∈ a :: (xs ++ [z]), i ≠ j ∧ edge i j = e := by
  induction xs generalizing a with
  | nil =>
    have ne : a ≠ z := by simpa using nd
    exact ⟨a,by simp,z,by simp,ne,(List.mem_singleton.mp mem).symm⟩
  | cons b xs ih =>
    obtain ⟨away,tail⟩ := List.nodup_cons.mp nd
    rcases List.mem_cons.mp mem with eq|m
    · exact ⟨a,by simp,b,by simp,fun same => away (by simp [same]),eq.symm⟩
    · obtain ⟨i,hi,j,hj,diff,keyEq⟩ := ih b tail m
      exact ⟨i,List.mem_cons_of_mem _ hi,j,List.mem_cons_of_mem _ hj,diff,keyEq⟩

private theorem support_cycle (t : List Nat) (nd : t.Nodup) (large : 3 ≤ t.length)
    (e : Edge) (mem : e ∈ cycleEdges t) :
    ∃ i ∈ t, ∃ j ∈ t, i ≠ j ∧ edge i j = e := by
  match t with
  | [] | [_] => simp at large
  | a :: b :: xs =>
    rcases List.mem_cons.mp mem with eq|m
    · exact ⟨a,by simp,b,by simp,fun same => (List.nodup_cons.mp nd).1 (by simp [same]),eq.symm⟩
    · have perm : (b :: (xs ++ [a])).Perm (a :: b :: xs) :=
        List.perm_append_comm (l₁ := b :: xs) (l₂ := [a])
      obtain ⟨i,hi,j,hj,diff,keyEq⟩ := support_path b a xs (perm.nodup_iff.mpr nd) e m
      exact ⟨i,perm.mem_iff.mp hi,j,perm.mem_iff.mp hj,diff,keyEq⟩

private theorem covered (p : Ends (Fin n) P) (k : I → Kite) (label : I → Fin 4 → Fin n)
    (complete : Complete p k label) (t : Tour (List.range n)) (large : 3 ≤ n)
    (e : Edge) (mem : e ∈ cycleEdges t.val) :
    ∃ a ∈ liveSlots P k, key p k label a = e := by
  have nd := t.property.nodup_iff.mpr (List.nodup_range n)
  have size := t.property.length_eq.trans (List.length_range n)
  obtain ⟨i,hi,j,hj,ne,he⟩ := support_cycle t.val nd (by omega) e mem
  rw [← he]
  exact complete.2 ⟨i,List.mem_range.mp (t.property.mem_iff.mp hi)⟩
    ⟨j,List.mem_range.mp (t.property.mem_iff.mp hj)⟩ (fun h => ne (congrArg Fin.val h))

private def localHits (k : Kite) (u : Fin 4) (e : Fin 6) : Nat :=
  (if u=(endsOf k e).1 then 1 else 0) + (if u=(endsOf k e).2 then 1 else 0)

set_option maxHeartbeats 6500000 in
set_option maxRecDepth 20000 in
private theorem positionalDegree : ∀ (k : Kite) (m : Fin 64) (u : Fin 4),
    originalDegree k m.val u = ∑ e : Fin 6, if e.val < (edges k).length ∧ m.val.testBit e.val = true
      then localHits k u e else 0 := by
  intro k; cases k <;> decide

private theorem named_degree (v : Fin n) (k : Kite) (label : Fin 4 → Fin n) (m : Nat) (hm : m < 64) :
    (∑ u : Fin 4, if label u=v then originalDegree k m u else 0) =
    ∑ e : Fin 6, if e.val < (edges k).length ∧ m.testBit e.val = true
      then incidence v.val (kiteEdge k label e) else 0 := by
  let chosen (e : Fin 6) := e.val < (edges k).length ∧ m.testBit e.val = true
  have rows (u : Fin 4) : (if label u=v then originalDegree k m u else 0) =
      ∑ e : Fin 6, if chosen e then (if label u=v then localHits k u e else 0) else 0 := by
    by_cases h : label u=v <;> simp [h,chosen,positionalDegree k ⟨m,hm⟩ u]
  simp only [rows]
  rw [sum_comm]
  apply sum_congr rfl
  intro e _
  by_cases h : chosen e
  · rw [if_pos h]
    simp only [if_pos h]
    have eq (a : Fin 4) : (∑ u : Fin 4, if label u=v then (if u=a then 1 else 0 : Nat) else 0) =
        hit v.val (label a).val := by
      have ex (u : Fin 4) : (if label u=v then (if u=a then 1 else 0 : Nat) else 0) =
          (if u=a then hit v.val (label a).val else 0) := by
        by_cases ua : u=a
        · subst u; simp [hit,Fin.ext_iff]
        · simp [ua]
      simp [ex]
    have distribute (u : Fin 4) : (if label u=v then localHits k u e else 0) =
        (if label u=v then (if u=(endsOf k e).1 then 1 else 0 : Nat) else 0) +
        (if label u=v then (if u=(endsOf k e).2 then 1 else 0 : Nat) else 0) := by
      by_cases good : label u=v <;> simp [good,localHits]
    simp only [distribute,sum_add_distrib,eq,kiteEdge,edge_incidence]
  · have no : ¬(e.val < (edges k).length ∧ m.testBit e.val = true) := h
    simp only [if_neg h,if_neg no,Finset.sum_const_zero]

theorem tour_account (p : Ends (Fin n) P) (k : I → Kite) (label : I → Fin 4 → Fin n)
    (complete : Complete p k label) (distinct : ∀ i, Function.Injective (label i))
    (t : Tour (List.range n)) (large : 4 < n) (w : Weights) (sym : ∀ i j, w i j = w j i) :
    let m i := mask t.val (k i) (label i)
    let weight (e : Edge) : ℚ := w e.1 e.2
    (∀ v, demandAt p (plainSelection p t.val) k label m v = 2) ∧
    baseScore (weight ∘ plainEdge p) (plainSelection p t.val) k
      (fun i => weight ∘ kiteEdge (k i) (label i)) m = cycleCost w t.val := by
  let m i := mask t.val (k i) (label i)
  have nd := t.property.nodup_iff.mpr (List.nodup_range n)
  have len := t.property.length_eq.trans (List.length_range n)
  have bound (i : I) : m i < 64 := by
    have H := (mask_linear t large (k i) (label i) (distinct i)).1
    have cap (j : Kite) : 2^(edges j).length ≤ 64 := by cases j <;> decide
    exact H.trans_le (cap _)
  have cover := covered p k label complete t (by omega)
  constructor
  · intro v
    have eq := sum_selected p k label t.val nd (by omega) complete.1 cover (incidence v.val)
    have ep (a : P) : degreeAt p v a = incidence v.val (plainEdge p a) := by
      simp only [plainEdge,edge_incidence,degreeAt,hit,Fin.ext_iff]
      simp only [eq_comm]
    unfold demandAt load
    simp only [ep,named_degree v _ _ _ (bound _)]
    exact eq.trans (tour_load t v)
  · let weight (e : Edge) : ℚ := w e.1 e.2
    have eq := sum_selected p k label t.val nd (by omega) complete.1 cover (fun e => w e.1 e.2)
    have eq' := eq.trans (circuit_cost w sym t.val)
    unfold baseScore
    dsimp only [Function.comp_apply]
    exact_mod_cast eq'

/-- The relaxation in the source algorithm contains the actual tour with
exactly its doubled weight, for every catalogue of the original edges. -/
theorem lift_tour (p : Ends (Fin n) P) (k : I → Kite) (label : I → Fin 4 → Fin n)
    (complete : Complete p k label) (distinct : ∀ i, Function.Injective (label i))
    (large : 4 < n) (w : Weights) (sym : ∀ i j, w i j = w j i) (t : Tour (List.range n)) :
    let weight (e : Edge) : ℚ := w e.1 e.2
    let prices := localPrices (weight ∘ plainEdge p) k (fun i => weight ∘ kiteEdge (k i) (label i))
    ∃ X, Feasible (OrdinaryCoverAssembly.graph (components p k label)) (demand (requirements k)) X ∧
      (∑ e ∈ X, prices e.1 e.2) = 2 * (cycleCost w t.val : ℚ) := by
  let m i := mask t.val (k i) (label i)
  let weight (e : Edge) : ℚ := w e.1 e.2
  obtain ⟨rows,value⟩ := tour_account p k label complete distinct t large w sym
  have good (i : I) := mask_linear t large (k i) (label i) (distinct i)
  obtain ⟨feas,price⟩ := lift_catalogue p (plainSelection p t.val) k label (weight ∘ plainEdge p)
    (fun i => weight ∘ kiteEdge (k i) (label i)) m (fun i => (good i).1) (fun i => (good i).2) rows
  exact ⟨_,feas,price.trans (congrArg (fun q : ℚ => 2*q) value)⟩

end OrdinaryTourLift
#print axioms OrdinaryTourLift.mask_linear
#print axioms OrdinaryTourLift.sum_selected
#print axioms OrdinaryTourLift.tour_account
#print axioms OrdinaryTourLift.lift_tour
