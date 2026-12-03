import Main
import OrdinaryColors
import OrdinaryDual
import OrdinaryParity

/-! Composition of the ordinary construction. Its remaining obligations concern
the construction of its auxiliary graph, optimizers and path partitions, and
can be discharged independently. No ordinary approximation ratio is assumed
at this interface. -/
namespace OrdinaryConstruction
open TourAlgorithm PathSplice OrdinaryColors OrdinaryParity FourFifthsSolver
open Finset
open scoped BigOperators

/-- All edge bags store original city pairs, including repeated copies when
the partition uses the same edge from different source graphs. -/
structure Output where
  cover : List Edge
  matching : List Edge
  whole : List Edge
  leftHalves : List Edge
  rightHalves : List Edge
  classes : List Forest

/-- The selected relaxed cover can be certified by a dual witness. The
auxiliary edge prices are in doubled units (both halves pay one full
original unit). -/
structure Relaxed where
  nodes : Nat
  edges : Nat
  ends : OrdinaryDual.Ends (Fin nodes) (Fin edges)
  demand : Fin nodes → Nat
  price : Fin edges → ℚ
  selected : Finset (Fin edges)

def Relaxed.total (g : Relaxed) (X : Finset (Fin g.edges)) := ∑ e ∈ X, g.price e

structure Relaxed.Dual (g : Relaxed) where
  count : Nat
  vertex : Fin g.nodes → ℚ
  capacity : Fin g.edges → ℚ
  oddSet : Fin count → OrdinaryDual.Blossom g.ends
  oddPrice : Fin count → ℚ
  cap_nonneg : ∀ e, 0 ≤ capacity e
  odd_nonneg : ∀ k, 0 ≤ oddPrice k
  covers : ∀ e, g.price e ≤ (vertex (g.ends.left e) + vertex (g.ends.right e))
    + capacity e + ∑ k, oddPrice k * ((oddSet k).coeff e : ℚ)
  tight : (∑ i, vertex i * (g.demand i : ℚ)) + (∑ e, capacity e)
    + ∑ k, oddPrice k * ((oddSet k).limit g.demand : ℚ) ≤ g.total g.selected

theorem Relaxed.dominates (g : Relaxed) (d : g.Dual) (X : Finset (Fin g.edges))
    (ok : OrdinaryDual.Feasible g.ends g.demand X) : g.total X ≤ g.total g.selected :=
  (OrdinaryDual.upper_bound g.ends g.demand g.price d.vertex d.capacity d.oddSet d.oddPrice
    d.cap_nonneg d.odd_nonneg d.covers X ok).trans d.tight

/-- Specifications of the remaining graph construction. The relaxation
condition lifts each actual tour to a feasible edge set. It does not ask
for a bound on the output tour or for the optimal tour as input. -/
structure Built (w : Weights) (vs : List Nat) (o : Output) (g : Relaxed) : Prop where
  five : o.classes.length = 5
  spans : ∀ f ∈ o.classes, (cities f).Perm vs
  partition : (o.classes.flatMap classEdges).Perm
    (o.cover ++ o.cover ++ o.matching ++ o.matching ++
      (o.whole ++ heavier w o.leftHalves o.rightHalves))
  cover_max : ∀ c : List (List Nat), c.flatten.Perm vs → (∀ t ∈ c, 3 ≤ t.length) →
    edgeWeight w (c.flatMap circuit) ≤ edgeWeight w o.cover
  matching_max : ∀ m : List Edge, (endpoints m).Perm vs → edgeWeight w m ≤ edgeWeight w o.matching
  liftTour : ∀ t : Tour vs, ∃ X, OrdinaryDual.Feasible g.ends g.demand X ∧
    (2 * cycleCost w t.val : Int) ≤ g.total X
  decode : g.total g.selected ≤
    ((2 * edgeWeight w o.whole + edgeWeight w o.leftHalves + edgeWeight w o.rightHalves : Int) : ℚ)

theorem finish_even (w : Weights) (vs : List Nat) (large : 3 ≤ vs.length) (even : vs.length%2=0)
    (sym : ∀ i j, w i j = w j i) (nn : ∀ i j, 0 ≤ w i j)
    (o : Output) (g : Relaxed) (d : g.Dual) (built : Built w vs o g) :
    (finish w vs o.classes).Perm vs ∧
    4 * cycleCost w (exact w vs).val ≤ 5 * cycleCost w (finish w vs o.classes) := by
  obtain ⟨X,hx,h⟩ := built.liftTour (exact w vs)
  have bound := h.trans ((g.dominates d X hx).trans built.decode)
  exact five_classes w vs sym nn _ _ _ _ _ _ _ built.five built.spans built.partition
    (cover_bound w sym vs large _ built.cover_max)
    (matching_bound w sym vs even (by omega) _ built.matching_max) (by exact_mod_cast bound)

abbrev Constructor := List Nat → Weights → Output

/-- Executable part. The weight certificates and graph embeddings occur
only in proofs. The permutation check gives a total function even on
lists or constructor outputs outside the specification. -/
def evenTour (gen : Constructor) : Ordinary := fun vs w =>
  if vs.length < 5 then exact w vs
  else
    let t := finish w vs (gen vs w).classes
    if h : t.isPerm vs then ⟨t,List.isPerm_iff.mp h⟩ else ⟨vs,.refl _⟩

def Realizes (gen : Constructor) : Prop :=
  ∀ (n : Nat) (w : Weights), 5 ≤ n → n % 2 = 0 →
    (∀ i j, w i j = w j i) → (∀ i j, 0 ≤ w i j) →
    ∃ (g : Relaxed) (_ : g.Dual), Built w (List.range n) (gen (List.range n) w) g

theorem ordinary (gen : Constructor) (built : Realizes gen) :
    OrdinaryGuarantee (fromEven (evenTour gen)) := by
  apply fromEven_correct
  intro n w size even sym nn
  by_cases small : n < 5
  · have eq : clip w = w := funext (fun i => funext (fun j => max_eq_right (nn i j)))
    have nonneg := clip_nonneg w (exact w (List.range n)).val
    rw [eq] at nonneg
    simp [evenTour,small]; omega
  obtain ⟨g,d,facts⟩ := built n w (by omega) even sym nn
  obtain ⟨perm,ratio⟩ := finish_even w (List.range n) (by simpa) (by simpa)
    sym nn _ g d facts
  simpa only [evenTour,List.length_range,if_neg small,dif_pos (List.isPerm_iff.mpr perm)] using ratio

theorem differential (ε : ℚ) (pos : 0 < ε) (gen : Constructor) (built : Realizes gen) {n : Nat}
    (w : RationalInput.Instance n) (sym : ∀ i j, w i j = w j i) :
    RationalInput.score w (RationalInput.shortest w).val + (4/5-ε)*
      (RationalInput.score w (RationalInput.longest w).val - RationalInput.score w (RationalInput.shortest w).val)
    ≤ RationalInput.score w (DifferentialMaxTSP.approximate ε (fromEven (evenTour gen)) w).val :=
  DifferentialMaxTSP.four_fifths_minus_epsilon ε pos _ (ordinary gen built) w sym

end OrdinaryConstruction
#print axioms OrdinaryConstruction.Relaxed.dominates
#print axioms OrdinaryConstruction.finish_even
#print axioms OrdinaryConstruction.ordinary
#print axioms OrdinaryConstruction.differential
