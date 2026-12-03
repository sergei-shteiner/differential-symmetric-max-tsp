import OrdinaryRelaxedCover
import OrdinaryTieBreaking

/-! Composition through the verified relaxed-cover construction. At the
input to the colouring stage the remaining obligations are ordinary graph
optimization, the split of incomplete edges, and the five path classes.
No relaxed-cover domination or dual-certificate premise is required. -/
namespace OrdinaryCoverComposition
open OrdinaryConstruction OrdinaryFactor OrdinaryColors OrdinaryRelaxedCover
open OrdinaryCoverDecode OrdinaryCoverAssembly OrdinaryParity PathSplice TourAlgorithm
open FourFifthsSolver

/-- All edge bags and the auxiliary graph are concrete. The caller verifies
the edge exchanges and the resulting spanning path classes. -/
structure Colored {n : Nat} (d : OrdinaryRelaxedCover.Data n) (w : Weights) (X : TagSet d) (o : Output) : Prop where
  decode : ∃ a b : K d → List (Fin 6),
    (∀ i, (a i ++ b i).Perm (single (shape d i) (restrict X (some i)))) ∧
    o = materialize d X a b o.cover o.matching o.classes
  five : o.classes.length=5
  spans : ∀ f ∈ o.classes, (cities f).Perm (List.range n)
  partition : (o.classes.flatMap classEdges).Perm
    (o.cover ++ o.cover ++ o.matching ++ o.matching ++
      (o.whole ++ heavier w o.leftHalves o.rightHalves))
  cover_max : ∀ c : List (List Nat), c.flatten.Perm (List.range n) → (∀ t ∈ c, 3 ≤ t.length) →
    edgeWeight w (c.flatMap circuit) ≤ edgeWeight w o.cover
  matching_max : ∀ m : List Edge, (endpoints m).Perm (List.range n) → edgeWeight w m ≤ edgeWeight w o.matching

set_option maxHeartbeats 1500000 in
/-- Finish the even-city algorithm by invoking the actual matching-to-cover
proof, followed by averaging the five path classes. -/
theorem finish_even {n : Nat} (d : OrdinaryRelaxedCover.Data n) (w : Weights) (even : n%2=0)
    (sym : ∀ i j, w i j=w j i) (nn : ∀ i j, 0 ≤ w i j)
    (M : Perfect (network d) (required d))
    (best : ∀ T : Perfect (network d) (required d), matchingWeight (fun e => price d w e.1 e.2) T ≤
      matchingWeight (fun e => price d w e.1 e.2) M)
    (o : Output) (colored : Colored d w (chosen M) o) :
    (finish w (List.range n) o.classes).Perm (List.range n) ∧
      4*cycleCost w (exact w (List.range n)).val ≤ 5*cycleCost w (finish w (List.range n) o.classes) := by
  obtain ⟨a,b,part,actual⟩ := colored.decode
  obtain ⟨sat,opt⟩ := max_weight_factor (G:=network d) (b:=required d) (fun e => price d w e.1 e.2) M best
  have bound := (dominates d w sym (chosen M) sat opt a b part o.cover o.matching o.classes).2
    (exact w (List.range n))
  have whole := congrArg Output.whole actual
  have left := congrArg Output.leftHalves actual
  have right := congrArg Output.rightHalves actual
  rw [←whole,←left,←right] at bound
  have sz : 3 ≤ (List.range n).length := by simp only [List.length_range]; have := d.large; omega
  exact five_classes w (List.range n) sym nn _ _ _ _ _ _ _ colored.five colored.spans colored.partition
    (cover_bound w sym _ sz _ colored.cover_max)
    (matching_bound w sym _ (by simpa using even) (by omega) _ colored.matching_max) bound

/-- Interface for the remaining ordinary constructor. Its marks and
original edges are recomputed from its actual cycle cover and matching.
The maximum-weight matching call has polynomial input order by
OrdinaryRelaxedCover.matching_order. -/
def ConstructsAt (gen : Constructor) (n : Nat) (w : Weights) (large : 5 ≤ n) : Prop :=
    let o := gen (List.range n) w
    ∃ (cycles : List (List (Fin n))) (unique : cycles.flatten.Nodup),
      o.cover = cycles.flatMap (fun c => circuit (c.map Fin.val)) ∧
      let d := ofMatching (by omega) cycles unique o.matching
      ∃ M : Perfect (network d) (required d),
        (∀ T : Perfect (network d) (required d), matchingWeight (fun e => price d w e.1 e.2) T ≤
          matchingWeight (fun e => price d w e.1 e.2) M) ∧ Colored d w (chosen M) o

def Constructs (gen : Constructor) : Prop :=
  ∀ (n : Nat) (w : Weights) (large : 5 ≤ n), n%2=0 → (∀ i j, w i j=w j i) → (∀ i j, 0≤ w i j) →
    ConstructsAt gen n w large

private theorem score_at (gen : Constructor) (n : Nat) (w : Weights) (large : 5 ≤ n)
    (even : n%2=0) (sym : ∀ i j, w i j=w j i) (nn : ∀ i j, 0≤ w i j)
    (built : ConstructsAt gen n w large) :
    4*cycleCost w (exact w (List.range n)).val ≤ 5*cycleCost w (evenTour gen (List.range n) w).val := by
  obtain ⟨cs,un,_,M,opt,classes⟩ := built
  obtain ⟨pm,ratio⟩ := finish_even (ofMatching (by omega) cs un _) w even sym nn M opt _ classes
  simpa only [evenTour,List.length_range,if_neg (Nat.not_lt.mpr large),dif_pos (List.isPerm_iff.mpr pm)] using ratio

theorem ordinary (gen : Constructor) (built : Constructs gen) :
    OrdinaryGuarantee (fromEven (evenTour gen)) := by
  apply fromEven_correct
  intro n w size even sym nn
  by_cases small : n<5
  · have eq : clip w = w := funext (fun i => funext (fun j => max_eq_right (nn i j)))
    have nonneg := clip_nonneg w (exact w (List.range n)).val
    rw [eq] at nonneg
    simp [evenTour,small]; omega
  exact score_at gen n w (by omega) even sym nn (built n w (by omega) even sym nn)

theorem differential (ε : ℚ) (pos : 0<ε) (gen : Constructor) (built : Constructs gen) {n : Nat}
    (w : RationalInput.Instance n) (sym : ∀ i j, w i j = w j i) :
    RationalInput.score w (RationalInput.shortest w).val + (4/5-ε)*
      (RationalInput.score w (RationalInput.longest w).val - RationalInput.score w (RationalInput.shortest w).val)
    ≤ RationalInput.score w (DifferentialMaxTSP.approximate ε (fromEven (evenTour gen)) w).val :=
  DifferentialMaxTSP.four_fifths_minus_epsilon ε pos _ (ordinary gen built) w sym

/-- Perturb after contracting odd-order instances. Every input to the
nontrivial even constructor therefore separates distinct city-edge
multiplicity vectors, including those from an odd input. -/
def isolated (gen : Constructor) : Ordinary := fromEven (OrdinaryTieBreaking.withTieBreaking (evenTour gen))

def ConstructsSeparated (gen : Constructor) : Prop :=
  ∀ (n : Nat) (w : Weights) (large : 5 ≤ n), n%2=0 → (∀ i j, w i j=w j i) → (∀ i j, 0≤ w i j) →
    OrdinaryTieBreaking.Separated n w → ConstructsAt gen n w large

theorem isolated_correct (gen : Constructor) (built : ConstructsSeparated gen) : OrdinaryGuarantee (isolated gen) := by
  apply fromEven_correct
  intro n w size even sym nn
  let q := OrdinaryTieBreaking.cityQuery n w
  have qs := OrdinaryTieBreaking.cityQuery_symmetric n w sym
  have qn := OrdinaryTieBreaking.cityQuery_nonnegative n w nn
  have approx : 4*cycleCost q (exact q (List.range n)).val ≤ 5*cycleCost q (evenTour gen (List.range n) q).val := by
    by_cases small : n<5
    · have eq : clip q = q := funext (fun i => funext (fun j => max_eq_right (qn i j)))
      have nonneg := clip_nonneg q (exact q (List.range n)).val
      rw [eq] at nonneg
      simp only [evenTour,List.length_range,if_pos small]; omega
    · exact score_at gen n q (by omega) even qs qn
        (built n q (by omega) even qs qn (OrdinaryTieBreaking.cityQuery_separated n w))
  have opt := exact_max q (List.range n) (exact w (List.range n))
  have lift := OrdinaryTieBreaking.recover_tour n w (evenTour gen (List.range n) q) (exact w (List.range n)) (by
    change 4*cycleCost q (exact w (List.range n)).val ≤ 5*cycleCost q (evenTour gen (List.range n) q).val
    omega)
  simpa only [OrdinaryTieBreaking.withTieBreaking,List.length_range,q] using lift

theorem differential_from_separated (ε : ℚ) (pos : 0<ε) (gen : Constructor)
    (built : ConstructsSeparated gen) {n : Nat} (w : RationalInput.Instance n)
    (sym : ∀ i j, w i j=w j i) :
    RationalInput.score w (RationalInput.shortest w).val + (4/5-ε)*
      (RationalInput.score w (RationalInput.longest w).val - RationalInput.score w (RationalInput.shortest w).val)
    ≤ RationalInput.score w (DifferentialMaxTSP.approximate ε (isolated gen) w).val :=
  DifferentialMaxTSP.four_fifths_minus_epsilon ε pos _ (isolated_correct gen built) w sym

end OrdinaryCoverComposition
#print axioms OrdinaryCoverComposition.finish_even
#print axioms OrdinaryCoverComposition.ordinary
#print axioms OrdinaryCoverComposition.differential
#print axioms OrdinaryCoverComposition.isolated_correct
#print axioms OrdinaryCoverComposition.differential_from_separated
