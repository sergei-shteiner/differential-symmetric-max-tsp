import OrdinaryInitialOptimizationFactor
import OrdinaryCoverComposition

/-! Composition from the three weighted perfect matchings on concrete graphs
to the output tour. The half-edge split and five path classes are inputs.
All optimization, partition and spanning specifications occur in Prop. -/
namespace OrdinaryInitialPipeline
open OrdinaryFactor OrdinaryColors OrdinaryConstruction OrdinaryCoverDecode OrdinaryCoverAssembly
open TourAlgorithm PathSplice OrdinaryInitialOptimization
open OrdinaryRelaxedCover

abbrev First (n k : Nat) := Perfect (complete n) (fun _ => k)

def relaxed {n : Nat} (large : 5 ≤ n) (cover : First n 2) (matching : First n 1) :=
  ofMatching large (cyclesOf cover) (cyclesOf_unique cover) (edgeList (chosen matching))

/-- The dependent fields record that the third matching and half-edge indices
belong to the graph marked by the particular first two matchings. -/
structure Selections (C M : Type) (R S : C → M → Type) where
  cover : C
  matching : M
  third : R cover matching
  left : S cover matching → List (Fin 6)
  right : S cover matching → List (Fin 6)
  classes : List Forest

abbrev Plan (n : Nat) (large : 5 ≤ n) := Selections (First n 2) (First n 1)
  (fun c m => Perfect (network (relaxed large c m)) (required (relaxed large c m)))
  (fun c m => K (relaxed large c m))

variable {n : Nat} {large : 5 ≤ n}

abbrev Plan.data (p : Plan n large) := relaxed large p.cover p.matching

def Plan.output (p : Plan n large) : Output :=
  materialize p.data (chosen p.third) p.left p.right
    ((cyclesOf p.cover).flatMap (fun c => circuit (c.map Fin.val))) (edgeList (chosen p.matching)) p.classes

abbrev OptimalFirst (w : Weights) {k : Nat} (M : First n k) :=
  ∀ T : First n k, matchingWeight (OrdinaryInitialOptimization.price w) T ≤
    matchingWeight (OrdinaryInitialOptimization.price w) M

structure Checked (w : Weights) (p : Plan n large) : Prop where
  bestCover : OptimalFirst w p.cover
  bestMatching : OptimalFirst w p.matching
  bestThird : ∀ T : Perfect (network p.data) (required p.data),
    matchingWeight (fun e => OrdinaryRelaxedCover.price p.data w e.1 e.2) T ≤
      matchingWeight (fun e => OrdinaryRelaxedCover.price p.data w e.1 e.2) p.third
  split : ∀ i, (p.left i ++ p.right i).Perm (single (shape p.data i) (restrict (chosen p.third) (some i)))
  five : p.classes.length = 5
  spans : ∀ f ∈ p.classes, (cities f).Perm (List.range n)
  partition : (p.classes.flatMap classEdges).Perm
    (p.output.cover ++ p.output.cover ++ p.output.matching ++ p.output.matching ++
      (p.output.whole ++ heavier w p.output.leftHalves p.output.rightHalves))

private theorem colored (w : Weights) (sym : ∀ i j, w i j = w j i) (p : Plan n large)
    (ok : Checked w p) : OrdinaryCoverComposition.Colored p.data w (chosen p.third) p.output :=
  ⟨⟨p.left,p.right,ok.split,rfl⟩,ok.five,ok.spans,ok.partition,
    cyclesOf_max w p.cover ok.bestCover,matching_max w sym p.matching ok.bestMatching⟩

/-- Approximates the ordinary optimum on an actual even instance. No
separation assumption is needed when the supplied split and partition work. -/
theorem finish_even (w : Weights) (even : n % 2 = 0)
    (sym : ∀ i j, w i j = w j i) (nn : ∀ i j, 0 ≤ w i j) (p : Plan n large)
    (ok : Checked w p) :
    (finish w (List.range n) p.classes).Perm (List.range n) ∧
    4*cycleCost w (exact w (List.range n)).val ≤ 5*cycleCost w (finish w (List.range n) p.classes) :=
  OrdinaryCoverComposition.finish_even p.data w even sym nn p.third ok.bestThird p.output (colored w sym p ok)

/-- A producer only needs to return plans on the large, even branch. -/
abbrev Producer := (n : Nat) → (large : 5 ≤ n) → n % 2 = 0 → Weights → Plan n large

private def runAt (produce : Producer) (n : Nat) (w : Weights) : Output :=
  if h : 5 ≤ n ∧ n % 2 = 0 then (produce n h.1 h.2 w).output
  else ⟨[],[],[],[],[],[]⟩

def constructorFrom (produce : Producer) : Constructor := fun vs => runAt produce vs.length

def VerifiedSeparated (produce : Producer) :=
  ∀ (n : Nat) (large : 5 ≤ n) (even : n % 2 = 0) (w : Weights),
    (∀ i j, w i j = w j i) → (∀ i j, 0 ≤ w i j) → OrdinaryTieBreaking.Separated n w →
      Checked w (produce n large even w)

theorem constructs (produce : Producer) (checked : VerifiedSeparated produce) :
    OrdinaryCoverComposition.ConstructsSeparated (constructorFrom produce) := by
  intro n w large even sym nn sep
  let p := produce n large even w
  have ok : Checked w p := checked n large even w sym nn sep
  have out : constructorFrom produce (List.range n) w = p.output := by
    unfold constructorFrom
    rw [List.length_range]
    simp [runAt,large,even,p]
  unfold OrdinaryCoverComposition.ConstructsAt
  rw [out]
  exact ⟨cyclesOf p.cover,cyclesOf_unique p.cover,rfl,p.third,ok.bestThird,colored w sym p ok⟩

/-- The differential guarantee only requests a producer of the concrete
matching solutions and path data above with their checked properties on
separated, large even queries. -/
theorem differential (ε : ℚ) (pos : 0 < ε) (produce : Producer) (checked : VerifiedSeparated produce)
    (w : RationalInput.Instance n) (sym : ∀ i j, w i j = w j i) :
    RationalInput.score w (RationalInput.shortest w).val + (4/5-ε)*
      (RationalInput.score w (RationalInput.longest w).val - RationalInput.score w (RationalInput.shortest w).val)
    ≤ RationalInput.score w
      (DifferentialMaxTSP.approximate ε (OrdinaryCoverComposition.isolated (constructorFrom produce)) w).val :=
  OrdinaryCoverComposition.differential_from_separated ε pos (constructorFrom produce) (constructs produce checked) w sym

end OrdinaryInitialPipeline
#print axioms OrdinaryInitialPipeline.finish_even
#print axioms OrdinaryInitialPipeline.constructs
#print axioms OrdinaryInitialPipeline.differential
