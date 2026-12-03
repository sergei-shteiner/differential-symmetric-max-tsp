import OrdinaryCoverOutput
import OrdinaryHallMatching

/-! The representative matching at the start of Section 9 of arXiv:1512.09236v2.
The triangles below have distinct incident matching edges before square resources
are identified. The proposed identifications leave four triangles with three
resources. A corrected merge test preserves Hall's condition. -/
namespace OrdinaryOddCycleAssignment
open Finset OrdinaryCoverGadgets OrdinaryCoverGraph OrdinaryCoverAssembly OrdinaryCoverCatalogue
open OrdinaryCoverOutput OrdinaryCoverDecode OrdinaryColors OrdinaryDual TourAlgorithm OrdinaryTourLift
open scoped BigOperators

def squares : List (List Nat) := [[0,1,2,3], [4,5,6,7], [8,9,10,11]]
def triangles : Fin 4 → List Nat := ![[0,3,5], [4,7,9], [8,11,1], [2,6,10]]
def originalMatching : List Edge := [(0,1),(2,3),(4,5),(6,7),(8,9),(10,11)]
def triangleEdges := (List.ofFn triangles).flatMap circuit
def dEdges (c : Fin 4) := ((triangles c).map (· / 2)).toFinset
def squareIds (c : Fin 4) := ((triangles c).map (· / 4)).toFinset

/-- All four odd cycles qualify. Each square touches precisely three cycles. -/
theorem incidence :
    squares.flatten.Perm (List.range 12) ∧ (List.ofFn triangles).flatten.Perm (List.range 12) ∧
    (endpoints originalMatching).Perm (List.range 12) ∧
    (∀ v : Fin 12, originalMatching[v.val/2]! = (2*(v.val/2),2*(v.val/2)+1)) ∧
    (∀ c, (triangles c).length=3 ∧ (dEdges c).card=3) ∧
    (∀ q : Fin 3, (univ.filter (fun c => q.val ∈ squareIds c)).card=3) ∧
    (univ.image (fun c => (squareIds c).card)) = {2,3} := by decide

/-- In particular no representative assignment can saturate the four cycles. -/
theorem merged_impossible : ¬ ∃ assign : Fin 4 → Fin 3,
    Function.Injective assign ∧ ∀ c, (assign c).val ∈ squareIds c := by
  rintro ⟨assign,inj,_⟩
  have := Fintype.card_le_of_injective assign inj
  simp at this

abbrev Plain := Fin 3 × Fin 4 × Fin 4
def loc (i : Fin 3) (v : Fin 4) : Fin 12 := ⟨4*i.val+v.val,by omega⟩
def lo : Fin 3 → Fin 3 := ![0,0,1]
def hi : Fin 3 → Fin 3 := ![1,2,2]
def plain : Ends (Fin 12) Plain :=
  ⟨fun e => loc (lo e.1) e.2.1,fun e => loc (hi e.1) e.2.2⟩
def shape (_ : Fin 3) := Kite.square
def extSet : Finset Plain := univ.filter (fun e => plainEdge plain e ∈ triangleEdges)
abbrev E := (o : Option (Fin 3)) × Tags Plain o
def network := OrdinaryCoverAssembly.graph (components plain shape loc)
def need := demand (V := Fin 12) (requirements shape)
-- In every square the sole internal relaxed edge is the side from 3 to 0.
def factor : Finset E := select (localSets extSet (fun _ : Fin 3 => lifted .square 8))
def tag := localPrices (fun _ : Plain => (1:ℚ)) shape (fun _ _ => (1:ℚ))
def objective (X : Finset E) := ∑ e ∈ X, tag e.1 e.2

def allPlain := List.ofFn (fun b : Fin 3 => (List.ofFn (fun i : Fin 4 =>
  List.ofFn (fun j : Fin 4 => (b,i,j)))).flatten) |>.flatten

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem factor_decodes :
    ((allPlain.filter (· ∈ extSet)).map (plainEdge plain) ++
      (List.ofFn (fun i : Fin 3 => (whole .square (lifted .square 8)).map (kiteEdge .square (loc i)))).flatten).Perm
      triangleEdges ∧ single .square (lifted .square 8) = [] ∧
    (allPlain.map (plainEdge plain)).Nodup ∧
    (∀ a b : Fin 12, a.val < b.val → a.val/4 ≠ b.val/4 →
      (a.val,b.val) ∈ allPlain.map (plainEdge plain)) := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem factor_feasible : Feasible network need factor ∧ objective factor = 24 := by
  have h := lift_catalogue plain extSet shape loc (fun _ => (1:ℚ)) (fun _ _ => (1:ℚ))
    (fun _ => 8) (by decide) (by decide) (by decide)
  refine ⟨h.1,h.2.trans ?_⟩
  norm_num [baseScore,shape,edges,show extSet.card=9 by decide,Fin.sum_univ_succ]
  rw [show (univ.filter (fun x : Fin 6 => Nat.testBit 8 x.val = true)).card = 1 by decide]
  norm_num

private def cityInc : Fin 12 ⊕ (Σ i : Option (Fin 3), Aux i) → Nat
  | .inl _ => 1
  | .inr _ => 0
private def rawCost : E → Nat
  | ⟨none,_⟩ => 2
  | ⟨some _,t⟩ => ∑ j : Fin 6, (weightedPorts .square j).count t.val

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
/-- Unit edge prices attain the full doubled score at the selected factor. -/
theorem factor_max (X : Finset E) (feas : Feasible network need X) : objective X ≤ objective factor := by
  let price (v) : ℚ := cityInc v
  have raw (e : E) : tag e.1 e.2 = (rawCost e : ℚ) := by
    rcases e with ⟨_|i,t⟩
    · norm_num [tag,localPrices,rawCost]
    · change (∑ j : Fin 6, (((weightedPorts .square j).count t.val : Nat) : ℚ)*1) = _
      simp [rawCost]
  have bound : ∀ e : E, rawCost e ≤ cityInc (network.left e) + cityInc (network.right e) := by decide
  let blossoms : Empty → OrdinaryDual.Blossom network := Empty.elim
  have h := OrdinaryDual.upper_bound network need (fun e => tag e.1 e.2) price
    (fun _ => 0) blossoms (fun _ => 0) (fun _ => le_rfl) (fun _ => le_rfl)
    (fun e => by simp only [zero_mul,Finset.sum_const_zero,add_zero]; rw [raw]; dsimp only [price]; exact_mod_cast bound e) X feas
  simp only [Finset.sum_const_zero,zero_mul,add_zero] at h
  apply h.trans
  rw [factor_feasible.2,Fintype.sum_sum_type]
  norm_num [price,cityInc,need,demand]

/-- The selected ordinary cover and matching also attain their maxima
on the same unit-weight input. -/
theorem unit_optima :
    (∀ cs : List (List Nat), cs.flatten.Perm (List.range 12) →
      edgeWeight (fun _ _ => 1) (cs.flatMap circuit) =
        edgeWeight (fun _ _ => 1) (squares.flatMap circuit)) ∧
    (∀ b : List Edge, (endpoints b).Perm (List.range 12) →
      edgeWeight (fun _ _ => 1) b = edgeWeight (fun _ _ => 1) originalMatching) := by
  constructor
  · intro cs h
    simp only [unit_weight,cover_length,h.length_eq]
    decide
  · intro b h
    have := (endpoints_length b).symm.trans (h.length_eq.trans (List.length_range 12))
    rw [unit_weight,unit_weight]
    change (b.length : Int) = 6
    omega

/-- Compute both merge rules on the literal edge incidences. -/
def incidenceRow (c : Fin 4) : Finset (Fin 3 × Bool) :=
  ((triangles c).map (fun v => (⟨(v/4)%3,Nat.mod_lt _ (by decide)⟩,decide (v/2%2=1)))).toFinset

theorem concrete_rules :
    (∀ k, OrdinaryHallMatching.sourceMerge incidenceRow k = true) ∧
    (∀ k, OrdinaryHallMatching.merge incidenceRow k = false) ∧
    ¬ OrdinaryHallMatching.Assigned incidenceRow (OrdinaryHallMatching.sourceMerge incidenceRow) ∧
    OrdinaryHallMatching.Assigned incidenceRow (OrdinaryHallMatching.merge incidenceRow) := by
  have source : ∀ k, OrdinaryHallMatching.sourceMerge incidenceRow k = true := by decide
  refine ⟨source,by decide,?_,OrdinaryHallMatching.representatives _ (by decide) (by decide)⟩
  rintro ⟨a,inj,hit⟩
  have off (c : Fin 4) : (a c).2=false := by
    obtain ⟨e,_,h⟩ := hit c
    rw [←h]
    simp [OrdinaryHallMatching.key,source]
  have small : Function.Injective (fun c => (a c).1) := by
    intro i j h
    exact inj (Prod.ext h ((off i).trans (off j).symm))
  have := Fintype.card_le_of_injective _ small
  simp at this

end OrdinaryOddCycleAssignment
#print axioms OrdinaryOddCycleAssignment.incidence
#print axioms OrdinaryOddCycleAssignment.merged_impossible
#print axioms OrdinaryOddCycleAssignment.factor_decodes
#print axioms OrdinaryOddCycleAssignment.factor_feasible
#print axioms OrdinaryOddCycleAssignment.factor_max
#print axioms OrdinaryOddCycleAssignment.unit_optima
#print axioms OrdinaryOddCycleAssignment.concrete_rules
