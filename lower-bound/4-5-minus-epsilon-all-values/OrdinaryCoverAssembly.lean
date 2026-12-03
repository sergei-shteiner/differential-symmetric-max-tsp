import OrdinaryDual

/-! Gluing unit-capacity weighted b-matching graphs at their original city
vertices. Auxiliary vertices and edges retain disjoint component identifiers.
A component can be an unchanged edge or an entire kite gadget. -/
namespace OrdinaryCoverAssembly
open Finset OrdinaryDual
open scoped BigOperators

variable {V I : Type} {A E : I → Type}
variable [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]
variable [∀ i, Fintype (E i)] [∀ i, DecidableEq (E i)]
variable [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)]

def inj (i : I) : V ⊕ A i → V ⊕ (Σ j, A j)
  | .inl v => .inl v
  | .inr a => .inr ⟨i,a⟩

def graph (G : ∀ i, Ends (V ⊕ A i) (E i)) : Ends (V ⊕ (Σ i, A i)) (Σ i, E i) :=
  ⟨fun e => inj e.1 ((G e.1).left e.2),fun e => inj e.1 ((G e.1).right e.2)⟩

def select (X : ∀ i, Finset (E i)) : Finset (Σ i,E i) := univ.sigma X

def restrict (X : Finset (Σ i,E i)) (i : I) : Finset (E i) :=
  univ.filter (fun e => Sigma.mk i e ∈ X)

theorem restrict_select (X : ∀ i, Finset (E i)) (i : I) : restrict (select X) i = X i := by
  ext e; simp [select,restrict]

theorem select_restrict (X : Finset (Σ i,E i)) : select (restrict X) = X := by
  ext ⟨i,e⟩; simp [select,restrict]

def load {U F : Type} [DecidableEq U] (G : Ends U F) (X : Finset F) (u : U) :=
  ∑ e ∈ X, degreeAt G u e

private theorem at_city (G : ∀ i, Ends (V ⊕ A i) (E i)) (i : I) (e : E i) (v : V) :
    degreeAt (graph G) (.inl v) ⟨i,e⟩ = degreeAt (G i) (.inl v) e := by
  cases h : (G i).left e <;> cases t : (G i).right e <;> simp [graph,degreeAt,inj,h,t]

private theorem at_same (G : ∀ i, Ends (V ⊕ A i) (E i)) (i : I) (e : E i) (a : A i) :
    degreeAt (graph G) (.inr ⟨i,a⟩) ⟨i,e⟩ = degreeAt (G i) (.inr a) e := by
  cases h : (G i).left e <;> cases t : (G i).right e <;> simp [graph,degreeAt,inj,h,t]

private theorem at_other (G : ∀ i, Ends (V ⊕ A i) (E i)) (i j : I) (ne : i ≠ j) (e : E j) (a : A i) :
    degreeAt (graph G) (.inr ⟨i,a⟩) ⟨j,e⟩ = 0 := by
  cases h : (G j).left e <;> cases t : (G j).right e <;> simp [graph,degreeAt,inj,h,t,ne]

theorem city_load (G : ∀ i, Ends (V ⊕ A i) (E i)) (X : ∀ i, Finset (E i)) (v : V) :
    load (graph G) (select X) (.inl v) = ∑ i, load (G i) (X i) (.inl v) := by
  simp only [load,select,sum_sigma,at_city]

theorem auxiliary_load (G : ∀ i, Ends (V ⊕ A i) (E i)) (X : ∀ i, Finset (E i)) (i : I) (a : A i) :
    load (graph G) (select X) (.inr ⟨i,a⟩) = load (G i) (X i) (.inr a) := by
  simp only [load,select,sum_sigma]
  rw [sum_eq_single i]
  · simp only [at_same]
  · intro j _ ne; simp [at_other G i j (Ne.symm ne)]
  · simp

def demand (b : ∀ i, A i → ℕ) : V ⊕ (Σ i, A i) → ℕ
  | .inl _ => 2
  | .inr ⟨i,a⟩ => b i a

theorem feasible_iff (G : ∀ i, Ends (V ⊕ A i) (E i)) (b : ∀ i, A i → ℕ)
    (X : ∀ i, Finset (E i)) :
    Feasible (graph G) (demand b) (select X) ↔
      (∀ v, ∑ i, load (G i) (X i) (.inl v) = 2) ∧ (∀ i a, load (G i) (X i) (.inr a) = b i a) := by
  constructor
  · intro h
    exact ⟨fun v => (city_load G X v).symm.trans (h (.inl v)),
      fun i a => (auxiliary_load G X i a).symm.trans (h (.inr ⟨i,a⟩))⟩
  · rintro ⟨city,aux⟩ (v|⟨i,a⟩)
    · exact (city_load G X v).trans (city v)
    · exact (auxiliary_load G X i a).trans (aux i a)

theorem weight_glue (w : ∀ i, E i → ℚ) (X : ∀ i, Finset (E i)) :
    (∑ e ∈ select X, w e.1 e.2) = ∑ i, ∑ e ∈ X i, w i e := by
  simp only [select,sum_sigma]

/-- On local witnesses with the tour's city incidences and satisfied
auxiliary demands, optimal b-matching dominates the sum of their weights. -/
theorem dominates (G : ∀ i, Ends (V ⊕ A i) (E i)) (b : ∀ i, A i → ℕ)
    (w : ∀ i, E i → ℚ) (out : Finset (Σ i,E i))
    (optimal : ∀ Y, Feasible (graph G) (demand b) Y → ∑ e ∈ Y, w e.1 e.2 ≤ ∑ e ∈ out, w e.1 e.2)
    (localTour : ∀ i, Finset (E i)) (city : ∀ v, ∑ i, load (G i) (localTour i) (.inl v) = 2)
    (aux : ∀ i a, load (G i) (localTour i) (.inr a) = b i a) :
    (∑ i, ∑ e ∈ localTour i, w i e) ≤ ∑ i, ∑ e ∈ restrict out i, w i e := by
  rw [←weight_glue,←weight_glue,select_restrict]
  exact optimal _ ((feasible_iff ..).mpr ⟨city,aux⟩)

end OrdinaryCoverAssembly
#print axioms OrdinaryCoverAssembly.restrict_select
#print axioms OrdinaryCoverAssembly.select_restrict
#print axioms OrdinaryCoverAssembly.city_load
#print axioms OrdinaryCoverAssembly.auxiliary_load
#print axioms OrdinaryCoverAssembly.feasible_iff
#print axioms OrdinaryCoverAssembly.weight_glue
#print axioms OrdinaryCoverAssembly.dominates
