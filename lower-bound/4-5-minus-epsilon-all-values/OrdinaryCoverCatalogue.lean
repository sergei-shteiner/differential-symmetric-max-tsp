import OrdinaryCoverGraph
import OrdinaryCoverTour

/-! The DMPR graph for a catalogue of unchanged original edges and disjoint
kites. Every real graph edge is named, so a feasible global matching can be
restricted and decoded, or a prescribed selection of whole edges can be
lifted without changing cost. -/
namespace OrdinaryCoverCatalogue
open OrdinaryDual OrdinaryCoverGadgets OrdinaryCoverGraph OrdinaryCoverAssembly Finset
open scoped BigOperators

variable {V P I : Type} [DecidableEq V] [Fintype V] [DecidableEq P] [Fintype P]
  [DecidableEq I] [Fintype I]

private def mapCity (label : Fin 4 → V) : Local → V ⊕ Fin 18
  | .inl u => .inl (label u)
  | .inr a => .inr a

private def mapped (k : Kite) (label : Fin 4 → V) : Ends (V ⊕ Fin 18) Tag :=
  ⟨fun t => mapCity label ((OrdinaryCoverGraph.graph k).left t),
   fun t => mapCity label ((OrdinaryCoverGraph.graph k).right t)⟩

private theorem named_aux (k : Kite) (label : Fin 4 → V) (X : Finset Tag) (a : Fin 18) :
    load (mapped k label) X (.inr a) = load (OrdinaryCoverGraph.graph k) X (.inr a) := by
  apply sum_congr rfl; intro t _
  cases l : (OrdinaryCoverGraph.graph k).left t <;> cases r : (OrdinaryCoverGraph.graph k).right t <;>
    simp [mapped,degreeAt,l,r,mapCity]

private theorem named_city (k : Kite) (label : Fin 4 → V) (X : Finset Tag) (v : V) :
    load (mapped k label) X (.inl v) = ∑ u, if label u=v then load (OrdinaryCoverGraph.graph k) X (.inl u) else 0 := by
  have one (a : Local) :
      (∑ u : Fin 4, if label u=v then (if (Sum.inl u : Local)=a then 1 else 0 : ℕ) else 0) =
      (if (.inl v : V ⊕ Fin 18)=mapCity label a then 1 else 0) := by
    cases a with
    | inr s => simp [mapCity]
    | inl x =>
      rw [sum_eq_single x]
      · simp [mapCity,eq_comm]
      · intro u _ diff
        simp [diff]
      · simp
  have oneEdge (t : Tag) : degreeAt (mapped k label) (.inl v) t =
       ∑ u : Fin 4, if label u=v then degreeAt (OrdinaryCoverGraph.graph k) (.inl u) t else 0 := by
    unfold degreeAt
    simp only [ite_add_zero, sum_add_distrib,one,mapped]
  unfold load
  simp_rw [oneEdge]
  rw [sum_comm]
  apply sum_congr rfl; intro u _
  by_cases e : label u=v <;> simp [e]

def Aux : Option I → Type
  | none => Empty
  | some _ => Fin 18

def Tags (P : Type) : Option I → Type
  | none => P
  | some _ => Tag

instance auxEq (o : Option I) : DecidableEq (Aux o) := by
  cases o with
  | none => exact inferInstanceAs (DecidableEq Empty)
  | some _ => exact inferInstanceAs (DecidableEq (Fin 18))
instance auxFinite (o : Option I) : Fintype (Aux o) := by
  cases o with
  | none => exact inferInstanceAs (Fintype Empty)
  | some _ => exact inferInstanceAs (Fintype (Fin 18))
instance tagEq (o : Option I) : DecidableEq (Tags P o) := by
  cases o with
  | none => exact inferInstanceAs (DecidableEq P)
  | some _ => exact inferInstanceAs (DecidableEq Tag)
instance tagFinite (o : Option I) : Fintype (Tags P o) := by
  cases o with
  | none => exact inferInstanceAs (Fintype P)
  | some _ => exact inferInstanceAs (Fintype Tag)

def components (p : Ends V P) (k : I → Kite) (label : I → Fin 4 → V) :
    (o : Option I) → Ends (V ⊕ Aux o) (Tags P o)
  | none => ⟨fun e => .inl (p.left e),fun e => .inl (p.right e)⟩
  | some i => mapped (k i) (label i)

def requirements (k : I → Kite) : (o : Option I) → Aux o → ℕ
  | none, a => nomatch a
  | some i, a => auxDemand (k i) a

def localSets (plain : Finset P) (h : I → Finset Tag) :
    (o : Option I) → Finset (Tags P o)
  | none => plain
  | some i => h i

def localPrices (pw : P → ℚ) (k : I → Kite) (kw : I → Fin 6 → ℚ) :
    (o : Option I) → Tags P o → ℚ
  | none, e => 2 * pw e
  | some i,t => edgePrice (k i) (kw i) t

def demandAt (p : Ends V P) (plain : Finset P) (k : I → Kite) (label : I → Fin 4 → V)
    (m : I → Nat) (v : V) :=
  load p plain v + ∑ i, ∑ u : Fin 4, if label i u=v then originalDegree (k i) (m i) u else 0

def baseScore (pw : P → ℚ) (plain : Finset P) (k : I → Kite) (kw : I → Fin 6 → ℚ) (m : I → Nat) :=
  (∑ e ∈ plain, pw e) + ∑ i, ∑ e : Fin 6,
    if e.val < (edges (k i)).length ∧ (m i).testBit e.val = true then kw i e else 0

private theorem plainLoad (p : Ends V P) (k : I → Kite) (label : I → Fin 4 → V)
    (plain : Finset P) (v : V) : load (components p k label none) plain (.inl v) = load p plain v := by
  apply sum_congr rfl; intro e _
  simp [components,degreeAt]

/-- Every whole-edge selection of local linear forests that supplies two
original incidences at each city yields an actual feasible b-matching in
the assembled graph. Its objective is twice the original score. -/
theorem lift_catalogue (p : Ends V P) (plain : Finset P) (k : I → Kite) (label : I → Fin 4 → V)
    (pw : P → ℚ) (kw : I → Fin 6 → ℚ) (m : I → Nat)
    (bounds : ∀ i, m i < 2^(edges (k i)).length)
    (forests : ∀ i, linear (k i) (m i) = true)
    (twice : ∀ v, demandAt p plain k label m v = 2) :
    let G := components p k label
    let X := select (localSets plain (fun i => lifted (k i) (m i)))
    Feasible (OrdinaryCoverAssembly.graph G) (demand (requirements k)) X ∧
    (∑ e ∈ X, localPrices pw k kw e.1 e.2) = 2*baseScore pw plain k kw m := by
  have localMatch (i : I) := lift_graph (k i) (m i) (bounds i) (forests i)
  constructor
  · apply (feasible_iff ..).mpr
    constructor
    · intro v
      rw [Fintype.sum_option]
      change load (components p k label none) plain (.inl v) +
        (∑ i, load (mapped (k i) (label i)) (lifted (k i) (m i)) (.inl v)) = 2
      simp only [plainLoad,named_city,(localMatch _).2.1]
      exact twice v
    · rintro (_|i) a
      · exact nomatch a
      · change load (mapped (k i) (label i)) (lifted (k i) (m i)) (.inr a) = _
        rw [named_aux]; exact (localMatch i).1 a
  · rw [weight_glue,Fintype.sum_option]
    change (∑ e ∈ plain, 2 * pw e) + (∑ i, ∑ e ∈ lifted (k i) (m i), edgePrice (k i) (kw i) e) = _
    simp only [lifted_score _ _ (bounds _) (forests _),baseScore,mul_add,mul_sum]

/-- A maximum-weight constrained factor dominates any such whole-edge tour
and decodes to a valid half-edge pattern separately on every kite. -/
theorem maximum_relaxed (p : Ends V P) (plain : Finset P) (k : I → Kite) (label : I → Fin 4 → V)
    (pw : P → ℚ) (kw : I → Fin 6 → ℚ) (m : I → Nat)
    (out : Finset (Σ o : Option I, Tags P o))
    (valid : Feasible (OrdinaryCoverAssembly.graph (components p k label)) (demand (requirements k)) out)
    (optimal : ∀ Y, Feasible (OrdinaryCoverAssembly.graph (components p k label)) (demand (requirements k)) Y →
      (∑ e ∈ Y,localPrices pw k kw e.1 e.2) ≤ ∑ e ∈ out,localPrices pw k kw e.1 e.2)
    (bounds : ∀ i, m i < 2^(edges (k i)).length)
    (forests : ∀ i, linear (k i) (m i) = true) (twice : ∀ v, demandAt p plain k label m v = 2) :
    ((2 * baseScore pw plain k kw m) ≤ ∑ e ∈ out, localPrices pw k kw e.1 e.2) ∧
    ∀ i, check (k i) (decode (k i) (restrict out (some i))) = true := by
  obtain ⟨f,score⟩ := lift_catalogue p plain k label pw kw m bounds forests twice
  refine ⟨score ▸ optimal _ f,fun i => ?_⟩
  apply decode_valid
  have factor : Feasible (OrdinaryCoverAssembly.graph (components p k label))
      (demand (requirements k)) (select (restrict out)) := by rwa [select_restrict]
  intro a
  have h := ((feasible_iff ..).mp factor).2 (some i) a
  change load (mapped (k i) (label i)) _ (.inr a) = _ at h
  rwa [named_aux] at h

/-- The city-level graph degree is exactly the number of decoded plain
edges and selected original ports at that city. -/
theorem decoded_cities (p : Ends V P) (k : I → Kite) (label : I → Fin 4 → V)
    (out : Finset (Σ o : Option I, Tags P o))
    (valid : Feasible (OrdinaryCoverAssembly.graph (components p k label)) (demand (requirements k)) out)
    (v : V) :
    load p (restrict out none) v + (∑ i, ∑ u : Fin 4, if label i u=v then
      count (selected (restrict out (some i))) (rowTags (k i) (.inl u)) else 0) = 2 := by
  have f : Feasible (OrdinaryCoverAssembly.graph (components p k label)) (demand (requirements k))
      (select (restrict out)) := by rwa [select_restrict]
  have h := ((feasible_iff ..).mp f).1 v
  rw [Fintype.sum_option] at h
  change load (components p k label none) _ (.inl v) +
      (∑ i, load (mapped (k i) (label i)) _ (.inl v)) = 2 at h
  simpa only [plainLoad,named_city,row_load _ (.inl _) _ (by simp)] using h

/-- A feasible assembled factor meets every local auxiliary demand. -/
theorem decoded_auxiliary (p : Ends V P) (k : I → Kite) (label : I → Fin 4 → V)
    (out : Finset (Σ o : Option I, Tags P o))
    (valid : Feasible (OrdinaryCoverAssembly.graph (components p k label)) (demand (requirements k)) out)
    (i : I) (a : Fin 18) :
    load (OrdinaryCoverGraph.graph (k i)) (restrict out (some i)) (.inr a) = auxDemand (k i) a := by
  have f : Feasible (OrdinaryCoverAssembly.graph (components p k label)) (demand (requirements k))
      (select (restrict out)) := by rwa [select_restrict]
  have h := ((feasible_iff ..).mp f).2 (some i) a
  change load (mapped (k i) (label i)) _ (.inr a) = _ at h
  rwa [named_aux] at h

/-- An arbitrary global feasible factor decodes to the local parity and
upper bounds of Definition 1, independently of its objective. -/
theorem decoded_caps (p : Ends V P) (k : I → Kite) (label : I → Fin 4 → V)
    (out : Finset (Σ o : Option I, Tags P o))
    (valid : Feasible (OrdinaryCoverAssembly.graph (components p k label)) (demand (requirements k)) out)
    (i : I) :
    let s := decode (k i) (restrict out (some i))
    count s.out (slots (k i)) + 2 * count s.mate (ix (k i)) =
      (match k i with | .triangle => 4 | .square => 6) := by
  have cov := decoded_auxiliary p k label out valid i
  have localCap (s : Kite) (X : Finset Tag) :
      (∀ a, load (OrdinaryCoverGraph.graph s) X (.inr a) = auxDemand s a) →
      count (decode s X).out (slots s) + 2 * count (decode s X).mate (ix s) =
        (match s with | .triangle => 4 | .square => 6) := by
    cases s <;> intro h <;> exact decoded_half_count _ X h
  exact localCap (k i) (restrict out (some i)) cov

/-- Reading off just plain edges and selected ports preserves the
objective in doubled units. -/
theorem decoded_score (pw : P → ℚ) (k : I → Kite) (kw : I → Fin 6 → ℚ)
    (out : Finset (Σ o : Option I, Tags P o)) :
    (∑ e ∈ out, localPrices pw k kw e.1 e.2) =
      2 * (∑ e ∈ restrict out none, pw e) +
      ∑ i, relaxedWeight (k i) (kw i) (restrict out (some i)) := by
  conv_lhs => rw [← select_restrict out,weight_glue,Fintype.sum_option]
  change (∑ e ∈ restrict out none, 2 * pw e) +
      (∑ i, ∑ t ∈ restrict out (some i), edgePrice (k i) (kw i) t) = _
  rw [mul_sum]
  congr 1
  apply sum_congr rfl
  intro i _
  exact decoded_weight (k i) (kw i) (restrict out (some i))

end OrdinaryCoverCatalogue

#print axioms OrdinaryCoverCatalogue.lift_catalogue
#print axioms OrdinaryCoverCatalogue.maximum_relaxed

#print axioms OrdinaryCoverCatalogue.decoded_cities
#print axioms OrdinaryCoverCatalogue.decoded_caps
#print axioms OrdinaryCoverCatalogue.decoded_score

#print axioms OrdinaryCoverCatalogue.decoded_auxiliary
