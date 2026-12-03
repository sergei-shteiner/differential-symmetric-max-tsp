import OrdinaryExchangeRuns

/-! An integral relaxed cover can be used as the primary cover whenever the
matching gives each cycle all three colours. The oriented rule then uses two
copies of this cover and one matching; no exchange with the original kites
is needed. The twelve-city example has four triangles connected by K₄. -/
namespace OrdinaryRainbowBypass
open OrdinaryColors OrdinaryExchangeRuns PathSplice TourAlgorithm

/-- Return the heaviest of the tours obtained by the three-colour rule,
including the input cyclic order as a candidate. -/
def tour (w : Weights) (vs : List Nat) (cs : List (List Nat)) (m : List Edge)
    (paint : Nat → Color) := finish w vs (path3 paint cs m)

/-- A cover of weight at least H and a perfect matching of weight at least
H/2 give a tour of weight at least 5H/6 under the rainbow condition. -/
theorem five_sixths (w : Weights) (sym : ∀ i j, w i j = w j i)
    (nn : ∀ i j, 0 ≤ w i j) (vs : List Nat) (cs : List (List Nat))
    (m : List Edge) (paint : Nat → Color) (H : Int)
    (spans : cs.flatten.Perm vs) (perfect : (endpoints m).Perm vs)
    (consistent : ∀ e ∈ m, paint e.1 = paint e.2)
    (hit : ∀ c ∈ cs, ∀ k : Color, ∃ a ∈ c, paint a = k)
    (cover : H ≤ edgeWeight w (cs.flatMap circuit))
    (matching : H ≤ 2*edgeWeight w m) :
    (tour w vs cs m paint).Perm vs ∧ 5*H ≤ 6*cycleCost w (tour w vs cs m paint) := by
  obtain ⟨forests,parts⟩ := path3_spec paint cs m (perfect.trans spans.symm) consistent hit
  refine ⟨finish_tour w vs _ (fun f hf => (forests f hf).trans spans),?_⟩
  have charged := all_charge w sym nn vs (path3 paint cs m)
  have len : (path3 paint cs m).length = 3 := rfl
  rw [len] at charged
  change edgeWeight w ((path3 paint cs m).flatMap classEdges) ≤ 3*cycleCost w (tour w vs cs m paint) at charged
  have eq : edgeWeight w _ = edgeWeight w _ := total_perm _ parts
  rw [eq] at charged
  have canon (bag : List Edge) : edgeWeight w (bag.map canonical) = edgeWeight w bag := by
    induction bag with
    | nil => rfl
    | cons e es ih =>
      change w (edge e.1 e.2).1 (edge e.1 e.2).2 + edgeWeight w (es.map canonical) =
        w e.1 e.2 + edgeWeight w es
      rw [edge_score w sym,ih]
  have arc (cycles : List (List Nat)) : (cycles.flatMap directedCycle).map canonical = cycles.flatMap circuit := by
    induction cycles with
    | nil => rfl
    | cons c cs ih => simp only [List.flatMap_cons,List.map_append,canonical_cycle,ih]
  have app (a b : List Edge) : edgeWeight w (a++b) = edgeWeight w a + edgeWeight w b :=
    total_append _ a b
  simp only [app,arc cs,canon m] at charged
  omega

def triangles : List (List Nat) := [[0,3,5], [4,7,9], [8,11,1], [2,6,10]]
def links : List Edge := [(0,1), (2,3), (4,5), (6,7), (8,9), (10,11)]

/-- On the four contracted triangles these colours are the three perfect
matchings of K₄. Each original vertex inherits its matching edge's colour. -/
def paintTwelve (v : Nat) : Color := ⟨(v/2)%3,Nat.mod_lt _ (by decide)⟩

theorem twelve_paint : triangles.flatten.Perm (List.range 12) ∧
    (endpoints links).Perm (List.range 12) ∧
    (∀ e ∈ links, paintTwelve e.1 = paintTwelve e.2) ∧
    (∀ c ∈ triangles, ∀ k : Color, ∃ a ∈ c, paintTwelve a = k) := by decide

/-- The two relaxation bounds suffice on this graph for arbitrary prices.
The comparator is the actual maximum Hamiltonian tour on the twelve cities. -/
theorem twelve_bypass (w : Weights) (sym : ∀ i j, w i j = w j i) (nn : ∀ i j, 0 ≤ w i j)
    (cover : cycleCost w (exact w (List.range 12)).val ≤ edgeWeight w (triangles.flatMap circuit))
    (maxMatching : ∀ bag : List Edge, (endpoints bag).Perm (List.range 12) →
      edgeWeight w bag ≤ edgeWeight w links) :
    (tour w (List.range 12) triangles links paintTwelve).Perm (List.range 12) ∧
    5*cycleCost w (exact w (List.range 12)).val ≤
      6*cycleCost w (tour w (List.range 12) triangles links paintTwelve) := by
  obtain ⟨spans,perfect,consistent,hit⟩ := twelve_paint
  exact five_sixths w sym nn _ _ _ _ _ spans perfect consistent hit cover
    (matching_bound w sym _ (by decide) (by decide) links maxMatching)

end OrdinaryRainbowBypass
#print axioms OrdinaryRainbowBypass.five_sixths
#print axioms OrdinaryRainbowBypass.twelve_paint
#print axioms OrdinaryRainbowBypass.twelve_bypass
