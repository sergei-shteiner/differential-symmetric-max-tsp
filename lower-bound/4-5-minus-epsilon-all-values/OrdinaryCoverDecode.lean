import OrdinaryCoverCatalogue

/-! Whole edges and singly selected edges of a relaxed cover. The concrete
split below proves the weight bound and balances the cardinalities in each
kite. The additional orientation requirements in DMPR Lemma 6 are separate. -/
namespace OrdinaryCoverDecode
open OrdinaryCoverGadgets OrdinaryCoverGraph OrdinaryCoverAssembly OrdinaryCoverCatalogue Finset
open scoped BigOperators

def multiplicity (k : Kite) (X : Finset Tag) (e : Fin 6) :=
  count (selected X) (weightedPorts k e)

def allEdges := List.ofFn (id : Fin 6 → Fin 6)

def whole (k : Kite) (X : Finset Tag) := allEdges.filter (fun e => multiplicity k X e == 2)
def single (k : Kite) (X : Finset Tag) := allEdges.filter (fun e => multiplicity k X e == 1)

def z₁ (k : Kite) (X : Finset Tag) := (single k X).take ((single k X).length / 2)
def z₂ (k : Kite) (X : Finset Tag) := (single k X).drop ((single k X).length / 2)

def score (w : Fin 6 → ℚ) (es : List (Fin 6)) := (es.map w).sum

private theorem mult_le (k : Kite) (X : Finset Tag) (e : Fin 6) : multiplicity k X e ≤ 2 := by
  by_cases h : e.val < (edges k).length <;> simp [multiplicity,weightedPorts,h,count,bit] <;> split_ifs <;> omega

private theorem mass (k : Kite) (X : Finset Tag) :
    (allEdges.map (multiplicity k X)).sum = count (selected X) (slots k) := by
  have unfoldAll : allEdges = [0,1,2,3,4,5] := by decide
  rw [unfoldAll]
  cases k
  all_goals
    simp [weightedPorts,multiplicity,count,slots,edges,List.range_succ, Nat.add_assoc,
      show (3 : Fin 6).val = 3 by decide, show (4 : Fin 6).val = 4 by decide,
      show (5 : Fin 6).val = 5 by decide]

private theorem counts {α : Type} (multip : α → Nat) (bounded : ∀ a, multip a ≤ 2) (xs : List α) :
    (xs.map multip).sum = 2 * (xs.filter (fun e => multip e == 2)).length +
      (xs.filter (fun e => multip e == 1)).length := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    have h := bounded a
    rcases (show multip a=0 ∨ multip a=1 ∨ multip a=2 by omega) with z|z|z <;>
      simp [z,ih] <;> omega

/-- Count selected city-side slots before choosing either balanced half. -/
theorem selected_mass (k : Kite) (X : Finset Tag) :
    count (selected X) (slots k) = 2*(whole k X).length + (single k X).length :=
  (mass k X).symm.trans (counts (multiplicity k X) (mult_le k X) allEdges)

private theorem costs {α : Type} (multip : α → Nat) (bounded : ∀ a, multip a ≤ 2) (w : α → ℚ) (xs : List α) :
    (xs.map (fun e => (multip e : ℚ)*w e)).sum =
      2 * ((xs.filter (fun e => multip e == 2)).map w).sum +
          ((xs.filter (fun e => multip e == 1)).map w).sum := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    have h := bounded a
    rcases (show multip a=0 ∨ multip a=1 ∨ multip a=2 by omega) with z|z|z <;>
      simp [z,ih] <;> ring

/-- Each incomplete edge occurs in exactly one part, and the two parts
have the same number of edges in this kite. -/
theorem balanced (k : Kite) (X : Finset Tag)
    (cap : count (selected X) (slots k) + 2 * count (decode k X).mate (ix k) =
      (match k with | .triangle => 4 | .square => 6)) :
    z₁ k X ++ z₂ k X = single k X ∧ (z₁ k X).length = (z₂ k X).length ∧
    (z₁ k X).Disjoint (z₂ k X) := by
  have sumCount := (mass k X).symm.trans (counts (multiplicity k X) (mult_le k X) allEdges)
  change count (selected X) (slots k) = 2*(whole k X).length + (single k X).length at sumCount
  have even : (single k X).length % 2 = 0 := by
    cases k <;> simp only at cap <;> omega
  have join : z₁ k X ++ z₂ k X = single k X := List.take_append_drop ..
  refine ⟨join,?_,?_⟩
  · simp only [z₁,z₂,List.length_take,List.length_drop,inf_eq_min]
    omega
  · apply (List.nodup_append.mp ?_).2.2
    rw [join]
    exact List.Nodup.filter _ (List.nodup_ofFn_ofInjective Function.injective_id)

/-- The weighted sum of the two rounded whole-edge choices equals twice
the original fractional weight, in the doubled units of the gadget graph. -/
theorem partition_score (k : Kite) (w : Fin 6 → ℚ) (X : Finset Tag) :
    relaxedWeight k w X = 2 * score w (whole k X) + score w (z₁ k X) + score w (z₂ k X) := by
  have c := costs (multiplicity k X) (mult_le k X) w allEdges
  simp only [allEdges,List.map_ofFn,List.sum_ofFn,Function.comp_id] at c
  have join : z₁ k X ++ z₂ k X = single k X := List.take_append_drop ..
  have splitScore : score w (single k X) = score w (z₁ k X) + score w (z₂ k X) := by
    rw [←join,score,List.map_append,List.sum_append]; rfl
  change relaxedWeight k w X = 2 * score w (whole k X) + score w (single k X) at c
  rw [c,splitScore]; ring

/-- The accounting is invariant under reordering the two choices, so
the sets can instead be chosen by the exchange-and-orientation algorithm. -/
theorem arbitrary_partition_score (k : Kite) (w : Fin 6 → ℚ) (X : Finset Tag)
    (a b : List (Fin 6)) (partition : (a ++ b).Perm (single k X)) :
    relaxedWeight k w X = 2 * score w (whole k X) + score w a + score w b := by
  have pair : z₁ k X ++ z₂ k X = single k X := List.take_append_drop ..
  have h : (z₁ k X ++ z₂ k X).Perm (a ++ b) := pair ▸ partition.symm
  have eq := (h.map w).sum_eq
  simp only [List.map_append,List.sum_append] at eq
  rw [partition_score]
  unfold score
  linarith

variable {P I : Type} [DecidableEq P] [Fintype P] [DecidableEq I] [Fintype I]

def allWhole (pw : P → ℚ) (k : I → Kite) (kw : I → Fin 6 → ℚ)
    (out : Finset (Σ o : Option I, Tags P o)) :=
  (∑ e ∈ restrict out none, pw e) + ∑ i, score (kw i) (whole (k i) (restrict out (some i)))

/-- The exact identity of Section 4 in doubled units holds for the entire
decoded b-matching and for any partition of its incomplete edges. -/
theorem global_score (pw : P → ℚ) (k : I → Kite) (kw : I → Fin 6 → ℚ)
    (out : Finset (Σ o : Option I, Tags P o)) (a b : I → List (Fin 6))
    (parts : ∀ i, (a i ++ b i).Perm (single (k i) (restrict out (some i)))) :
    (∑ e ∈ out, localPrices pw k kw e.1 e.2) =
      2 * allWhole pw k kw out + (∑ i, score (kw i) (a i)) + ∑ i, score (kw i) (b i) := by
  rw [decoded_score]
  have atKite (i : I) := arbitrary_partition_score (k i) (kw i) (restrict out (some i)) (a i) (b i) (parts i)
  simp only [atKite,Finset.sum_add_distrib,allWhole,mul_add,mul_sum]
  ring

/-- The more valuable of the two global choices has at least the relaxed
cover objective after including every whole edge. This statement applies to
any exact partition of the single edges with the same score identity. -/
theorem heavier (wWhole zOne zTwo relaxed matching opt : ℚ)
    (parts : 2*relaxed = 2*wWhole+zOne+zTwo) (r : opt ≤ relaxed)
    (m : opt ≤ 2*matching) : 3*opt ≤ 2*(matching+wWhole+max zOne zTwo) := by
  have a := le_max_left zOne zTwo
  have b := le_max_right zOne zTwo
  linarith

end OrdinaryCoverDecode

#print axioms OrdinaryCoverDecode.balanced
#print axioms OrdinaryCoverDecode.partition_score
#print axioms OrdinaryCoverDecode.arbitrary_partition_score
#print axioms OrdinaryCoverDecode.global_score
#print axioms OrdinaryCoverDecode.heavier
