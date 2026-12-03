import OrdinaryKiteCycles
import OrdinaryFactor

/-! Theorem 2 of DMPR, in the notation of the executable list-based
construction. Any optimum perfect b-matching of the concrete auxiliary
graph supplies the stated relaxed cover and dominates every actual tour. -/
namespace OrdinaryRelaxedCover
open OrdinaryKiteCycles OrdinaryKiteCatalogue OrdinaryCoverCatalogue OrdinaryCoverAssembly
open OrdinaryCoverGadgets OrdinaryCoverGraph OrdinaryCoverDecode OrdinaryTourLift OrdinaryConstruction
open OrdinaryColors OrdinaryDual PathSplice TourAlgorithm Finset
open scoped BigOperators

/-- Only the disjoint cycles and the Boolean marks for the problematic
cycles are input to this part of the ordinary construction. -/
structure Data (n : Nat) where
  large : 4<n
  cycles : List (List (Fin n))
  mark : Fin cycles.length → Bool
  unique : cycles.flatten.Nodup

variable {n : Nat}

def matched (matching : List Edge) (a b : Fin n) : Bool :=
  matching.any (fun e => edge e.1 e.2 == edge a.val b.val)

/-- Rotate a triangle so its external matching edge is incident to vertex
zero, as required by the two auxiliary groups in Section 3. -/
def align (matching : List Edge) : List (Fin n) → List (Fin n)
  | [a,b,c] =>
    if matched matching a b then [c,a,b]
    else if matched matching a c then [b,c,a]
    else [a,b,c]
  | vs => vs

private theorem aligned_perm (m : List Edge) (vs : List (Fin n)) : (align m vs).Perm vs := by
  match vs with
  | [] | [_] | [_,_] | _::_::_::_::_ => exact .refl _
  | [a,b,c] =>
    simp only [align]
    split_ifs
    · exact List.perm_append_comm (l₁ := [c]) (l₂ := [a,b])
    · exact List.perm_append_comm (l₁ := [b,c]) (l₂ := [a])
    · exact .refl _

/-- If the original matching has an internal triangle edge, its two
endpoints are the last two local vertices after rotation. For a perfect
matching of distinct cities this leaves its unique foot in slot zero. -/
theorem triangle_foot (m : List Edge) (a b c : Fin n)
    (internal : matched m a b = true ∨ matched m a c = true ∨ matched m b c = true) :
    ∃ u v w, align m [a,b,c] = [u,v,w] ∧ matched m v w = true := by
  have swap : matched m c a = matched m a c := by simp [matched,edge,min_comm,max_comm]
  by_cases ab : matched m a b = true
  · exact ⟨c,a,b,by simp [align,ab],ab⟩
  · by_cases ac : matched m a c = true
    · exact ⟨b,c,a,by simp [align,ab,ac],swap.trans ac⟩
    · exact ⟨a,b,c,by simp [align,ab,ac],(internal.resolve_left ab).resolve_left ac⟩

private theorem aligned_disjoint (m : List Edge) (cs : List (List (Fin n))) :
    ((cs.map (align m)).flatten).Perm cs.flatten := by
  induction cs with
  | nil => exact .refl _
  | cons c cs ih => exact (aligned_perm m c).append ih

/-- Source classification for an original cycle cover and a list of the
matching's normalized city pairs. A triangle needs one internal matching
edge and a square needs two, whether sides or diagonals. -/
def ofMatching (large : 4<n) (cycles : List (List (Fin n))) (unique : cycles.flatten.Nodup)
    (matching : List Edge) : Data n :=
  let ordered := cycles.map (align matching)
  ⟨large,ordered,fun i =>
    let vs := (ordered.get i).map Fin.val
    let inside := (matching.filter (fun e => e.1 ∈ vs ∧ e.2 ∈ vs)).length
    (vs.length == 3 && inside == 1) || (vs.length == 4 && inside == 2), (aligned_disjoint matching cycles).nodup_iff.mpr unique⟩

abbrev K (d : Data n) := Index d.cycles d.mark
abbrev shape (d : Data n) := kind d.cycles d.mark
abbrev city (d : Data n) := label d.large d.cycles d.mark
abbrev P (d : Data n) := Plain (shape d) (city d)
abbrev plain (d : Data n) := plainGraph (shape d) (city d)
abbrev TagSet (d : Data n) := Finset (Σ o : Option (K d), Tags (P d) o)
abbrev network (d : Data n) := OrdinaryCoverAssembly.graph (components (plain d) (shape d) (city d))
abbrev required (d : Data n) := demand (V := Fin n) (requirements (shape d))
abbrev price (d : Data n) (w : Weights) := localPrices (OrdinaryCoverOutput.charge w ∘ plainEdge (plain d))
    (shape d) (fun i => OrdinaryCoverOutput.charge w ∘ kiteEdge (shape d i) (city d i))
def value (d : Data n) (w : Weights) (X : TagSet d) := ∑ e ∈ X, price d w e.1 e.2

private def enumeration (T : Type) [Fintype T] [LinearOrder T] := (univ : Finset T).sort (·≤·)

private def pairOrder (d : Data n) : LinearOrder (P d) :=
  LinearOrder.lift' (fun a : P d => toLex a.val) (fun _ _ h => Subtype.ext (toLex.injective h))

def indices (d : Data n) := enumeration (K d)
def plains (d : Data n) := @enumeration (P d) inferInstance (pairOrder d)

def materialize (d : Data n) (X : TagSet d) (a b : K d → List (Fin 6))
    (cover matching : List Edge) (classes : List Forest) : Output :=
  OrdinaryCoverOutput.output (plain d) (shape d) (city d) (indices d) (plains d) X a b cover matching classes

/-- The city conditions and kite restrictions use only feasibility. -/
theorem valid (d : Data n) (X : TagSet d) (ok : Feasible (network d) (required d) X) :
    (∀ v, load (plain d) (restrict X none) v + (∑ i, ∑ u : Fin 4, if city d i u=v then
      count (selected (restrict X (some i))) (rowTags (shape d i) (.inl u)) else 0) = 2) ∧
    (∀ i, let hs := OrdinaryCoverGraph.decode (shape d i) (restrict X (some i))
      count hs.out (slots (shape d i)) + 2 * count hs.mate (ix (shape d i)) =
        (match shape d i with | .triangle => 4 | .square => 6)) :=
  ⟨decoded_cities _ _ _ _ ok,decoded_caps _ _ _ _ ok⟩

/-- Each original tour embeds with exactly twice its price. There is no
incidence or edge-catalogue hypothesis in this interface. -/
theorem embed (d : Data n) (w : Weights) (sym : ∀ i j, w i j=w j i) (t : Tour (List.range n)) :
    ∃ Y : TagSet d, Feasible (network d) (required d) Y ∧ value d w Y = 2*(cycleCost w t.val : ℚ) :=
  lift_tour _ _ _ (catalogue d.large d.cycles d.mark d.unique)
    (label_injective d.large d.cycles d.mark d.unique) d.large w sym t

/-- Exact decoding for any split subsequently required by the exchange
construction. All three bags contain pairs of original city labels. -/
theorem account (d : Data n) (w : Weights) (X : TagSet d) (a b : K d → List (Fin 6))
    (partition : ∀ i, (a i ++ b i).Perm (single (shape d i) (restrict X (some i))))
    (cover matching : List Edge) (classes : List Forest) :
    let o := materialize d X a b cover matching classes
    value d w X = ((2*edgeWeight w o.whole + edgeWeight w o.leftHalves + edgeWeight w o.rightHalves : Int) : ℚ) := by
  apply OrdinaryCoverOutput.decode _ _ _ _ _ (sort_nodup _ _) (sort_toFinset _ _) _ _ _ X a b partition
  · letI := pairOrder d
    exact sort_nodup _ _
  · letI := pairOrder d
    exact sort_toFinset _ _

/-- A maximum-weight feasible constrained factor yields a valid relaxed
cover. In particular its concrete decoded whole and half edge bags
dominate every tour, for symmetric weights of either sign and every
partition of the single edges. -/
theorem dominates (d : Data n) (w : Weights) (sym : ∀ i j, w i j=w j i) (X : TagSet d)
    (ok : Feasible (network d) (required d) X)
    (best : ∀ Y : TagSet d, Feasible (network d) (required d) Y → value d w Y ≤ value d w X)
    (a b : K d → List (Fin 6)) (partition : ∀ i, (a i ++ b i).Perm (single (shape d i) (restrict X (some i))))
    (cover matching : List Edge) (classes : List Forest) :
    let o := materialize d X a b cover matching classes
    (∀ i, let hs := OrdinaryCoverGraph.decode (shape d i) (restrict X (some i))
      count hs.out (slots (shape d i)) ≤ (match shape d i with | .triangle => 4 | .square => 6) ∧
      count hs.out (slots (shape d i)) % 2 = 0) ∧
    (∀ t : Tour (List.range n), 2*cycleCost w t.val ≤
      2*edgeWeight w o.whole + edgeWeight w o.leftHalves + edgeWeight w o.rightHalves) := by
  constructor
  · intro i
    have cap := (valid d X ok).2 i
    cases h : shape d i <;> simp only [h] at cap ⊢ <;> omega
  · intro t
    obtain ⟨Y,f,eq⟩ := embed d w sym t
    have bound := best Y f
    rw [eq,account d w X a b partition cover matching classes] at bound
    exact_mod_cast bound

/-- Use the lexicographically ordered local edge slots to split each
kite's singly selected edges into equally large complementary lists. -/
def rounded (d : Data n) (X : TagSet d) (cover matching : List Edge) (classes : List Forest) : Output :=
  materialize d X (fun i => z₁ (shape d i) (restrict X (some i)))
    (fun i => z₂ (shape d i) (restrict X (some i))) cover matching classes

set_option maxHeartbeats 1500000 in
/-- Only one exact maximum-weight *ordinary* perfect matching is required
to get the tour-dominating weight certificate. The later exchange step may
choose different partitions via 'dominates'. -/
theorem matching_dominates (d : Data n) (w : Weights) (sym : ∀ i j, w i j=w j i)
    (M : OrdinaryFactor.Perfect (network d) (required d))
    (best : ∀ T : OrdinaryFactor.Perfect (network d) (required d),
      OrdinaryFactor.matchingWeight (fun e => price d w e.1 e.2) T ≤
      OrdinaryFactor.matchingWeight (fun e => price d w e.1 e.2) M)
    (cover matching : List Edge) (classes : List Forest) (t : Tour (List.range n)) :
    let o := rounded d (OrdinaryFactor.chosen M) cover matching classes
    2*cycleCost w t.val ≤ 2*edgeWeight w o.whole + edgeWeight w o.leftHalves + edgeWeight w o.rightHalves := by
  obtain ⟨ok,maximal⟩ := OrdinaryFactor.max_weight_factor (G := network d) (b := required d) (fun e => price d w e.1 e.2) M best
  let X : TagSet d := OrdinaryFactor.chosen M
  let a i := z₁ (shape d i) (restrict X (some i))
  let b i := z₂ (shape d i) (restrict X (some i))
  have split (i : K d) : (a i ++ b i).Perm (single (shape d i) (restrict X (some i))) := by
    change ((single _ _).take _ ++ (single _ _).drop _).Perm _
    rw [List.take_append_drop]
  exact (dominates d w sym X ok maximal a b split cover matching classes).2 t

set_option maxHeartbeats 1500000 in
/-- The matching primitive always receives an instance with a perfect
matching. This finite maximum argument proves existence independently
of a particular polynomial-time implementation of matching. -/
theorem maximum_exists (d : Data n) (w : Weights) (sym : ∀ i j, w i j=w j i) :
    ∃ M : OrdinaryFactor.Perfect (network d) (required d),
      ∀ T : OrdinaryFactor.Perfect (network d) (required d),
        OrdinaryFactor.matchingWeight (fun e => price d w e.1 e.2) T ≤
        OrdinaryFactor.matchingWeight (fun e => price d w e.1 e.2) M := by
  classical
  let all : Finset (TagSet d) := univ.filter (Feasible (network d) (required d))
  have mem (X : TagSet d) : X ∈ all ↔ Feasible (network d) (required d) X := by simp [all]
  obtain ⟨Y,fy,_⟩ := embed d w sym ⟨List.range n,List.Perm.refl _⟩
  obtain ⟨X,hx,best⟩ := exists_max_image all (value d w) ⟨Y,(mem Y).mpr fy⟩
  obtain ⟨M,chosen⟩ := (OrdinaryFactor.feasible_iff (network d) (required d) X).mp ((mem X).mp hx)
  refine ⟨M,fun T => ?_⟩
  simp only [OrdinaryFactor.matchingWeight_eq,chosen]
  exact best (OrdinaryFactor.chosen T) ((mem _).mpr (OrdinaryFactor.projection T))

/-- Existence version of Theorem 2. A single decoded cover works
simultaneously for all original tours. -/
theorem exists_cover (d : Data n) (w : Weights) (sym : ∀ i j, w i j=w j i)
    (cover matching : List Edge) (classes : List Forest) :
    ∃ X : TagSet d, Feasible (network d) (required d) X ∧
      ∀ t : Tour (List.range n), let o := rounded d X cover matching classes
        2*cycleCost w t.val ≤ 2*edgeWeight w o.whole + edgeWeight w o.leftHalves + edgeWeight w o.rightHalves := by
  obtain ⟨M,best⟩ := maximum_exists d w sym
  exact ⟨OrdinaryFactor.chosen M,OrdinaryFactor.projection M,
    matching_dominates d w sym M best cover matching classes⟩

abbrev Cities (d : Data n) := Fin n ⊕ Σ o : Option (K d), Aux o
abbrev Edges (d : Data n) := Σ o : Option (K d), Tags (P d) o

private theorem kites_le (d : Data n) : Fintype.card (K d) ≤ n := by
  let f (i : K d) := city d i 0
  have act (i : K d) : (0 : Fin 4).val < order (shape d i) := by cases shape d i <;> decide
  have inj : Function.Injective f := fun i j h =>
    disjoint d.large d.cycles d.mark d.unique i j 0 0 (act i) (act j) h
  simpa using Fintype.card_le_of_injective f inj

private theorem edges_bound (d : Data n) : Fintype.card (Edges d) ≤ n*n+34*n := by
  have cp : Fintype.card (P d) ≤ n*n := by
    exact (Fintype.card_subtype_le _).trans_eq (by simp)
  have cq := kites_le d
  rw [Fintype.card_sigma,Fintype.sum_option]
  change Fintype.card (P d) + (∑ _ : K d, Fintype.card (Fin 34)) ≤ _
  simp only [Fintype.card_fin,sum_const,card_univ,nsmul_eq_mul,Nat.cast_id]
  omega

private theorem cities_bound (d : Data n) : Fintype.card (Cities d) ≤ 19*n := by
  have cq := kites_le d
  rw [Fintype.card_sum,Fintype.card_sigma,Fintype.sum_option]
  change Fintype.card (Fin n) + (Fintype.card Empty + ∑ _ : K d, Fintype.card (Fin 18)) ≤ _
  simp only [Fintype.card_fin,Fintype.card_empty,zero_add,sum_const,card_univ,nsmul_eq_mul,Nat.cast_id]
  omega

/-- The auxiliary graph solved by the ordinary perfect-matching primitive
has quadratic order in the number of input cities, including all padding. -/
theorem matching_order (d : Data n) :
    Fintype.card (OrdinaryFactor.Node (required d) (Edges d)) ≤ 2*n*n + 106*n := by
  have cities := cities_bound d
  have edges := edges_bound d
  have per (v : Cities d) : required d v ≤ 2 := by
    rcases v with v|⟨o,q⟩
    · exact le_rfl
    · cases o with
      | none => exact nomatch q
      | some i =>
        change auxDemand (shape d i) q ≤ 2
        unfold auxDemand
        split_ifs <;> decide
  have cap := Finset.sum_le_sum (s:= (univ : Finset (Cities d))) (g:=fun _ => 2) (fun v _ => per v)
  simp only [sum_const,card_univ,nsmul_eq_mul,Nat.cast_id] at cap
  rw [OrdinaryFactor.gadget_order]
  nlinarith

end OrdinaryRelaxedCover
#print axioms OrdinaryRelaxedCover.valid
#print axioms OrdinaryRelaxedCover.embed
#print axioms OrdinaryRelaxedCover.account
#print axioms OrdinaryRelaxedCover.dominates

#print axioms OrdinaryRelaxedCover.matching_dominates

#print axioms OrdinaryRelaxedCover.matching_order

#print axioms OrdinaryRelaxedCover.maximum_exists
#print axioms OrdinaryRelaxedCover.exists_cover

#print axioms OrdinaryRelaxedCover.triangle_foot
