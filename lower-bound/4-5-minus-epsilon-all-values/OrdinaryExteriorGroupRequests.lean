import OrdinaryExteriorTriangleGroups
import OrdinaryExteriorTriangleSlack

/-! Count simultaneous requests at the two ends of each triangle side
from the external occurrences and the distinct groups of every colour. -/
namespace OrdinaryExteriorGroupRequests
open OrdinaryFactor OrdinaryInitialOptimization OrdinaryInitialPipeline OrdinaryRelaxedCover
  OrdinarySourceTightQuotient OrdinarySourceForestDensity OrdinarySourceTightSets OrdinarySourceOrientation
  OrdinarySourceTightPacking OrdinaryTightRainbowRequests OrdinaryTightKiteGuarantee OrdinaryFiveSimpleSource
  OrdinaryColors TourAlgorithm Finset
open OrdinaryUncoveredRimSource (innerBag)
open OrdinaryExteriorThroughPorts (pins pins_length)
open OrdinaryExteriorTriangleQuota (City Color)
open OrdinaryExteriorTriangleQuotaPrice (labelsReq side city forced)
open OrdinaryExteriorTriangleGroups (groupAt edge_group_at)
open OrdinaryTightRainbowExternal (degree)
open private sum_bound from OrdinaryTightRainbowRequests
open scoped BigOperators
variable {n : Nat}
attribute [local instance 2000] instBEqOfDecidableEq

/-- The city at each end of the side opposite index `j`. -/
abbrev left (a b c : Nat) (j : City) := city a b c (j+1)
abbrev right (a b c : Nat) (j : City) := city a b c (j+2)

def asking (a b c : Nat) (U : Finset (Fin n)) (ext : Palette) (j : City) :=
  univ.filter (fun i => labelsReq a b c (fun t => pins U (ext t)) i=univ.erase j)

theorem both (a b c : Nat) (U : Finset (Fin n)) (ext : Palette) (j : City) (i : Color)
    (hi : i∈asking a b c U ext j) : left a b c j∈pins U (ext i) ∧ right a b c j∈pins U (ext i) := by
  have same := (mem_filter.mp hi).2
  have diff : ∀j : City,j+1≠j ∧ j+2≠j := by decide
  have atCity (x : City) (off : x≠j) : city a b c x∈pins U (ext i) := by
    have hx : x∈labelsReq a b c (fun i => pins U (ext i)) i := same ▸ mem_erase.mpr ⟨off,mem_univ _⟩
    exact (mem_filter.mp hx).2
  exact ⟨atCity _ (diff j).1,atCity _ (diff j).2⟩

private theorem apart (a b c : Nat) (nd : [a,b,c].Nodup) (j : City) : left a b c j≠right a b c j := by
  obtain ⟨ab,ac,bc⟩ : a≠b ∧ a≠c ∧ b≠c := by simpa [and_assoc] using nd
  fin_cases j <;> first | exact ab | exact bc | exact Ne.symm ac

/-- If the two different cities have one group, no colour requests both. -/
theorem pair_zero (a b c : Nat) (nd : [a,b,c].Nodup) (U : Finset (Fin n)) (ext : Palette) (g : Nat → Nat)
    (fresh : ∀i,((endpoints (ext i)).map g).Nodup) (j : City) (same : g (left a b c j)=g (right a b c j)) :
    (asking a b c U ext j).card=0 := by
  apply card_eq_zero.mpr
  apply eq_empty_of_forall_not_mem
  intro i hi
  obtain ⟨L,R⟩ := both a b c U ext j i hi
  exact apart a b c nd j (List.inj_on_of_nodup_map (fresh i) (List.mem_filter.mp L).1 (List.mem_filter.mp R).1 same)

/-- A colour asking for two ends uses a physical external occurrence
at each one, even when the external edge list contains parallel copies. -/
theorem pair_bound (a b c : Nat) (U : Finset (Fin n)) (ext : Palette) (E : List Edge)
    (bill : ((List.finRange 5).flatMap ext).Perm E) (j : City) :
    (asking a b c U ext j).card≤min ((endpoints E).count (left a b c j)) ((endpoints E).count (right a b c j)) := by
  have charge (v : Nat) (paid : ∀i∈asking a b c U ext j,v∈pins U (ext i)) : (asking a b c U ext j).card≤(endpoints E).count v := by
    let f := fun i => (endpoints (ext i)).count v
    have sum (xs : List Color) : (endpoints (xs.flatMap ext)).count v=(xs.map f).sum := by
      induction xs with
      | nil => rfl
      | cons i xs ih => simpa only [List.flatMap_cons,endpoints,List.flatMap_append,List.count_append,List.map_cons,List.sum_cons] using congrArg (f i+·) ih
    have perm := (bill.flatMap_right (fun e => [e.1,e.2])).count_eq v
    change (endpoints ((List.finRange 5).flatMap ext)).count v=(endpoints E).count v at perm
    rw [←perm,sum]
    exact sum_bound _ f (fun i hi => List.count_pos_iff.mpr (List.mem_filter.mp (paid i hi)).1)
  exact le_min (charge _ (fun i hi => (both a b c U ext j i hi).1)) (charge _ (fun i hi => (both a b c U ext j i hi).2))

/-- The raw pair count need never be supplied to the Hall criterion. -/
theorem forced_of_bounds (a b c : Nat) (nd : [a,b,c].Nodup) (U : Finset (Fin n)) (ext : Palette)
    (g : Nat → Nat) (fresh : ∀i,((endpoints (ext i)).map g).Nodup) (E I : List Edge)
    (bill : ((List.finRange 5).flatMap ext).Perm E) (bounds : ∀j : City,g (left a b c j)=g (right a b c j) ∨
      min ((endpoints E).count (left a b c j)) ((endpoints E).count (right a b c j))≤5-I.count (side a b c j)) :
    forced a b c (fun i => pins U (ext i)) I := by
  intro j
  change (asking a b c U ext j).card≤_
  rcases bounds j with eq|counts
  · rw [pair_zero a b c nd U ext g fresh j eq]; exact Nat.zero_le _
  · exact (pair_bound a b c U ext E bill j).trans counts

private theorem double_count (a b c : Nat) (nd : [a,b,c].Nodup) (U : Finset (Fin n)) (ext : Palette) (E : List Edge)
    (bill : ((List.finRange 5).flatMap ext).Perm E) (j : City) : 2*(asking a b c U ext j).card≤(pins U E).length := by
  let S := asking a b c U ext j; let f := fun i => (pins U (ext i)).length
  have two (i : Color) (hi : i∈S) : 2≤f i := by
    obtain ⟨x,y⟩ := both a b c U ext j i hi
    have distinct : [left a b c j,right a b c j].Nodup := by simp [apart a b c nd j]
    exact (distinct.subperm (show [left a b c j,right a b c j]⊆pins U (ext i) from by simpa using And.intro x y)).length_le
  have sum (xs : List Color) : (pins U (xs.flatMap ext)).length=(xs.map f).sum := by
    induction xs with
    | nil => rfl
    | cons i xs ih => simpa only [List.flatMap_cons,pins,endpoints,List.flatMap_append,List.filter_append,List.length_append,List.map_cons,List.sum_cons] using congrArg (f i+·) ih
  have perm := ((bill.flatMap_right (fun e => [e.1,e.2])).filter (fun v => decide (v∈labels U))).length_eq
  change (pins U ((List.finRange 5).flatMap ext)).length=(pins U E).length at perm
  rw [←perm,sum,←List.ofFn_eq_map,List.sum_ofFn]
  calc
    _ = ∑ _i∈S,(2:Nat) := by simp [S,Nat.mul_comm]
    _ ≤ ∑i∈S,f i := sum_le_sum two
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.zero_le _)

variable (h : 5≤n) (c : First n 2) (m : First n 1) (x : Third (relaxed h c m)) (w : Weights)
    (u v z : Fin n) (hr : [u,v,z]∈cyclesOf c) (B : Family n) (sep : Separate B) (hu : [u,v,z].toFinset∈B)
    (ext : Palette) (bill : ((List.finRange 5).flatMap ext).Perm (connecting B (physicalBag h c m x w)))
include hr sep hu bill

/-- Four-copy contraction and at most five incidences of this block
suffice for all three Hall pair inequalities. -/
theorem forced_at_four (fresh : ∀i,((endpoints (ext i)).map (groupAt 4 B (physicalBag h c m x w))).Nodup)
    (few : degree [u,v,z].toFinset (connecting B (physicalBag h c m x w))≤5) :
    forced u v z (fun i => pins [u,v,z].toFinset (ext i)) (innerBag (physicalBag h c m x w) [u,v,z].toFinset) := by
  let U := [u,v,z].toFinset; let H := physicalBag h c m x w; let E := connecting B H; let I := innerBag H U
  have base := (List.nodup_flatten.mp (cyclesOf_unique c)).1 [u,v,z] hr
  have nd : [u.val,v.val,z.val].Nodup := base.map Fin.val_injective
  have size : U.card=3 := List.toFinset_card_of_nodup base
  intro j
  change (asking u v z U ext j).card≤5-I.count (side u v z j)
  by_cases high : 4≤I.count (side u v z j)
  · have same := edge_group_at 4 (by decide) h c m x w B sep U hu size (left u v z j) (right u v z j) high
    rw [pair_zero _ _ _ nd U ext _ fresh j same]; exact Nat.zero_le _
  · have bound := double_count _ _ _ nd U ext E bill j
    have p := pins_length B U hu E (fun e he => of_decide_eq_true (List.mem_filter.mp he).2)
    change degree U E≤5 at few
    rw [p] at bound; omega

/-- On a saturated triangle, grouping only the fivefold side already
suffices at all prices, with no bound on total exterior degree. -/
theorem tight_fives (fresh : ∀i,((endpoints (ext i)).map (groupAt 5 B (physicalBag h c m x w))).Nodup)
    (room : ∀i,(pins [u,v,z].toFinset (ext i)).length≤2) (tight : Tight (physicalBag h c m x w) [u,v,z].toFinset) :
    OrdinaryChordThreeCutAlgorithm.CanPay (cyclesOf c) (physicalBag h c m x w) w ext [u,v,z].toFinset := by
  let U := [u,v,z].toFinset
  have base := (List.nodup_flatten.mp (cyclesOf_unique c)).1 [u,v,z] hr
  have nd : [u.val,v.val,z.val].Nodup := base.map Fin.val_injective
  have size : U.card=3 := List.toFinset_card_of_nodup base
  apply OrdinaryExteriorTriangleFourCopies.five_only h c m x w u v z hr B hu ext bill tight room
  intro j five
  exact pair_zero _ _ _ nd U ext _ fresh j (edge_group_at 5 (by decide) h c m x w B sep U hu size _ _ five.ge)

/-- Every selected triangle of exterior degree at most five pays with
the four-copy grouping and distinct groups in each colour. -/
theorem physical (nn : ∀u v,0≤w u v)
    (fresh : ∀i,((endpoints (ext i)).map (groupAt 4 B (physicalBag h c m x w))).Nodup)
    (room : ∀i,(pins [u,v,z].toFinset (ext i)).length≤2)
    (few : degree [u,v,z].toFinset (connecting B (physicalBag h c m x w))≤5) :
    OrdinaryChordThreeCutAlgorithm.CanPay (cyclesOf c) (physicalBag h c m x w) w ext [u,v,z].toFinset := by
  apply OrdinaryExteriorTriangleSlack.physical h c m x w nn u v z hr B hu ext bill room
  exact forced_at_four h c m x w u v z hr B sep hu ext bill fresh few

end OrdinaryExteriorGroupRequests
#print axioms OrdinaryExteriorGroupRequests.pair_zero
#print axioms OrdinaryExteriorGroupRequests.pair_bound
#print axioms OrdinaryExteriorGroupRequests.forced_at_four
#print axioms OrdinaryExteriorGroupRequests.tight_fives
#print axioms OrdinaryExteriorGroupRequests.physical
