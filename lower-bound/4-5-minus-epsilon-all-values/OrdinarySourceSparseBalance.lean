import OrdinarySourceCutBalance

/-! A partially met marked cycle containing one selected city contributes
at most one excess incidence. Entire marked cycles contribute zero. -/
namespace OrdinarySourceSparseBalance
open OrdinaryFactor OrdinaryInitialOptimization OrdinaryInitialPipeline OrdinaryRelaxedCover OrdinaryDual
open OrdinaryBalancedCityDegree OrdinarySourceCutBalance OrdinaryFiveSimpleSource OrdinaryColors
open Finset TourAlgorithm
open scoped BigOperators
variable {n : Nat}

/-- Every marked cycle which meets both sides has at most one city in U. -/
def Sparse (d : Data n) (U : Finset (Fin n)) :=
  ∀ i : K d, ((body d i)∩U).Nonempty → ((body d i)\U).Nonempty → ((body d i)∩U).card≤1

theorem degree (d : Data n) (X : TagSet d) (ok : Feasible (network d) (required d) X)
    (side : Bool) (U : Finset (Fin n)) (sparse : Sparse d U) :
    ∑v∈U, roundedDegree d X side v ≤ 2*U.card+partialCount d U := by
  let fee (v : Fin n) := (roundedDegree d X side v : Int)-2
  have one (i : K d) : (∑v∈(body d i)∩U,fee v) ≤
      if ((body d i)∩U).Nonempty ∧ ((body d i)\U).Nonempty then 1 else 0 := by
    by_cases hit : ((body d i)∩U).Nonempty
    · by_cases miss : ((body d i)\U).Nonempty
      · rw [if_pos ⟨hit,miss⟩]
        have bound (v : Fin n) : fee v≤1 := by
          have cap := rounded_degree d X ok [] [] [] side v
          change roundedDegree d X side v≤3 at cap
          dsimp [fee]; omega
        have up : (∑v∈(body d i)∩U, fee v) ≤ (((body d i)∩U).card:Int) := by
          simpa using sum_le_sum (s:=(body d i)∩U) (g:=fun _ => (1:Int)) (fun v _ => bound v)
        have sz := sparse i hit miss
        omega
      · have included := Finset.sdiff_eq_empty_iff_subset.mp (not_nonempty_iff_eq_empty.mp miss)
        rw [if_neg (fun h => miss h.2),Finset.inter_eq_left.mpr included]
        have eq := whole_balance d X ok side i
        have val : (∑v∈body d i,(roundedDegree d X side v:Int))=2*((body d i).card:Int) := by exact_mod_cast eq
        simp only [fee,sum_sub_distrib,sum_const,nsmul_eq_mul]; omega
    · have empty := not_nonempty_iff_eq_empty.mp hit
      simp [hit,empty]
  have signed : (∑v∈U, fee v) ≤ (partialCount d U:Int) := by
    rw [show (∑v∈U,fee v)=_ from decomposition d X ok side U]
    exact (sum_le_sum (fun i _ => one i)).trans_eq (by simp [partialCount,←sum_filter])
  simp only [fee,sum_sub_distrib,sum_const,nsmul_eq_mul] at signed
  have val : (∑v∈U,(roundedDegree d X side v:Int)) ≤ 2*(U.card:Int)+(partialCount d U:Int) := by omega
  exact_mod_cast val

/-- This counts both endpoints of every physical copy in the weighted
choice of rounded sides, for the supplied feasible source factors. -/
theorem physical (h : 5≤n) (c : First n 2) (m : First n 1)
    (x : Perfect (network (relaxed h c m)) (required (relaxed h c m))) (w : Weights) (U : Finset (Fin n))
    (sparse : Sparse (relaxed h c m) U) :
    let d := relaxed h c m
    let R := heavyBag d (chosen x) (edgeList (chosen c)) (edgeList (chosen m)) w
    (∑v∈U,(endpoints R).count v.val) ≤ 2*U.card+partialCount d U := by
  let d := relaxed h c m
  let o := OrdinaryBalancedCityDegree.rounded d (chosen x) (edgeList (chosen c)) (edgeList (chosen m)) []
  change (∑v∈U,(endpoints (o.whole++heavier w o.leftHalves o.rightHalves)).count v.val)≤_
  unfold heavier
  split
  · exact degree d (chosen x) (projection x) true U sparse
  · exact degree d (chosen x) (projection x) false U sparse

end OrdinarySourceSparseBalance
#print axioms OrdinarySourceSparseBalance.degree
#print axioms OrdinarySourceSparseBalance.physical
