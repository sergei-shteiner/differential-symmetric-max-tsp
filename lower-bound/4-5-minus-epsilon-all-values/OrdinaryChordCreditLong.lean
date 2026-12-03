import OrdinaryChordCreditChoice
import OrdinaryUncoveredLongDegree
import OrdinaryRoundingImproved

/-! On an actual selected long cycle both copies of the initial factor
supply all its rim edges. The resulting surplus pays for chords above
the minimum rim price. -/
namespace OrdinaryChordCreditLong
open OrdinaryFactor OrdinaryInitialOptimization OrdinaryInitialPipeline OrdinaryRelaxedCover
  OrdinarySourceTightQuotient OrdinarySourceForestDensity OrdinarySourceTightSets OrdinarySourceOrientation
  OrdinarySourceTightPacking OrdinaryTightKiteGuarantee OrdinaryFiveSimpleSource OrdinaryColors
  OrdinaryKiteFree TourAlgorithm PathSplice Finset
set_option maxHeartbeats 1000000
open OrdinaryUncoveredRimSource (innerBag)
open OrdinaryChordCredit (Room kept chords)
open private split_bag from OrdinaryChordCredit
open private same_row from OrdinaryUncoveredLongDegree
attribute [local instance 2000] instBEqOfDecidableEq

private theorem multiplied_cap (w : Weights) (es : List Edge) (a b : Int)
    (bound : ∀e∈es,a*w e.1 e.2≤b) : a*edgeWeight w es≤es.length*b := by
  induction es with
  | nil => simp [edgeWeight,total]
  | cons e es ih =>
    have x := bound e (by simp)
    have y := ih (fun q hq => bound q (by simp [hq]))
    change a*(w e.1 e.2+edgeWeight w es) ≤ _
    simp only [mul_add,List.length_cons,Nat.cast_succ,add_mul,one_mul]; omega

/-- The factor (3s-5)/(2s) follows from the actual mass bound and two
copies of every rim edge. Integer inequalities avoid rounding at s=5. -/
theorem room (r : List Nat) (H : List Edge) (w : Weights) (b : Int) (pos : 0≤b)
    (long : 5≤r.length) (mass : H.length≤4*r.length)
    (two : 2*r.length≤(kept r H).length)
    (limit : ∀e∈chords r H,2*(r.length:Int)*w e.1 e.2≤(3*(r.length:Int)-5)*b) :
    Room r H w b := by
  let s : Int := r.length
  let k : Int := (kept r H).length
  let d : Int := (chords r H).length
  have split := (split_bag r H).length_eq
  rw [List.length_append] at split
  have hi : k+d≤4*s := by dsimp [k,d,s]; omega
  have lo : 2*s≤k := by dsimp [k,s]; omega
  have base : 5≤s := by dsimp [s]; omega
  have p := mul_nonneg (show 0≤2*s by omega) (show 0≤4*s-k-d by omega)
  have q := mul_nonneg (show 0≤s-5 by omega) (show 0≤2*s-d by omega)
  have alg : d*(3*s-5)≤(2*s)*(5*s-5-k) := by nlinarith
  have mul := mul_le_mul_of_nonneg_right alg pos
  have sum := multiplied_cap w (chords r H) (2*s) ((3*s-5)*b) limit
  change 2*s*edgeWeight w (chords r H)≤d*((3*s-5)*b) at sum
  have price : edgeWeight w (chords r H)≤(5*s-5-k)*b := by
    exact (le_of_mul_le_mul_left (a:=2*s) (by nlinarith only [sum,mul]) (by omega))
  unfold Room
  have cap : (((5*(r.length-1):Nat):Int)-((kept r H).length:Int))=5*s-5-k := by
    dsimp [s,k]; omega
  rw [cap,mul_comm b]; exact price

private theorem sameCircuit (t : List Nat) : OrdinaryCoverTour.cycleEdges t=circuit t := by cases t <;> rfl

variable {n : Nat} (h : 5≤n) (c : First n 2) (m : First n 1)
  (x : Third (relaxed h c m)) (w : Weights) (r : List (Fin n)) (hr : r∈cyclesOf c)
include hr

theorem doubled (long : 3≤r.length) :
    2*r.length≤(kept (r.map Fin.val) (innerBag (physicalBag h c m x w) r.toFinset)).length := by
  let C := edgeList (chosen c)
  let es : List Edge := circuit (r.map Fin.val)
  let U := r.toFinset
  have ndR := (List.nodup_flatten.mp (cyclesOf_unique c)).1 r hr
  have simple : es.Nodup := by
    change (circuit _).Nodup; rw [←sameCircuit]
    exact OrdinaryCoverTour.simple_cycle _ (ndR.map Fin.val_injective) (by simpa)
  have sub : es ⊆ C := fun _ h => (cyclesOf_edges c).mem_iff.mp (List.mem_flatMap.mpr ⟨r,hr,h⟩)
  have fe (e : Edge) (he : e∈es) : OrdinarySourceTightPacking.inside U e=true := by
    have supp := OrdinaryRoundingImproved.city_support (r.map Fin.val) _ (fun _ a => a) e he
    have lbl (a) (ha : a∈r.map Fin.val) : a∈labels U := by
      obtain ⟨v,hv,rfl⟩ := List.mem_map.mp ha
      exact Finset.mem_image.mpr ⟨v,List.mem_toFinset.mpr hv,rfl⟩
    exact decide_eq_true ⟨lbl _ supp.1,lbl _ supp.2⟩
  let row : List Edge := kept (r.map Fin.val) (C.filter (OrdinarySourceTightPacking.inside U))
  have retained : es.Subperm row := by
    apply simple.subperm
    intro e he
    unfold row kept
    apply List.mem_filter.mpr
    constructor
    · exact List.mem_filter.mpr ⟨sub he,fe e he⟩
    · simpa only [decide_eq_true_eq] using he
  have sz : es.length=r.length := by simpa [es] using cover_length [r.map Fin.val]
  have once := retained.length_le
  rw [sz] at once
  let M := edgeList (chosen m); let R := heavyBag (relaxed h c m) (chosen x) C M w
  change 2*r.length ≤ (kept (r.map Fin.val) ((C++C++M++M++R).filter (OrdinarySourceTightPacking.inside U))).length
  simp only [kept,List.filter_append,List.length_append]
  dsimp only [row,kept] at once; omega

/-- Local budget for a genuine initial cycle. Feasibility of the three
matchings suffices. No comparison to an optimal tour appears in the hypotheses. -/
theorem physical (long : 5≤r.length) (b : Int) (pos : 0≤b)
    (floor : ∀e∈circuit (r.map Fin.val),b≤w e.1 e.2)
    (limit : ∀e∈chords (r.map Fin.val) (innerBag (physicalBag h c m x w) r.toFinset),
      2*(r.length:Int)*w e.1 e.2≤(3*(r.length:Int)-5)*b) :
    OrdinaryChordCreditChoice.Budget (physicalBag h c m x w) r.toFinset (r.map Fin.val) w := by
  have nd := (List.nodup_flatten.mp (cyclesOf_unique c)).1 r hr
  have size := List.toFinset_card_of_nodup nd
  have pm : (r.map Fin.val).Perm (towns r.toFinset) :=
    (((r.toFinset.sort_perm_toList (·≤·)).trans (List.toFinset_toList nd)).symm).map _
  have mass := (OrdinarySourcePhysicalDensity.physical h c m x w r.toFinset (by omega)).1
  change (innerBag (physicalBag h c m x w) r.toFinset).length ≤ 4*r.toFinset.card at mass
  rw [size] at mass
  refine ⟨by simpa using (by omega : 3≤r.length),pm,?_,b,floor,?_⟩
  · intro v hv
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hv
    exact (OrdinaryUncoveredLongDegree.physical h c m x w r hr long q hq).le
  · apply room _ _ w b pos (by simpa) (by simpa using mass)
      (by simpa using doubled h c m x w r hr (by omega))
    simpa using limit

/-- Starting at ten cities a uniform 25% premium on each chord is affordable. -/
theorem quarter (long : 10≤r.length) (b : Int) (pos : 0≤b)
    (floor : ∀e∈circuit (r.map Fin.val),b≤w e.1 e.2)
    (limit : ∀e∈chords (r.map Fin.val) (innerBag (physicalBag h c m x w) r.toFinset),4*w e.1 e.2≤5*b) :
    OrdinaryChordCreditChoice.Budget (physicalBag h c m x w) r.toFinset (r.map Fin.val) w := by
  apply physical h c m x w r hr (by omega) b pos floor
  intro e he
  have lifted := mul_le_mul_of_nonneg_left (limit e he) (show (0:Int)≤r.length by positivity)
  have slack := mul_nonneg (show 0≤(r.length:Int)-10 by omega) pos
  nlinarith only [lifted,slack]

/-- The order actually read by the weighted gate is the order of the
selected factor cycle. Disjointness prevents an earlier, differently
ordered cycle from having the same vertex set. -/
theorem order_selected (nonempty : 0<r.length) :
    OrdinaryUncoveredRimAlgorithm.orderOf (cyclesOf c) r.toFinset=r.map Fin.val := by
  let pred := fun q : List (Fin n) => decide (q.toFinset=r.toFinset)
  have self : pred r=true := decide_eq_true rfl
  change ((List.find? pred (cyclesOf c)).getD []).map Fin.val=_
  cases found : (cyclesOf c).find? pred with
  | none => exact (List.find?_eq_none.mp found r hr self).elim
  | some q =>
    have same := of_decide_eq_true (List.find?_some (p:=pred) found)
    have v : ∃a,a∈r := by cases r <;> simp_all
    obtain ⟨a,ha⟩ := v
    have qa := List.mem_toFinset.mp (same ▸ (List.mem_toFinset.mpr ha))
    have uq := same_row (cyclesOf c) (cyclesOf_unique c)
      hr (List.mem_of_find?_eq_some found) a ha qa
    simp [uq]

end OrdinaryChordCreditLong
#print axioms OrdinaryChordCreditLong.doubled
#print axioms OrdinaryChordCreditLong.physical
#print axioms OrdinaryChordCreditLong.quarter
