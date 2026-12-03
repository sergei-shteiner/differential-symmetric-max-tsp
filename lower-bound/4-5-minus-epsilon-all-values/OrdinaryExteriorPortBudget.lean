import OrdinaryChordCreditLong

/-! Degree accounting for a selected cycle whose colours can meet two
exterior ports. Two-port paths may each forgo one extra minimum-price
rim edge. The local physical degree pays for those omissions. -/
namespace OrdinaryExteriorPortBudget
open OrdinaryFactor OrdinaryInitialOptimization OrdinaryInitialPipeline OrdinaryRelaxedCover
  OrdinarySourceTightQuotient OrdinarySourceForestDensity OrdinarySourceTightSets OrdinarySourceOrientation
  OrdinarySourceTightPacking OrdinaryTightKiteGuarantee OrdinaryFiveSimpleSource OrdinaryColors
  OrdinaryTightRainbowExternal OrdinaryTightRainbowRequests OrdinaryCutDensity
  TourAlgorithm PathSplice Finset
open OrdinaryChordCreditChoice (score)
open OrdinaryTightKiteSearch (Table fullBag)
open OrdinaryUncoveredRimSource (innerBag)
open private disjoint_labels from OrdinarySourceTightPacking
open private multiplied_cap from OrdinaryChordCreditLong
attribute [local instance 2000] instBEqOfDecidableEq
set_option maxHeartbeats 1300000

/-- On a genuine partition of all edge endpoints the quotient degree
counts exactly the physical edges crossing the given block. -/
theorem external_eq {n : Nat} (B : Family n) (U : Finset (Fin n)) (hu : U∈B)
    (sep : Separate B) (cover : ∀v : Fin n,∃V∈B,v∈V) (es : List Edge)
    (valid : ∀e∈es,e.1<n ∧ e.2<n) : degree U (connecting B es)=boundary (labels U) es := by
  have town (a : Nat) (ha : a<n) : a∈labels (joined B) := by
    obtain ⟨V,hV,inV⟩ := cover ⟨a,ha⟩
    exact mem_image.mpr ⟨⟨a,ha⟩,mem_biUnion.mpr ⟨V,hV,inV⟩,rfl⟩
  have shared (e : Edge) (ht : touch U e) (V : Finset (Fin n)) (hV : V∈B)
      (both : OrdinarySourceTightQuotient.inside V e) : V=U := by
    by_contra neq
    have d := Finset.disjoint_left.mp (disjoint_labels (sep U hu V hV (Ne.symm neq)))
    exact ht.elim (fun h => d h both.1) (fun h => d h both.2)
  unfold degree connecting boundary
  apply congrArg List.length
  rw [List.filter_filter]
  apply List.filter_congr
  intro e he
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨s,c⟩ eq
    exact s.elim (fun a => c.2 ⟨U,hu,a,eq.mp a⟩) (fun b => c.2 ⟨U,hu,eq.mpr b,b⟩)
  · intro neq
    have here : touch U e := by unfold touch; tauto
    refine ⟨here,⟨town _ (valid e he).1,town _ (valid e he).2⟩,?_⟩
    rintro ⟨V,hV,both⟩
    obtain rfl := shared e here V hV both
    exact neq ⟨fun _ => both.2,fun _ => both.1⟩

/-- Number of colours meeting the block twice. -/
def doubles {n : Nat} (U : Finset (Fin n)) (ext : Palette) :=
  ((List.finRange 5).filter (fun i => decide (degree U (ext i)=2))).length

private theorem double_slots {n : Nat} (U : Finset (Fin n)) (ext : Palette) :
    2*doubles U ext≤degree U ((List.finRange 5).flatMap ext) := by
  have aux (cs : List (Fin 5)) :
      2*(cs.filter (fun i => decide (degree U (ext i)=2))).length ≤ degree U (cs.flatMap ext) := by
    induction cs with
    | nil => exact le_rfl
    | cons i cs ih =>
      have add (a b : List Edge) : degree U (a++b)=degree U a+degree U b := by simp [degree,List.filter_append]
      rw [List.flatMap_cons,add]
      by_cases twice : degree U (ext i)=2
      · simp [List.filter_cons,twice]; omega
      · simp [List.filter_cons,twice]; omega
  exact aux _

variable {n : Nat} (h : 5≤n) (c : First n 2) (m : First n 1)
  (x : Third (relaxed h c m)) (w : Weights) (r : List (Fin n)) (hr : r∈cyclesOf c)
include hr

theorem physical_handshake (long : 5≤r.length) :
    2*(innerBag (physicalBag h c m x w) r.toFinset).length+
    boundary (labels r.toFinset) (physicalBag h c m x w)=8*r.length := by
  let H := physicalBag h c m x w
  have nd := (List.nodup_flatten.mp (cyclesOf_unique c)).1 r hr
  have sizes : (labels r.toFinset).card=r.length := by
    rw [labels,Finset.card_image_of_injective _ Fin.val_injective,List.toFinset_card_of_nodup nd]
  have pay (a : Nat) (ha : a∈labels r.toFinset) : (endpoints H).count a=8 := by
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp ha
    exact OrdinaryUncoveredLongDegree.physical h c m x w r hr long v (List.mem_toFinset.mp hv)
  have hand := OrdinarySourceForestDensity.handshake (labels r.toFinset) H
  rw [Finset.sum_congr rfl pay] at hand
  simpa only [Finset.sum_const,nsmul_eq_mul,sizes,Nat.mul_comm] using hand.symm

/-- The extra cut at each two-port colour leaves at least s-5 slots
above the entire internal edge count. Links can be permuted and repeated. -/
theorem physical_slots (long : 5≤r.length) (B : Family n) (hu : r.toFinset∈B)
    (ext : Palette) (bill : ((List.finRange 5).flatMap ext).Perm (connecting B (physicalBag h c m x w))) :
    (innerBag (physicalBag h c m x w) r.toFinset).length + (r.length-5) + doubles r.toFinset ext ≤
      5*(r.length-1) := by
  have high := double_slots r.toFinset ext
  have same := (bill.filter (fun e => decide (touch r.toFinset e))).length_eq
  change degree r.toFinset _=degree r.toFinset _ at same
  have cap := (high.trans_eq same).trans (connecting_degree B r.toFinset hu _)
  have hand := physical_handshake h c m x w r hr long
  omega

/-- The physical handshake with the number of exterior coloured
occurrences, when the chosen blocks partition the city set. -/
theorem colored_handshake (long : 5≤r.length) (B : Family n) (hu : r.toFinset∈B)
    (sep : Separate B) (cover : ∀v : Fin n,∃V∈B,v∈V) (ext : Palette)
    (bill : ((List.finRange 5).flatMap ext).Perm (connecting B (physicalBag h c m x w))) :
    2*(innerBag (physicalBag h c m x w) r.toFinset).length+
      degree r.toFinset ((List.finRange 5).flatMap ext)=8*r.length := by
  have same := (bill.filter (fun e => decide (touch r.toFinset e))).length_eq
  change degree r.toFinset _=degree r.toFinset _ at same
  have valid := (source_facts h c m x w).1
  rw [same,external_eq B r.toFinset hu sep cover _ (fun e he => ⟨(valid e he).1.trans (valid e he).2,(valid e he).2⟩)]
  exact physical_handshake h c m x w r hr long

/-- Required weight per colour. Colours with zero or one exterior port
keep s-1 units; those with two exterior ports keep s-2. -/
def units (s d : Nat) : Int := (s:Int)-1-(if d=2 then 1 else 0)

omit hr in
private theorem bill_rows {n : Nat} (U : Finset (Fin n)) (ext : Palette) (s : Nat) (b : Int)
    (w : Weights) (f : Table) (pay : ∀i,b*units s (degree U (ext i))≤score w (f i)) :
    b*(5*((s:Int)-1)-(doubles U ext:Int))≤edgeWeight w (fullBag f) := by
  have parts (cs : List (Fin 5)) :
      b*((cs.length:Int)*((s:Int)-1)-((cs.filter (fun i => decide (degree U (ext i)=2))).length:Int)) ≤
      edgeWeight w (cs.flatMap (fun i => pathEdges (f i))) := by
    induction cs with
    | nil => simp [edgeWeight,total]
    | cons i cs ih =>
      have one := pay i
      unfold units at one
      rw [List.flatMap_cons,show ∀a c,edgeWeight w (a++c)=edgeWeight w a+edgeWeight w c from total_append _]
      change _ ≤ edgeWeight w (pathEdges (f i))+_
      change _ ≤ edgeWeight w (pathEdges (f i)) at one
      by_cases twice : degree U (ext i)=2 <;>
        simp [List.filter_cons,twice] at one ⊢ <;> nlinarith only [ih,one]
  simpa only [doubles,fullBag,List.length_finRange,Nat.cast_ofNat] using parts (List.finRange 5)

/-- If every internal price is at most (5s-5)/(4s) times b, the five
local paths pay for the entire internal bag. Endpoint compatibility and
spanning are independent geometric conditions on the returned paths. -/
theorem physical (long : 5≤r.length) (B : Family n) (hu : r.toFinset∈B)
    (ext : Palette) (bill : ((List.finRange 5).flatMap ext).Perm (connecting B (physicalBag h c m x w)))
    (f : Table) (b : Int) (pos : 0≤b)
    (price : ∀e∈innerBag (physicalBag h c m x w) r.toFinset,
      4*(r.length:Int)*w e.1 e.2≤(5*(r.length:Int)-5)*b)
    (pay : ∀i,b*units r.length (degree r.toFinset (ext i))≤score w (f i)) :
    edgeWeight w (innerBag (physicalBag h c m x w) r.toFinset)≤edgeWeight w (fullBag f) := by
  let I := innerBag (physicalBag h c m x w) r.toFinset
  let s : Int := r.length
  let a : Int := I.length
  let t : Int := doubles r.toFinset ext
  have slots := physical_slots h c m x w r hr long B hu ext bill
  have balance := physical_handshake h c m x w r hr long
  have bounded : a≤4*s := by dsimp [a,I,s]; omega
  have wide : a+(s-5)≤5*(s-1)-t := by dsimp [a,I,s,t]; omega
  have count := multiplied_cap w I (4*s) ((5*s-5)*b) price
  change 4*s*edgeWeight w I≤a*((5*s-5)*b) at count
  have slack := mul_nonneg (show 0≤4*s-a by omega) (show 0≤s-5 by dsimp [s]; omega)
  have upper : a*(5*s-5)≤(4*s)*(a+s-5) := by nlinarith only [slack]
  have cost := mul_le_mul_of_nonneg_right upper pos
  have estimate : edgeWeight w I≤(a+s-5)*b := by
    exact le_of_mul_le_mul_left (a:=4*s) (by nlinarith only [count,cost]) (by dsimp [s]; omega)
  have budget := mul_le_mul_of_nonneg_left wide pos
  exact estimate.trans ((by nlinarith only [budget] : (a+s-5)*b≤b*(5*(s-1)-t)).trans (bill_rows _ ext _ b w f pay))

end OrdinaryExteriorPortBudget
#print axioms OrdinaryExteriorPortBudget.physical_handshake
#print axioms OrdinaryExteriorPortBudget.colored_handshake
#print axioms OrdinaryExteriorPortBudget.physical_slots
#print axioms OrdinaryExteriorPortBudget.physical
