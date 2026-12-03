import OrdinaryExteriorPhysicalPortCap
import OrdinaryExteriorUnmarkedDegree
import OrdinaryExteriorTriangleTwelve
import OrdinaryExteriorTriangleIncidences

/-! Initial triangles with more than ten exterior copies have exactly two
copies of every side and four exterior incidences at each physical city. -/
namespace OrdinaryExteriorFullTriangle
open OrdinaryFactor OrdinaryInitialOptimization OrdinaryInitialPipeline OrdinaryRelaxedCover
  OrdinarySourceTightQuotient OrdinarySourceForestDensity OrdinarySourceTightSets OrdinarySourceOrientation
  OrdinarySourceTightPacking OrdinaryTightRainbowRequests OrdinaryTightRainbowExternal
  OrdinaryTightKiteGuarantee OrdinaryFiveSimpleSource OrdinaryColors TourAlgorithm Finset PathSplice
open OrdinaryUncoveredRimAlgorithm (family)
open OrdinaryExteriorThroughPorts (pins pins_length)
open OrdinaryUncoveredRimSource (innerBag)
open OrdinaryExteriorTriangleQuotaPrice (side)
open OrdinarySquareWireClasses (renamed remap edges_rename nodes_rename)
open OrdinaryTwoColors (available endpoint)
open private bag distinct_side from OrdinaryExteriorTriangleQuotaPrice
open private actual_sides from OrdinaryExteriorTriangleFourCopies
open scoped BigOperators
attribute [local instance 2000] instBEqOfDecidableEq
local instance : LawfulBEq Edge where
  eq_of_beq := of_decide_eq_true
  rfl := of_decide_eq_self_eq_true _
set_option maxHeartbeats 1300000
variable {n : Nat}

def name (a b c : Nat) : Nat → Nat
  | 0 => a
  | 1 => b
  | _ => c
def stock (a b c : Nat) := OrdinaryExteriorTriangleTwelve.stock.map (remap (name a b c))

private theorem sum_three (cs : List Nat) (a b c : Nat) (nd : [a,b,c].Nodup) (inCs : cs⊆[a,b,c]) :
    cs.count a+cs.count b+cs.count c=cs.length := by
  obtain ⟨ab,ac,bc⟩ : a≠b ∧ a≠c ∧ b≠c := by simpa [and_assoc] using nd
  induction cs with
  | nil => rfl
  | cons p ps ih =>
    have next := ih (fun q hq => inCs (.tail _ hq))
    have hit := inCs (.head _)
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hit
    rcases hit with rfl|rfl|rfl <;> simp only [List.count_cons,beq_iff_eq,List.length_cons,if_true,ab,ac,bc,Ne.symm ab,Ne.symm ac,Ne.symm bc,if_false] <;> omega

private theorem pin_counts (U : Finset (Fin n)) (es : List Edge) (v : Nat) (hv : v∈labels U) :
    (pins U es).count v=(endpoints es).count v := List.count_filter (decide_eq_true hv)

private theorem side_profile (a b c : Nat) (nd : [a,b,c].Nodup) :
    let s:=side a b c
    (∀j : Fin 3,(stock a b c).count (s j)=2) ∧ (∀e∈stock a b c,∃j : Fin 3,e=s j) := by
  let s:=side a b c
  have asList : stock a b c=[s 2,s 2,s 1,s 1,s 0,s 0] := by
    change [edge a b,edge a b,edge a c,edge a c,edge b c,edge b c]=
      [edge a b,edge a b,edge c a,edge c a,edge b c,edge b c]
    simp [edge,Nat.min_comm a c,Nat.max_comm a c]
  have inj := distinct_side a b c nd
  change (∀j,(stock a b c).count (s j)=2) ∧ ∀e∈stock a b c,∃j,e=s j
  rw [asList]
  constructor
  · intro j
    have same (u v : Fin 3) : s u=s v ↔ u=v := inj.eq_iff
    fin_cases j <;> simp [List.count_cons,same]
  · intro e he
    simp only [List.mem_cons,List.mem_nil_iff,or_false,or_self_left,or_self] at he
    rcases he with h|h|h <;> first | exact ⟨0,h⟩ | exact ⟨1,h⟩ | exact ⟨2,h⟩

theorem profile (h : 5≤n) (c : First n 2) (m : First n 1) (x : Third (relaxed h c m)) (w : Weights)
    (u v z : Fin n) (hr : [u,v,z]∈cyclesOf c)
    (high : let B:=family (cyclesOf c); 10<degree [u,v,z].toFinset (connecting B (physicalBag h c m x w))) :
    let B:=family (cyclesOf c); let U:=[u,v,z].toFinset; let H:=physicalBag h c m x w; let es:=connecting B H
    degree U es=12 ∧ (∀q∈[u,v,z],(endpoints es).count q.val=4) ∧ (stock u.val v.val z.val).Perm (innerBag H U) := by
  let B:=family (cyclesOf c); let U:=[u,v,z].toFinset; let H:=physicalBag h c m x w
  let es:=connecting B H; let I:=innerBag H U; let s:=side u.val v.val z.val
  let d (q : Fin n):=(endpoints es).count q.val
  let a (j : Fin 3):=I.count (s j)
  have simple := (List.nodup_flatten.mp (cyclesOf_unique c)).1 [u,v,z] hr
  have nd : [u.val,v.val,z.val].Nodup := simple.map Fin.val_injective
  obtain ⟨uv,uz,vz⟩ : u≠v ∧ u≠z ∧ v≠z := by simpa [and_assoc] using simple
  have hu : U∈B := List.mem_toFinset.mpr (List.mem_map_of_mem List.toFinset hr)
  have lab (q : Fin n) (hq : q∈[u,v,z]) : q.val∈labels U := mem_image.mpr ⟨q,List.mem_toFinset.mpr hq,rfl⟩
  have inter (a : Nat) : a∈labels U ↔ a∈[u.val,v.val,z.val] := by simp [labels,U]
  have ps:=sum_three (pins U es) u.val v.val z.val nd (fun _ hp => inter _ |>.mp (of_decide_eq_true (List.mem_filter.mp hp).2))
  rw [pin_counts _ _ _ (lab u (by simp)),pin_counts _ _ _ (lab v (by simp)),pin_counts _ _ _ (lab z (by simp)),
    pins_length B U hu es (fun e he => of_decide_eq_true (List.mem_filter.mp he).2)] at ps
  change d u+d v+d z=degree U es at ps
  change 10<degree U es at high
  have caps (q : Fin n) := (OrdinaryExteriorPhysicalPortCap.city_cap h c m x w q).1
  change ∀q : Fin n,d q≤4 at caps
  have above (q : Fin n) (hq : q∈[u,v,z]) : 3≤d q := by
    have := caps u; have := caps v; have := caps z
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
    rcases hq with rfl|rfl|rfl <;> omega
  have outside : ∀e∈edgeList (chosen m),¬(e.1∈[u,v,z].map Fin.val ∧ e.2∈[u,v,z].map Fin.val) := by
    intro e he inside
    obtain ⟨q,hq,eq⟩ := List.mem_map.mp inside.1
    have two := (OrdinaryExteriorPhysicalPortCap.city_cap h c m x w q).2 U hu e he
      ⟨(inter _).mpr inside.1,(inter _).mpr inside.2⟩ (Or.inl eq)
    exact (by have := above q hq; change d q≤2 at two; omega)
  have eight := OrdinaryExteriorUnmarkedDegree.physical_external h c m x w [u,v,z] hr outside
  have sumD : ∑q∈U,(endpoints H).count q.val=24 := by
    change ∑q∈[u,v,z].toFinset,(endpoints H).count q.val=24
    simp [uv,uz,vz,eight u (by simp),eight v (by simp),eight z (by simp),H]
  have hand := OrdinarySourceForestDensity.handshake_fin U H
  rw [sumD] at hand
  have bd := OrdinaryExteriorPortBudget.external_eq B U hu (OrdinaryChordCreditGuarantee.partition c).1
    (OrdinaryChordCreditGuarantee.partition c).2 H (fun e he => by have ok:=(source_facts h c m x w).1 e he; exact ⟨lt_trans ok.1 ok.2,ok.2⟩)
  change degree U es=boundary (labels U) H at bd
  change 24=2*I.length+boundary (labels U) H at hand
  let C:=edgeList (chosen c)
  have sup:=actual_sides u v z H (fun e he => ((source_facts h c m x w).1 e he).1)
  have mass := (bag u v z nd w I sup).1
  change (∑j,a j)=I.length at mass
  rw [Fin.sum_univ_three] at mass
  have lower (j : Fin 3) : 2≤a j := by
    have hrim : s j∈circuit [u.val,v.val,z.val] := by fin_cases j <;> first | exact .head _ | exact .tail _ (.head _) | exact .tail _ (.tail _ (.head _))
    have inC : s j∈C := (cyclesOf_edges c).mem_iff.mp (List.mem_flatMap.mpr ⟨[u,v,z],hr,hrim⟩)
    have ends := OrdinaryRainbowTriangleSwap.ports_of_edge hrim
    have ok : OrdinarySourceTightPacking.inside U (s j)=true := decide_eq_true ⟨(inter _).mpr ends.1,(inter _).mpr ends.2⟩
    have eq : I.count (s j)=H.count (s j) := List.count_filter ok
    change 2≤I.count _
    rw [eq]
    change 2≤(C++C++_++_++_).count (s j)
    simp only [List.count_append]
    have pos := List.count_pos_iff.mpr inC
    omega
  obtain ⟨l₀,l₁,l₂⟩ := And.intro (lower 0) (And.intro (lower 1) (lower 2))
  have qty : ∀j,a j=2 := by
    intro j; rcases (by decide : ∀j : Fin 3,j=0 ∨ j=1 ∨ j=2) j with rfl|rfl|rfl <;> omega
  have twelve : degree U es=12 := by omega
  refine ⟨twelve,?_,?_⟩
  · intro q hq; have := caps u; have := caps v; have := caps z
    change d q=4; simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
    rcases hq with rfl|rfl|rfl <;> omega
  · obtain ⟨counts,sides⟩ := side_profile u v z nd
    apply List.perm_iff_count.mpr
    intro e
    by_cases hit : ∃j,e=s j
    · obtain ⟨j,rfl⟩:=hit; exact (counts j).trans (qty j).symm
    · have ns : e∉stock u v z := fun he => hit (sides e he)
      have ni : e∉I := fun he => hit (sup e he)
      exact (List.count_eq_zero.mpr ns).trans (List.count_eq_zero.mpr ni).symm

/-- Take the first colour not incident with the first city. -/
def freeColor (a : Nat) (ext : Palette) : Fin 5 :=
  ((List.finRange 5).find? (fun i => decide (a∉endpoints (ext i)))).getD 0

def rows (a b c : Nat) (ext : Palette) (i : Fin 5) : Forest :=
  (OrdinaryExteriorTriangleTwelve.row 0 (freeColor a ext) i).map (renamed (name a b c))

private theorem missing (a : Nat) (ext : Palette) (es : List Edge)
    (bill : ((List.finRange 5).flatMap ext).Perm es) (cap : (endpoints es).count a≤4) :
    a∉endpoints (ext (freeColor a ext)) := by
  have someFree : ∃i,a∉endpoints (ext i) := by
    by_contra! h
    have many (cs : List (Fin 5)) : cs.length≤(endpoints (cs.flatMap ext)).count a := by
      induction cs with
      | nil => exact le_rfl
      | cons i cs ih =>
        rw [List.flatMap_cons,show endpoints (ext i++cs.flatMap ext)=endpoints (ext i)++endpoints (cs.flatMap ext)
          from List.flatMap_append _ _ _,List.count_append,List.length_cons]
        have := List.count_pos_iff.mpr (h i)
        omega
    have sum := many (List.finRange 5)
    rw [List.length_finRange] at sum
    have same := (bill.flatMap_right (fun e : Edge => [e.1,e.2])).count_eq a
    change (endpoints ((List.finRange 5).flatMap ext)).count a=(endpoints es).count a at same
    omega
  obtain ⟨i,hi⟩:=someFree
  let pred := fun j => decide (a∉endpoints (ext j))
  obtain ⟨j,hj⟩ := Option.isSome_iff_exists.mp (List.find?_isSome.mpr
    ⟨i,List.mem_finRange i,show pred i=true from decide_eq_true hi⟩)
  have read : freeColor a ext=j := by change (((List.finRange 5).find? pred).getD 0)=j; rw [hj]; rfl
  rw [read]; exact of_decide_eq_true (List.find?_some (p:=pred) hj)

private theorem local_available (free i : Fin 5) (k : Fin 3) (valid : ¬(i=free ∧ k=0)) :
    available (OrdinaryExteriorTriangleTwelve.row 0 free i) k.val := by
  have check : ∀(f t : Fin 5) (j : Fin 3),¬(t=f ∧ j=0) →
      ((OrdinaryExteriorTriangleTwelve.row 0 f t).any (fun p => (j.val==p.first)||(j.val==p.last)))=true := by decide
  obtain ⟨p,hp,atp⟩ := List.any_eq_true.mp (check free i k valid)
  exact ⟨p,hp,by simpa [endpoint] using atp⟩

private theorem named_available (f : Nat → Nat) (ps : Forest) (q : Nat) (ha : available ps q) :
    available (ps.map (renamed f)) (f q) := by
  obtain ⟨p,hp,both⟩ := ha
  refine ⟨renamed f p,List.mem_map_of_mem _ hp,?_⟩
  cases p <;> simp only [endpoint,renamed,Path.first,Path.last] at both ⊢ <;> aesop

/-- Executable labelled forest rows cover exactly the internal multiset,
span the three original cities in every colour, and expose every requested
physical endpoint. No restriction on the number of pins of one colour is
required for this local conclusion. -/
theorem physical (h : 5≤n) (c : First n 2) (m : First n 1) (x : Third (relaxed h c m)) (w : Weights)
    (u v z : Fin n) (hr : [u,v,z]∈cyclesOf c)
    (high : let B:=family (cyclesOf c); 10<degree [u,v,z].toFinset (connecting B (physicalBag h c m x w)))
    (ext : Palette) (bill : ((List.finRange 5).flatMap ext).Perm (connecting (family (cyclesOf c)) (physicalBag h c m x w))) :
    let U:=[u,v,z].toFinset; let row:=rows u.val v.val z.val ext
    (∀i,(cities (row i)).Perm [u.val,v.val,z.val]) ∧
    ((List.finRange 5).flatMap (fun i => classEdges (row i))).Perm (innerBag (physicalBag h c m x w) U) ∧
    ∀i,∀q∈pins U (ext i),available (row i) q := by
  let U:=[u,v,z].toFinset; let f:=name u.val v.val z.val
  let free:=freeColor u.val ext
  let src:=OrdinaryExteriorTriangleTwelve.row 0 free
  let row:=rows u.val v.val z.val ext
  obtain ⟨_,counts,stockIds⟩:=profile h c m x w u v z hr high
  have none:=missing u.val ext _ bill (counts u (by simp)).le
  obtain ⟨em,vs,_⟩:=OrdinaryExteriorTriangleTwelve.certificate 0 free
  have ec (i : Fin 5) : classEdges (row i)=(classEdges (src i)).map (remap f) := by
    simp only [row,rows,src,free,f,classEdges,List.flatMap_map,List.map_flatMap,Function.comp_def,edges_rename]
  have vc (i : Fin 5) : cities (row i)=(cities (src i)).map f := by
    simp only [row,rows,src,free,f,cities,List.flatMap_map,List.map_flatMap,Function.comp_def,nodes_rename]
  refine ⟨fun i => ?_,?_,?_⟩
  · rw [vc]; exact (vs i).map f
  · have eq:=em.map (remap f)
    rw [List.map_flatMap] at eq
    simpa only [ec] using eq.trans stockIds
  · intro i q hq
    have loc : q=u.val ∨ q=v.val ∨ q=z.val := by
      have inside : q∈labels U := of_decide_eq_true (List.mem_filter.mp hq).2
      simpa [labels,U] using inside
    obtain ⟨k,read⟩ : ∃k : Fin 3,q=f k.val := loc.elim (fun h => ⟨0,h⟩)
      (fun r => r.elim (fun h => ⟨1,h⟩) (fun h => ⟨2,h⟩))
    have valid : ¬(i=free ∧ k=0) := by
      rintro ⟨rfl,rfl⟩
      change q=u.val at read
      have mem : q∈endpoints (ext free) := (List.mem_filter.mp hq).1
      rw [read] at mem
      exact none mem
    rw [read]
    exact named_available f (src i) k.val (local_available free i k valid)

end OrdinaryExteriorFullTriangle
#print axioms OrdinaryExteriorFullTriangle.profile
#print axioms OrdinaryExteriorFullTriangle.physical
