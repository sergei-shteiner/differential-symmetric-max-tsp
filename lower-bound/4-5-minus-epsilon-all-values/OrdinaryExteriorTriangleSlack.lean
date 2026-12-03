import OrdinaryExteriorTriangleFourCopies

/-! A triangle can have fewer than ten internal copies. Then the five
omitted sides have upper capacities rather than exact quotas. -/
namespace OrdinaryExteriorTriangleSlack
open OrdinaryFactor hiding allowed
open OrdinaryInitialOptimization OrdinaryInitialPipeline OrdinaryRelaxedCover
  OrdinarySourceTightQuotient OrdinarySourceForestDensity OrdinarySourceTightSets OrdinarySourceOrientation
  OrdinarySourceTightPacking OrdinaryTightRainbowRequests OrdinaryTightKiteGuarantee OrdinaryFiveSimpleSource
  OrdinaryColors TourAlgorithm Finset
open OrdinaryUncoveredRimSource (innerBag)
open OrdinaryExteriorThroughPorts (pins)
open OrdinaryExteriorTriangleQuota (City Color Requests Assigned)
open OrdinaryExteriorTriangleQuotaPrice (labelsReq side city forced labelled)
open private slots allowed trapped slots_card slots_mem from OrdinaryExteriorTriangleQuota
open private req_size incidence bag from OrdinaryExteriorTriangleQuotaPrice
open private actual_sides from OrdinaryExteriorTriangleFourCopies
open private pair_capacity from OrdinaryUncoveredRimSource
open scoped BigOperators
attribute [local instance 2000] instBEqOfDecidableEq

/-- Assign all five omissions without exceeding the three individual
capacities. The other three Hall cuts concern the demand at one city. -/
theorem assign (req : Requests) (q : City → Nat) (space : 5≤∑e,q e) (room : ∀i,(req i).card≤2)
    (pair : ∀e,(univ.filter (fun i => req i=univ.erase e)).card≤q e)
    (site : ∀e,(univ.filter (fun i => e∈req i)).card≤∑j∈univ.erase e,q j) :
    ∃f : Color → City,(∀i,f i∉req i) ∧ ∀j,(univ.filter (fun i => f i=j)).card≤q j := by
  have hall (T : Finset City) : (trapped req T).card≤∑e∈T,q e := by
    have choices : ∀T : Finset City,T=∅ ∨ (∃e,T={e}) ∨ (∃e,T=univ.erase e) ∨ T=univ := by decide
    rcases choices T with rfl|⟨j,rfl⟩|⟨j,rfl⟩|rfl
    · have h : ∀a : Finset City,a.card≤2 → ¬(univ \ a⊆∅) := by decide
      have empty : trapped req ∅=∅ := by
        ext i; simp only [trapped, mem_filter, mem_univ, true_and, allowed, Finset.not_mem_empty, iff_false]; exact h _ (room i)
      simp [empty]
    · have h : ∀(a : Finset City) (e : City),a.card≤2 → (univ \ a⊆{e} ↔ a=univ.erase e) := by decide
      have cut : trapped req {j}=univ.filter (fun i => req i=univ.erase j) := by
        ext i; simp only [trapped,mem_filter,mem_univ,true_and,allowed]; exact h _ _ (room i)
      simpa only [cut,sum_singleton] using pair j
    · have h : ∀(a : Finset City) (e : City),univ \ a⊆univ.erase e ↔ e∈a := by decide
      have cut : trapped req (univ.erase j)=univ.filter (fun i => j∈req i) := by
        ext i; simp only [trapped,mem_filter,mem_univ,true_and,allowed]; exact h _ _
      simpa only [cut] using site j
    · simpa [trapped] using space
  let row (i : Color) := slots q (allowed req i)
  obtain ⟨pick,inj,hit⟩ := (all_card_le_biUnion_card_iff_existsInjective' row).mp (by
    intro s
    have full : s⊆trapped req (s.biUnion (allowed req)) := by
      intro i hi
      exact mem_filter.mpr ⟨mem_univ _,fun _ he => mem_biUnion.mpr ⟨i,hi,he⟩⟩
    have expand : s.biUnion row = slots q (s.biUnion (allowed req)) := by ext z; simp only [row,mem_biUnion,slots_mem]
    rw [expand,slots_card]; exact (card_le_card full).trans (hall _))
  refine ⟨fun i => (pick i).1,fun i => (mem_sdiff.mp ((slots_mem ..).mp (hit i))).2,fun j => ?_⟩
  let fiber := univ.filter (fun i => (pick i).1=j)
  have incl : fiber.image pick ⊆ slots q {j} := by
    intro z hz; obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
    exact (slots_mem ..).mpr (mem_singleton.mpr (mem_filter.mp hi).2)
  change fiber.card≤q j
  rw [←card_image_of_injective fiber inj]
  simpa only [slots_card,sum_singleton] using card_le_card incl

/-- On any three-city cycle, pair capacities suffice without a price test.
The source supplies all remaining Hall inequalities. -/
theorem physical {n : Nat} (h : 5≤n) (c : First n 2) (m : First n 1) (x : Third (relaxed h c m)) (w : Weights)
    (nn : ∀u v,0≤w u v) (u v z : Fin n) (hr : [u,v,z]∈cyclesOf c)
    (B : Family n) (hu : [u,v,z].toFinset∈B) (ext : Palette)
    (bill : ((List.finRange 5).flatMap ext).Perm (connecting B (physicalBag h c m x w)))
    (room : ∀i,(pins [u,v,z].toFinset (ext i)).length≤2)
    (pairs : forced u v z (fun i => pins [u,v,z].toFinset (ext i)) (innerBag (physicalBag h c m x w) [u,v,z].toFinset)) :
    OrdinaryChordThreeCutAlgorithm.CanPay (cyclesOf c) (physicalBag h c m x w) w ext [u,v,z].toFinset := by
  let U := [u,v,z].toFinset; let H := physicalBag h c m x w; let I := innerBag H U
  let ps := fun i => pins U (ext i); let a := fun j => I.count (side u v z j)
  let q := fun j => 5-a j; let req := labelsReq u v z ps
  have ns := (List.nodup_flatten.mp (cyclesOf_unique c)).1 [u,v,z] hr
  have nd : [u.val,v.val,z.val].Nodup := ns.map Fin.val_injective
  have card : U.card=3 := List.toFinset_card_of_nodup ns
  have dense := (OrdinarySourcePhysicalDensity.physical h c m x w U (by omega)).2
  change I.length≤5*(U.card-1) at dense
  have small : I.length≤10 := by omega
  have support := actual_sides u v z H (fun e he => ((source_facts h c m x w).1 e he).1)
  obtain ⟨mass,value,degs⟩ := bag u v z nd w I support
  change (∑j,a j)=I.length at mass
  have cap (j : City) : a j≤5 := ((List.filter_sublist ..).subperm.count_le _).trans (pair_capacity h c m x w _)
  have capacity : (∑j,q j)+I.length=15 := by
    rw [←mass,Fin.sum_univ_three,Fin.sum_univ_three]
    have := cap 0; have := cap 1; have := cap 2; dsimp only [q]; omega
  have site (j : City) : (univ.filter (fun i => j∈req i)).card≤∑k∈univ.erase j,q k := by
    have incident := incidence U B hu (city u v z j) H ext bill
    have eq : univ.filter (fun i => j∈req i)=univ.filter (fun i => city u v z j∈pins U (ext i)) := by
      ext i; simp [req,labelsReq,ps]
    rw [eq]
    obtain ⟨y,hy⟩ : ∃y : Fin n,y.val=city u v z j := by
      fin_cases j <;> first | exact ⟨u,rfl⟩ | exact ⟨v,rfl⟩ | exact ⟨z,rfl⟩
    have high := incident.trans (hy ▸ (source_facts h c m x w).2.2 y)
    have atCity := degs j
    change (endpoints I).count (city u v z j)+a j=I.length at atCity
    change _+(endpoints I).count (city u v z j)≤9 at high
    have rem := sum_erase_add univ q (mem_univ j)
    change (∑k∈univ.erase j,q k)+(5-a j)=∑k,q k at rem
    have := cap j; omega
  obtain ⟨f,free,bounds⟩ := assign req q (by omega) (req_size _ _ _ nd ps room) pairs site
  let kept (j : City) := 5-(univ.filter (fun i => f i=j)).card
  have fib (j : City) : (univ.filter (fun i => f i=j)).card≤5 := (card_le_univ _).trans_eq (Fintype.card_fin 5)
  have pays : Assigned req (fun j => 5-kept j) :=
    ⟨f,free,fun j => by have := fib j; dsimp [kept]; omega⟩
  have above (j : City) : a j≤kept j := by
    have := bounds j; have := cap j; dsimp only [q,kept] at *; omega
  have result := labelled u v z ps kept w (fun _ => Nat.sub_le ..) pays
  apply OrdinaryExteriorThroughTriangle.canPay c _ hr rfl H w ext room
  apply value.symm.le.trans (le_trans _ result)
  apply sum_le_sum; intro j _
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast above j) (nn _ _)

/-- The city shared by two different sides pays for both multiplicities
before any color can request the ends of the first side together. -/
theorem shared_city {n : Nat} (u v z : Fin n) (nd : [u.val,v.val,z.val].Nodup)
    (H : List Edge) (strict : ∀e∈H,e.1<e.2) (B : Family n) (hu : [u,v,z].toFinset∈B)
    (ext : Palette) (bill : ((List.finRange 5).flatMap ext).Perm (connecting B H))
    (j f k : City) (jf : j≠f) (kj : k≠j) (kf : k≠f) :
    let U := [u,v,z].toFinset
    let a := fun t => (innerBag H U).count (side u v z t)
    let req := labelsReq u v z (fun i => pins U (ext i))
    (univ.filter (fun i => req i=univ.erase j)).card+a j+a f≤(endpoints H).count (city u v z k) := by
  let U := [u,v,z].toFinset; let I := innerBag H U
  let a := fun t => I.count (side u v z t); let req := labelsReq u v z (fun i => pins U (ext i))
  have sub : univ.filter (fun i => req i=univ.erase j) ⊆ univ.filter (fun i => city u v z k∈pins U (ext i)) := by
    intro i hi
    have hh := (mem_filter.mp hi).2
    have present : k∈req i := by rw [hh]; simp [kj]
    exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp present).2⟩
  have bound := (Nat.add_le_add_right (card_le_card sub) _).trans (incidence U B hu (city u v z k) H ext bill)
  obtain ⟨mass,_,degs⟩ := bag u v z nd (fun _ _ => 0) I (actual_sides u v z H strict)
  have every : ∀j f k : City,j≠f → k≠j → k≠f → ({j,f,k}:Finset City)=univ := by decide
  change (∑t,a t)=I.length at mass
  rw [←every j f k jf kj kf] at mass
  simp [jf,Ne.symm kj,Ne.symm kf] at mass
  have deg := degs k
  change (endpoints I).count (city u v z k)+a k=I.length at deg
  change _+(endpoints I).count _≤_ at bound
  dsimp only
  change (univ.filter (fun i => req i=univ.erase j)).card+a j+a f≤_
  omega

/-- Only the pivotal side needs a separate port check when its
multiplicity pays the excess of each physical city degree over five. -/
theorem pivot {n : Nat} (h : 5≤n) (c : First n 2) (m : First n 1) (x : Third (relaxed h c m)) (w : Weights)
    (nn : ∀u v,0≤w u v) (u v z : Fin n) (hr : [u,v,z]∈cyclesOf c) (B : Family n)
    (hu : [u,v,z].toFinset∈B) (ext : Palette)
    (bill : ((List.finRange 5).flatMap ext).Perm (connecting B (physicalBag h c m x w)))
    (room : ∀i,(pins [u,v,z].toFinset (ext i)).length≤2) (f : City)
    (base : let H := physicalBag h c m x w; let a := (innerBag H [u,v,z].toFinset).count (side u v z f)
      ∀k : City,k≠f → (endpoints H).count (city u v z k)≤5+a)
    (atSide : let U := [u,v,z].toFinset; let a := (innerBag (physicalBag h c m x w) U).count (side u v z f)
      (univ.filter (fun i => labelsReq u v z (fun t => pins U (ext t)) i=univ.erase f)).card≤5-a) :
    OrdinaryChordThreeCutAlgorithm.CanPay (cyclesOf c) (physicalBag h c m x w) w ext [u,v,z].toFinset := by
  let H := physicalBag h c m x w; let U := [u,v,z].toFinset; let I := innerBag H U
  have nd := ((List.nodup_flatten.mp (cyclesOf_unique c)).1 [u,v,z] hr).map Fin.val_injective
  apply physical h c m x w nn u v z hr B hu ext bill room
  intro j
  by_cases same : j=f
  · exact same ▸ atSide
  · obtain ⟨k,kj,kf⟩ := (show ∀j f : City,j≠f → ∃k : City,k≠j ∧ k≠f from by decide) j f same
    have charged := shared_city u v z nd H (fun e he => ((source_facts h c m x w).1 e he).1)
      B hu ext bill j f k same kj kf
    have cap := base k kf
    dsimp only at charged cap
    change _≤5-I.count _
    change _+I.count _+I.count _≤(endpoints H).count _ at charged
    change (endpoints H).count _≤5+I.count _ at cap
    omega

end OrdinaryExteriorTriangleSlack
#print axioms OrdinaryExteriorTriangleSlack.assign
#print axioms OrdinaryExteriorTriangleSlack.physical
#print axioms OrdinaryExteriorTriangleSlack.shared_city
#print axioms OrdinaryExteriorTriangleSlack.pivot
