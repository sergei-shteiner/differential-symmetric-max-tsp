import OrdinaryHallDeficit
import OrdinaryHallAlgorithm
import Mathlib.Data.Finset.Sum
import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.BigOperators.Fin

/-! Three choices of representatives for the exchange lemma. Normal keys
belong to one schedule; a bonus square can be used in only one of the
three schedules and only by a triangle visiting both of its slots. -/
namespace OrdinaryHallCoordinated
open Finset OrdinaryHallMatching OrdinaryHallDeficit
open scoped BigOperators

abbrev Schedule := Fin 3
abbrev Resource (K : Type) := (Schedule × (K × Bool)) ⊕ K
variable {C K : Type} [Fintype C] [DecidableEq C] [DecidableEq K]

private def tag {A : Type} (i : Schedule) : A ↪ Schedule × A :=
  ⟨Prod.mk i,fun _ _ h => congrArg Prod.snd h⟩

def Exceptional (raw : Raw C K) (c : C) (k : K) :=
  RepeatedAt raw c k ∧ ∀ b, (neighbors raw (k,b)).card=2

private instance eligibleDec (raw : Raw C K) (c : C) (k : K) : Decidable (Exceptional raw c k) := by
  unfold Exceptional RepeatedAt; infer_instance

def eligible (raw : Raw C K) (c : C) : Finset K := ((raw c).image Prod.fst).filter (Exceptional raw c)

@[simp] theorem mem_eligible {raw : Raw C K} {c : C} {k : K} :
    k ∈ eligible raw c ↔ Exceptional raw c k := by
  refine ⟨fun h => (mem_filter.mp h).2,fun h => ?_⟩
  exact mem_filter.mpr ⟨mem_image.mpr ⟨(k,false),h.1.2.2.1,rfl⟩,h⟩

def options (raw : Raw C K) (x : Schedule × C) : Finset (Resource K) :=
  ((row raw x.2).map (tag x.1)).disjSum (eligible raw x.2)

private def slice (s : Finset (Schedule × C)) (i : Schedule) :=
  (s.filter (fun x => x.1=i)).image Prod.snd

omit [Fintype C] in
@[simp] private theorem mem_slice {s : Finset (Schedule × C)} {i : Schedule} {c : C} :
    c∈slice s i ↔ (i,c)∈s := by
  constructor
  · intro h
    obtain ⟨⟨j,d⟩,hd,eq⟩ := mem_image.mp h
    obtain ⟨mem,he⟩ := mem_filter.mp hd
    change j=i at he
    change d=c at eq
    simpa [he,eq] using mem
  · intro h; exact mem_image.mpr ⟨(i,c),mem_filter.mpr ⟨h,rfl⟩,rfl⟩

private def group {A : Type} [DecidableEq A] (a : Schedule → Finset A) :=
  univ.biUnion (fun i => (a i).map (tag i))

@[simp] private theorem mem_group {A : Type} [DecidableEq A] {a : Schedule → Finset A}
    {i : Schedule} {r : A} : (i,r) ∈ group a ↔ r∈a i := by
  constructor
  · intro h
    obtain ⟨j,_,hj⟩ := mem_biUnion.mp h
    obtain ⟨v,hv,eq⟩ := mem_map.mp hj
    have fst : j=i := congrArg Prod.fst eq
    have snd : v=r := congrArg Prod.snd eq
    simpa [fst,snd] using hv
  · intro h
    exact mem_biUnion.mpr ⟨i,mem_univ _,mem_map.mpr ⟨r,h,rfl⟩⟩

private theorem group_card {A : Type} [DecidableEq A] (a : Schedule → Finset A) :
    (group a).card = ∑ i, (a i).card := by
  unfold group
  rw [card_biUnion]
  · simp
  · intro i _ j _ diff
    apply Finset.disjoint_left.mpr
    intro x h g
    obtain ⟨r,_,rfl⟩ := mem_map.mp h
    obtain ⟨q,_,eq⟩ := mem_map.mp g
    exact diff (congrArg Prod.fst eq).symm

theorem three_schedules (raw : Raw C K)
    (size : ∀ c, (raw c).card = 3 ∨ 5 ≤ (raw c).card)
    (cap : ∀ e, (neighbors raw e).card ≤ 2) :
    ∃ assign : Schedule × C → Resource K, Function.Injective assign ∧
      ∀ x, assign x ∈ options raw x := by
  classical
  apply (Finset.all_card_le_biUnion_card_iff_existsInjective' (options raw)).mp
  intro s
  let X := slice s
  let normal := fun i => used raw (X i)
  let bonus := univ.biUnion (fun i => (X i).biUnion (eligible raw))
  have split : group X = s := by ext ⟨i,c⟩; simp [X]
  have neighborsEq : s.biUnion (options raw) = (group normal).disjSum bonus := by
    ext z
    cases z with
    | inl z =>
      obtain ⟨i,r⟩ := z
      simp only [mem_biUnion,options,inl_mem_disjSum,mem_group,normal,used]
      constructor
      · rintro ⟨⟨j,c⟩,h,mem⟩
        obtain ⟨q,hq,eq⟩ := mem_map.mp mem
        have fst : j=i := congrArg Prod.fst eq
        have snd : q=r := congrArg Prod.snd eq
        exact ⟨c,mem_slice.mpr (fst ▸ h),snd ▸ hq⟩
      · rintro ⟨c,h,mem⟩
        exact ⟨(i,c),mem_slice.mp h,mem_map.mpr ⟨r,mem,rfl⟩⟩
    | inr k =>
      simp only [mem_biUnion,options,inr_mem_disjSum,bonus,mem_univ,true_and]
      constructor
      · rintro ⟨⟨i,c⟩,h,mem⟩; exact ⟨i,c,mem_slice.mpr h,mem⟩
      · rintro ⟨i,c,h,mem⟩; exact ⟨(i,c),mem_slice.mp h,mem⟩
  have limit (i : Schedule) : 3*((X i).card-(normal i).card) ≤ bonus.card := by
    apply (deficiency raw size cap (X i)).trans (card_le_card ?_)
    intro k hk
    obtain ⟨_,both,c,hc,rp⟩ := mem_filter.mp hk
    have full (b : Bool) : (neighbors raw (k,b)).card=2 := by
      have lo : slotUse raw (X i) k b ≤ (neighbors raw (k,b)).card :=
        card_le_card (filter_subset_filter _ (subset_univ _))
      rw [both b] at lo
      exact le_antisymm (cap _) lo
    exact mem_biUnion.mpr ⟨i,mem_univ _,mem_biUnion.mpr ⟨c,hc,mem_eligible.mpr ⟨rp,full⟩⟩⟩
  rw [neighborsEq,card_disjSum,group_card,←split,group_card]
  have h0 := limit 0
  have h1 := limit 1
  have h2 := limit 2
  simp only [Fin.sum_univ_three]
  omega

/-- Resolve an additional request by giving its triangle the physical slot
unoccupied by the primary request in this square. -/
private theorem realize (raw : Raw C K) (i : Schedule) (f : C → Resource K)
    (inj : Function.Injective f) (legal : ∀ c, f c ∈ options raw (i,c)) :
    ∃ p : C → K × Bool, Function.Injective p ∧ ∀ c, p c ∈ raw c ∧
      (f c = .inl (i,key (sourceMerge raw) (p c)) ∨
       f c = .inr (p c).1 ∧ Exceptional raw c (p c).1) := by
  classical
  have seeds (c) : ∃ e∈raw c, f c = .inl (i,key (sourceMerge raw) e) ∨
      f c = .inr e.1 ∧ Exceptional raw c e.1 := by
    rcases mem_disjSum.mp (legal c) with ⟨_,h,eq⟩|⟨k,h,eq⟩
    · obtain ⟨r,hr,rfl⟩ := mem_map.mp h
      obtain ⟨e,he,rfl⟩ := mem_image.mp hr
      exact ⟨e,he,Or.inl eq.symm⟩
    · have rep := mem_eligible.mp h
      exact ⟨(k,false),rep.1.2.2.1,Or.inr ⟨eq.symm,rep⟩⟩
  choose q member how using seeds
  let base (c : C) := f c = .inl (i,key (sourceMerge raw) (q c))
  let taken (k : K) := ∃ c, base c ∧ q c=(k,false)
  let p (c : C) : K × Bool := match f c with
    | .inl _ => q c
    | .inr k => (k,decide (taken k))
  have base_rules (c : C) (reg : base c) : p c=q c ∧ f c=.inl (i,key (sourceMerge raw) (p c)) := by
    change f c = _ at reg
    simp [p,reg]
  have bonus_rules (c : C) (notReg : ¬base c) :
      f c = .inr (q c).1 ∧ Exceptional raw c (q c).1 ∧ p c=((q c).1,decide (taken (q c).1)) := by
    obtain ⟨eq,rp⟩ := (how c).resolve_left notReg
    exact ⟨eq,rp,by simp [p,eq]⟩
  have different (a b : C) (ha : base a) (hb : ¬base b) : p a ≠ p b := by
    intro eq
    obtain ⟨aa,fa⟩ := base_rules a ha
    obtain ⟨_,rep,pb⟩ := bonus_rules b hb
    let k := (q b).1
    have same : q a=(k,decide (taken k)) := aa ▸ pb ▸ eq
    have collide (x : C) (hx : base x) (sx : (q x).1 = k) : x=a := by
      apply inj
      change f x = .inl (i,key (sourceMerge raw) (q x)) at hx
      rw [hx,fa,aa]
      have sk := congrArg Prod.fst same
      simp only [key,sx,sk,rep.1.2.1,if_true]
    by_cases h : taken k
    · obtain ⟨x,hx,usedFalse⟩ := h
      have first := congrArg Prod.fst usedFalse
      have xa := collide x hx first
      rw [xa] at usedFalse
      have yes : taken k := ⟨x,hx,xa ▸ usedFalse⟩
      rw [usedFalse,decide_eq_true yes] at same
      simp at same
    · exact h ⟨a,ha,by simpa [h] using same⟩
  refine ⟨p,?_,?_⟩
  · intro a b eq
    by_cases aa : base a <;> by_cases bb : base b
    · exact inj ((base_rules a aa).2.trans (eq ▸ (base_rules b bb).2.symm))
    · exact False.elim (different a b aa bb eq)
    · exact False.elim (different b a bb aa eq.symm)
    · obtain ⟨fa,_,sa⟩ := bonus_rules a aa
      obtain ⟨fb,_,sb⟩ := bonus_rules b bb
      have ids := congrArg Prod.fst eq
      rw [sa,sb] at ids
      exact inj (fa.trans (ids ▸ fb.symm))
  · intro c
    by_cases h : base c
    · obtain ⟨same,fc⟩ := base_rules c h
      exact ⟨same ▸ member c,Or.inl fc⟩
    · obtain ⟨fc,rep,pc⟩ := bonus_rules c h
      rw [pc]
      refine ⟨?_,Or.inr ⟨fc,rep⟩⟩
      cases decide (taken (q c).1)
      · exact rep.1.2.2.1
      · exact rep.1.2.2.2

/-- All three schedules use distinct physical edges. If two cycles share
an original key, one of the cycles is a triangle visiting both slots of
this square. Every square is available for that role in at most one schedule. -/
theorem representatives (raw : Raw C K)
    (size : ∀ c, (raw c).card = 3 ∨ 5 ≤ (raw c).card)
    (cap : ∀ e, (neighbors raw e).card ≤ 2) :
    ∃ (p : Schedule → C → K × Bool) (exception : Schedule → K → Prop),
      (∀ i, Function.Injective (p i)) ∧ (∀ i c, p i c ∈ raw c) ∧
      (∀ i j k, exception i k → exception j k → i=j) ∧
      (∀ i a b, a≠b → key (sourceMerge raw) (p i a) = key (sourceMerge raw) (p i b) →
        exception i (p i a).1 ∧ (Exceptional raw a (p i a).1 ∨ Exceptional raw b (p i a).1)) := by
  classical
  obtain ⟨f,inj,hit⟩ := three_schedules raw size cap
  have one (i) := realize raw i (fun c => f (i,c))
    (fun _ _ h => congrArg Prod.snd (inj h)) (fun c => hit (i,c))
  choose p unique made using one
  let exception (i : Schedule) (k : K) := ∃ c, f (i,c) = .inr k
  refine ⟨p,exception,unique,fun i c => (made i c).1,?_,?_⟩
  · rintro i j k ⟨a,ha⟩ ⟨b,hb⟩
    exact congrArg Prod.fst (inj (ha.trans hb.symm))
  · intro i a b ab eq
    have same := congrArg Prod.fst eq
    change (p i a).1 = (p i b).1 at same
    rcases (made i a).2 with reg | ⟨h,r⟩
    · rcases (made i b).2 with reg' | ⟨h,r⟩
      · exact False.elim (ab (congrArg Prod.snd (inj (reg.trans (eq ▸ reg'.symm)))))
      · exact ⟨⟨b,same ▸ h⟩,Or.inr (same ▸ r)⟩
    · exact ⟨⟨a,h⟩,Or.inl r⟩

/-- The existing polynomial bipartite assignment procedure computes the
three schedules together in one call on the explicitly enumerated graph. -/
theorem scheduled_run [Fintype K] (raw : Raw C K)
    (size : ∀ c, (raw c).card = 3 ∨ 5 ≤ (raw c).card)
    (cap : ∀ e, (neighbors raw e).card ≤ 2)
    (cs : List (Schedule × C)) (rs : List (Resource K)) (dc : cs.Nodup) (dr : rs.Nodup)
    (hc : ∀ x, x∈cs) (hr : ∀ r, r∈rs) :
    let a := (OrdinaryHallAlgorithm.run cs rs hc hr (options raw)).result
    (∀ x, ∃ r ∈ options raw x, a x = some r) ∧ (∀ x y r, a x = some r → a y = some r → x=y) :=
  OrdinaryHallAlgorithm.correct cs rs dc dr hc hr _ (three_schedules raw size cap)

private theorem third : ∀ v w : Schedule → Bool,
    (∀ i j, v i=true → v j=true → i=j) → (∀ i j, w i=true → w j=true → i=j) →
    ∃ i, v i=false ∧ w i=false := by decide

/-- Two arbitrary designated squares can simultaneously keep the original
capacity of one request per merged key. -/
theorem protect_two (raw : Raw C K)
    (size : ∀ c, (raw c).card = 3 ∨ 5 ≤ (raw c).card)
    (cap : ∀ e, (neighbors raw e).card ≤ 2) (u v : K) :
    ∃ p : C → K × Bool, Function.Injective p ∧ (∀ c, p c∈raw c) ∧
      ∀ a b, (p a).1=u ∨ (p a).1=v →
        key (sourceMerge raw) (p a)=key (sourceMerge raw) (p b) → a=b := by
  classical
  obtain ⟨p,exc,inj,mem,unique,collide⟩ := representatives raw size cap
  have one (k) (i j : Schedule) (h : decide (exc i k)=true) (g : decide (exc j k)=true) :=
    unique i j k (of_decide_eq_true h) (of_decide_eq_true g)
  obtain ⟨i,hu,hv⟩ := third (fun j => decide (exc j u)) (fun j => decide (exc j v)) (one u) (one v)
  refine ⟨p i,inj i,mem i,?_⟩
  intro a b site eq
  by_contra diff
  have hit := (collide i a b diff eq).1
  rcases site with left|right
  · exact (of_decide_eq_false hu) (left ▸ hit)
  · exact (of_decide_eq_false hv) (right ▸ hit)

def charged (raw : Raw C K) (p : C → K × Bool) (k : K) : Bool :=
  decide (∃ a b, a≠b ∧ (p a).1=k ∧ key (sourceMerge raw) (p a)=key (sourceMerge raw) (p b))

/-- The weight of all squares on which the original capacity is exceeded
is at most one third of the total in at least one physical assignment. -/
theorem one_third (raw : Raw C K)
    (size : ∀ c, (raw c).card = 3 ∨ 5 ≤ (raw c).card)
    (cap : ∀ e, (neighbors raw e).card ≤ 2) (sites : Finset K) (cost : K → ℕ) :
    ∃ p : C → K × Bool, Function.Injective p ∧ (∀ c, p c∈raw c) ∧
      3 * (∑ k ∈ sites, if charged raw p k then cost k else 0) ≤ ∑ k ∈ sites, cost k := by
  obtain ⟨p,exc,inj,mem,unique,collide⟩ := representatives raw size cap
  have active (i k) (h : charged raw (p i) k) : exc i k := by
    obtain ⟨a,b,diff,eq,same⟩ := of_decide_eq_true h
    exact eq ▸ (collide i a b diff same).1
  let bill (i : Schedule) (k : K) := if charged raw (p i) k then cost k else 0
  have localBill (k : K) : bill 0 k + bill 1 k + bill 2 k ≤ cost k := by
    have separate (i j : Schedule) (ne : i≠j) (h : charged raw (p i) k) :
        charged raw (p j) k=false := by
      cases hj : charged raw (p j) k
      · rfl
      · exact False.elim (ne (unique i j k (active i k h) (active j k hj)))
    by_cases h : charged raw (p 0) k=true
    · simp [bill,h,separate 0 1 (by decide) h,separate 0 2 (by decide) h]
    · by_cases g : charged raw (p 1) k=true
      · simp [bill,h,g,separate 1 2 (by decide) g]
      · cases q : charged raw (p 2) k <;> simp [bill,h,g,q]
  have sum := sum_le_sum (s:=sites) (fun k _ => localBill k)
  simp only [sum_add_distrib] at sum
  have existsGood : ∃ i, 3 * (∑ k ∈ sites, bill i k) ≤ ∑ k ∈ sites, cost k := by
    by_contra! h
    have a := h 0
    have b := h 1
    have c := h 2
    omega
  obtain ⟨i,bound⟩ := existsGood
  exact ⟨p i,inj i,mem i,bound⟩

/-- Four simultaneous schedules with pairwise disjoint exceptional squares
are impossible on the incidence dimensions of the twelve-city example:
each schedule maps four rows into only three original square identifiers. -/
theorem four_impossible (square : Fin 4 → Fin 4 → Fin 3)
    (exc : Fin 4 → Fin 3 → Prop)
    (collision : ∀ i a b, a≠b → square i a=square i b → exc i (square i a)) :
    ¬∀ i j k, exc i k → exc j k → i=j := by
  classical
  intro disj
  have small : ¬∃ f : Fin 4 → Fin 3, Function.Injective f := by
    rintro ⟨f,inj⟩
    have lim := Fintype.card_le_of_injective f inj
    simp at lim
  have each (i) : ∃ k, exc i k := by
    by_contra! none
    apply small
    exact ⟨square i,fun a b eq => by
      by_contra ne
      exact none _ (collision i a b ne eq)⟩
  choose occupied hit using each
  exact small ⟨occupied,fun {i j} eq => disj i j _ (hit i) (eq ▸ hit j)⟩

end OrdinaryHallCoordinated
#print axioms OrdinaryHallCoordinated.three_schedules
#print axioms OrdinaryHallCoordinated.representatives
#print axioms OrdinaryHallCoordinated.scheduled_run
#print axioms OrdinaryHallCoordinated.protect_two
#print axioms OrdinaryHallCoordinated.one_third
#print axioms OrdinaryHallCoordinated.four_impossible
