import OrdinaryHallMatching
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Sigma
import Mathlib.Tactic.FinCases

/-! Label a triangle edge by its opposite city. Keeping the two other
edges makes that city the middle of the path, so a row may omit exactly
an edge whose label is absent from its requested endpoint cities. -/
namespace OrdinaryExteriorTriangleQuota
open Finset
open scoped BigOperators

abbrev City := Fin 3
abbrev Color := Fin 5
abbrev Requests := Color → Finset City

def Assigned (req : Requests) (q : City → Nat) : Prop :=
  ∃f : Color → City, (∀i,f i∉req i) ∧ ∀e,(univ.filter (fun i => f i=e)).card=q e

private def allowed (req : Requests) (i : Color) : Finset City := univ \ req i

private def trapped (req : Requests) (T : Finset City) : Finset Color :=
  univ.filter (fun i => allowed req i ⊆ T)

private def slots (q : City → Nat) (T : Finset City) : Finset ((e : City) × Fin (q e)) :=
  T.sigma (fun _ => univ)

private theorem slots_card (q : City → Nat) (T : Finset City) : (slots q T).card = ∑e∈T,q e := by
  simp [slots]

private theorem slots_mem (q : City → Nat) (T : Finset City) (x : (e : City) × Fin (q e)) :
    x∈slots q T ↔ x.1∈T := by simp [slots]

private theorem assigned_iff (req : Requests) (q : City → Nat) (mass : ∑e,q e=5) :
    Assigned req q ↔ ∀T,(trapped req T).card≤∑e∈T,q e := by
  constructor
  · rintro ⟨f,ok,fib⟩ T
    have sub : trapped req T ⊆ univ.filter (fun i => f i∈T) := by
      intro i hi
      have contain := (mem_filter.mp hi).2
      exact mem_filter.mpr ⟨mem_univ _,contain (by simp [allowed,ok i])⟩
    have counts := sum_card_fiberwise_eq_card_filter (univ : Finset Color) T f
    simpa only [←counts,fib] using card_le_card sub
  · intro hall
    let row (i : Color) := slots q (allowed req i)
    have expand (s : Finset Color) : s.biUnion row = slots q (s.biUnion (allowed req)) := by
      ext z
      simp only [row,mem_biUnion,slots_mem]
    obtain ⟨pick,inj,hit⟩ := (all_card_le_biUnion_card_iff_existsInjective' row).mp (by
      intro s
      have all : s⊆trapped req (s.biUnion (allowed req)) := by
        intro i hi
        exact mem_filter.mpr ⟨mem_univ _,fun _ he => mem_biUnion.mpr ⟨i,hi,he⟩⟩
      rw [expand,slots_card]
      exact (card_le_card all).trans (hall _))
    have onto : Function.Surjective pick := ((Fintype.bijective_iff_injective_and_card pick).mpr
      ⟨inj,by simp [Fintype.card_sigma,mass]⟩).2
    refine ⟨fun i => (pick i).1,fun i => (mem_sdiff.mp ((slots_mem ..).mp (hit i))).2,fun e => ?_⟩
    let fiber := univ.filter (fun i => (pick i).1=e)
    have eq : fiber.image pick = slots q {e} := by
      ext z
      rw [slots_mem,mem_singleton,mem_image]
      constructor
      · rintro ⟨i,hi,rfl⟩
        exact (mem_filter.mp hi).2
      · intro same
        obtain ⟨i,rfl⟩ := onto z
        exact ⟨i,mem_filter.mpr ⟨mem_univ _,same⟩,rfl⟩
    rw [←card_image_of_injective fiber inj,eq,slots_card,sum_singleton]

/-- The nontrivial Hall tests are the three pairs of forced endpoint
cities and the three single-city incidences. -/
theorem quota (req : Requests) (q : City → Nat) (mass : ∑e,q e=5) (ports : ∀i,(req i).card≤2) :
    Assigned req q ↔
      (∀e,(univ.filter (fun i => req i=univ.erase e)).card≤q e) ∧
      (∀e,(univ.filter (fun i => e∈req i)).card≤5-q e) := by
  have one (e : City) : trapped req {e}=univ.filter (fun i => req i=univ.erase e) := by
    have h : ∀(a : Finset City) (v : City),a.card≤2 → (univ \ a⊆{v} ↔ a=univ.erase v) := by decide
    ext i
    simp only [trapped,allowed,mem_filter,mem_univ,true_and]
    exact h _ _ (ports i)
  have two (e : City) : trapped req (univ.erase e)=univ.filter (fun i => e∈req i) := by
    have h : ∀(a : Finset City) (v : City),univ \ a⊆univ.erase v ↔ v∈a := by decide
    ext i
    simp [trapped,allowed,h]
  have twoSum (e : City) : ∑v∈univ.erase e,q v = 5-q e := by
    have total := sum_erase_add univ q (mem_univ e)
    omega
  rw [assigned_iff req q mass]
  constructor
  · intro all
    exact ⟨fun e => by simpa only [one,sum_singleton] using all {e},
      fun e => by simpa only [two,twoSum] using all (univ.erase e)⟩
  · rintro ⟨forced,site⟩ T
    have casesT : ∀T : Finset City, T=∅ ∨ (∃e,T={e}) ∨ (∃e,T=univ.erase e) ∨ T=univ := by decide
    rcases casesT T with rfl | ⟨e,rfl⟩ | ⟨e,rfl⟩ | rfl
    · have h : ∀a : Finset City, a.card≤2 → ¬(univ \ a⊆∅) := by decide
      have clear : trapped req ∅=∅ := by
        ext i
        simp only [trapped,allowed,mem_filter,mem_univ,true_and,Finset.not_mem_empty,iff_false]
        exact h _ (ports i)
      simp [clear]
    · simpa only [one,sum_singleton] using forced e
    · simpa only [two,twoSum] using site e
    · simp [mass,trapped]

/-- A tight triangle has ten internal copies. At city e, exactly
10 − a e of these are incident. A total degree bound of nine supplies
all three single-city incidence tests. Only the forced pairs remain. -/
theorem tight (req : Requests) (a : City → Nat) (mass : ∑e,a e=10) (cap : ∀e,a e≤5)
    (ports : ∀i,(req i).card≤2)
    (degree : ∀e,(univ.filter (fun i => e∈req i)).card+(10-a e)≤9) :
    Assigned req (fun e => 5-a e) ↔
      ∀e,(univ.filter (fun i => req i=univ.erase e)).card≤5-a e := by
  have total : ∑e, (5-a e)=5 := by
    rw [Fin.sum_univ_three] at mass ⊢
    have := cap 0; have := cap 1; have := cap 2; omega
  rw [quota req _ total ports]
  exact ⟨And.left,fun forced => ⟨forced,fun e => by have := cap e; have := degree e; omega⟩⟩


/-- If the city degrees are at most eight, every assignment of at most
two distinct endpoint requests per colour is packable. The two endpoints
of a forced pair charge two separate copies of the city incidence bound. -/
theorem degree_eight (req : Requests) (a : City → Nat) (mass : ∑e,a e=10) (cap : ∀e,a e≤5)
    (ports : ∀i,(req i).card≤2)
    (degree : ∀e,(univ.filter (fun i => e∈req i)).card+(10-a e)≤8) :
    Assigned req (fun e => 5-a e) := by
  apply (tight req a mass cap ports (fun e => (degree e).trans (by decide))).mpr
  intro e
  have count (f : City) (ne : f≠e) : (univ.filter (fun i => req i=univ.erase e)).card ≤
      (univ.filter (fun i => f∈req i)).card := by
    apply card_le_card
    intro i hi
    exact mem_filter.mpr ⟨mem_univ _,by rw [(mem_filter.mp hi).2]; simp [ne]⟩
  have bound (f g : City) (fu : f≠e) (gu : g≠e) (eq : a f+a g+a e=10) :
      (univ.filter (fun i => req i=univ.erase e)).card≤5-a e := by
    have := count f fu; have := count g gu; have := degree f; have := degree g; have := cap e
    omega
  rw [Fin.sum_univ_three] at mass
  fin_cases e
  · exact bound 1 2 (by decide) (by decide) (by change a 1+a 2+a 0=10; omega)
  · exact bound 0 2 (by decide) (by decide) (by change a 0+a 2+a 1=10; omega)
  · exact bound 0 1 (by decide) (by decide) mass


/-- For arbitrary signed edge prices, exact omission quotas reproduce
the weight of every internal copy. -/
theorem weight (f : Color → City) (a : City → Nat) (w : City → Int) (cap : ∀e,a e≤5)
    (quota : ∀e,(univ.filter (fun i => f i=e)).card=5-a e) :
    ∑ i, ∑ e, (if f i≠e then w e else 0) = ∑ e, (a e:Int)*w e := by
  rw [sum_comm]
  apply sum_congr rfl
  intro e _
  have both := filter_card_add_filter_neg_card_eq_card (s:=(univ : Finset Color)) (fun i => f i=e)
  rw [quota e,card_univ,Fintype.card_fin] at both
  change 5-a e+(univ.filter (fun i => f i≠e)).card=5 at both
  have count : (univ.filter (fun i => f i≠e)).card=a e := by have := cap e; omega
  rw [←sum_filter]
  simp only [sum_const,count,nsmul_eq_mul]


/-- With maximum degree nine, an obstruction has one of two multiplicity
patterns. The forced requests overload exactly one omission slot in
either pattern. Here e is the edge joining the two forced ports. -/
theorem degree_nine_obstruction (req : Requests) (a : City → Nat) (mass : ∑e,a e=10)
    (cap : ∀e,a e≤5) (ports : ∀i,(req i).card≤2)
    (degree : ∀e,(univ.filter (fun i => e∈req i)).card+(10-a e)≤9) :
    ¬Assigned req (fun e => 5-a e) ↔
      ∃ e f g : City,f≠e ∧ g≠e ∧ f≠g ∧
        let k := (univ.filter (fun i => req i=univ.erase e)).card
        (a e=4 ∧ a f=3 ∧ a g=3 ∧ k=2) ∨
        (a e=5 ∧ ((a f=2 ∧ a g=3) ∨ (a f=3 ∧ a g=2)) ∧ k=1) := by
  rw [tight req a mass cap ports degree,not_forall]
  constructor
  · rintro ⟨e,over⟩
    have counts (f : City) (ne : f≠e) : (univ.filter (fun i => req i=univ.erase e)).card ≤
        (univ.filter (fun i => f∈req i)).card := by
      apply card_le_card
      intro i hi
      exact mem_filter.mpr ⟨mem_univ _,by rw [(mem_filter.mp hi).2]; simp [ne]⟩
    have other : ∃f g : City,f≠e ∧ g≠e ∧ f≠g ∧ a f+a g+a e=10 := by
      rw [Fin.sum_univ_three] at mass
      fin_cases e
      · exact ⟨1,2,by decide,by decide,by decide,by change a 1+a 2+a 0=10; omega⟩
      · exact ⟨0,2,by decide,by decide,by decide,by change a 0+a 2+a 1=10; omega⟩
      · exact ⟨0,1,by decide,by decide,by decide,mass⟩
    obtain ⟨f,g,fe,ge,fg,account⟩ := other
    refine ⟨e,f,g,fe,ge,fg,?_⟩
    have := counts f fe; have := counts g ge; have := degree f; have := degree g; have := cap e
    dsimp only
    omega
  · rintro ⟨e,f,g,_,_,_,cases⟩
    refine ⟨e,?_⟩
    dsimp only at cases
    omega

end OrdinaryExteriorTriangleQuota
#print axioms OrdinaryExteriorTriangleQuota.quota
#print axioms OrdinaryExteriorTriangleQuota.tight
#print axioms OrdinaryExteriorTriangleQuota.degree_eight
#print axioms OrdinaryExteriorTriangleQuota.weight
#print axioms OrdinaryExteriorTriangleQuota.degree_nine_obstruction
