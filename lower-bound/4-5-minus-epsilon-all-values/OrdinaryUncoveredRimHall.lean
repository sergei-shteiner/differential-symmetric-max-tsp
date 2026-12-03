import OrdinaryTightRainbowPorts
import OrdinarySourceOrientation

/-! Five colored cuts, each assigned a distinct unused edge occurrence.
A cut must meet the specified city when its color has an external port. -/
namespace OrdinaryUncoveredRimHall
open Finset OrdinaryColors
variable {K : Type*} [Fintype K] [DecidableEq K]

def meets (e : Edge) (v : Nat) : Bool := e.1==v || e.2==v

def incident (key : K → Edge) (v : Nat) : Finset K :=
  univ.filter (fun k => meets (key k) v)

def load (q : Finset (Fin 5)) (site : Fin 5 → Nat) (v : Nat) :=
  (q.filter (fun i => site i=v)).card

/-- Each cut slot has two endpoints. A requested city has at least two
more incident slots than requests. These local conditions imply Hall for
all five colors, including those with no endpoint request. -/
theorem assign (key : K → Edge) (requested : Finset (Fin 5)) (site : Fin 5 → Nat)
    (enough : 5 ≤ Fintype.card K)
    (room : ∀ i∈requested,load requested site (site i)+2 ≤ (incident key (site i)).card) :
    ∃ f : Fin 5 → K, Function.Injective f ∧ ∀ i∈requested,meets (key (f i)) (site i) := by
  classical
  let opt (i : Fin 5) := if i∈requested then incident key (site i) else univ
  have hall (s : Finset (Fin 5)) : s.card ≤ (s.biUnion opt).card := by
    let N := s.biUnion opt
    have sc : s.card≤5 := (card_le_card (subset_univ s)).trans_eq (by simp)
    by_cases sub : s⊆requested
    · let V := s.image site
      have neighbors {v} (hv : v∈V) : incident key v ⊆ N := by
        obtain ⟨i,hi,rfl⟩ := mem_image.mp hv
        exact fun k hk => mem_biUnion.mpr ⟨i,hi,by simpa only [opt,if_pos (sub hi)] using hk⟩
      have cap {v} (hv : v∈V) : load s site v+2≤(incident key v).card := by
        obtain ⟨i,hi,rfl⟩ := mem_image.mp hv
        exact (Nat.add_le_add_right (card_le_card (filter_subset_filter _ sub)) 2).trans (room i (sub hi))
      by_cases heavy : ∃ v∈V,3≤load s site v
      · obtain ⟨v,hv,m⟩ := heavy
        have h := cap hv
        exact (by omega : s.card≤(incident key v).card).trans (card_le_card (neighbors hv))
      · let touch (v : Nat) (k : K) : Prop := meets (key k) v=true
        have atMost (k : K) : (V.filter (fun v => touch v k)).card≤2 := by
          have hs : V.filter (fun v => touch v k) ⊆ {(key k).1,(key k).2} := by
            intro v hv; have h := (mem_filter.mp hv).2
            change meets (key k) v=true at h
            simp only [meets,Bool.or_eq_true,beq_iff_eq] at h
            simpa only [mem_insert,mem_singleton] using h.imp Eq.symm Eq.symm
          exact (card_le_card hs).trans ((card_insert_le _ _).trans_eq (by simp))
        have above (v : Nat) (hv : v∈V) : N.filter (touch v)=incident key v := by
          ext k
          have inclusion := neighbors hv
          simp only [mem_filter,incident,mem_univ,true_and,touch]
          exact ⟨And.right,fun e => ⟨inclusion (mem_filter.mpr ⟨mem_univ _,e⟩),e⟩⟩
        have localBound (v : Nat) (hv : v∈V) :
            2*load s site v≤(N.filter (touch v)).card := by
          rw [above v hv]
          have small : ¬3≤load s site v := fun h => heavy ⟨v,hv,h⟩
          have h := cap hv; omega
        have double : (∑v∈V,(N.filter (touch v)).card) =
            ∑k∈N,(V.filter (fun v => touch v k)).card := by
          simp_rw [card_eq_sum_ones,sum_filter]
          exact sum_comm
        have lo := sum_le_sum localBound
        have hi := sum_le_sum (s:=N) (g:=fun _ => 2) (fun k _ => atMost k)
        have mass : (∑v∈V,load s site v) = s.card := (card_eq_sum_card_image site s).symm
        rw [←mul_sum,mass] at lo
        simp only [sum_const,nsmul_eq_mul,Nat.cast_id] at hi
        change (∑k∈N,(V.filter (fun v => touch v k)).card)≤N.card*2 at hi
        change s.card≤N.card
        omega
    · obtain ⟨i,hi,away⟩ := Finset.not_subset.mp sub
      have all : (univ : Finset K)⊆s.biUnion opt := by
        exact fun k hk => mem_biUnion.mpr ⟨i,hi,by simp [opt,away]⟩
      exact sc.trans (enough.trans (by simpa using card_le_card all))
  obtain ⟨f,inj,hit⟩ := (all_card_le_biUnion_card_iff_existsInjective' opt).mp hall
  exact ⟨f,inj,fun i hi => by simpa [opt,hi,incident] using hit i⟩

end OrdinaryUncoveredRimHall
#print axioms OrdinaryUncoveredRimHall.assign
