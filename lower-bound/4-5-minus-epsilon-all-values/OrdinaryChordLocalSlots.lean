import OrdinaryUncoveredRimPaths

/-! Complete a partial assignment of exterior ports while retaining every
reserved spanning path. The other slots are distinct occurrences of rim
edges available for opening a cycle. -/
namespace OrdinaryChordLocalSlots
open Finset OrdinaryUncoveredRimHall OrdinaryColors
set_option maxHeartbeats 600000
variable {K : Type*} [Fintype K] [DecidableEq K]

omit [Fintype K] in
private theorem arrange (ks : List K) (distinct : ks.Nodup) (len : ks.length=5)
    (Q : Finset (Fin 5)) (f : Fin 5 → K) (inj : Function.Injective f)
    (live : ∀ i∈Q,f i∈ks) :
    ∃ g : Fin 5 → K,((List.finRange 5).map g).Perm ks ∧ ∀i∈Q,g i=f i := by
  classical
  let V := ks.toFinset
  let options (i : Fin 5) : Finset K := if i∈Q then {f i} else V
  have hall (s : Finset (Fin 5)) : s.card≤(s.biUnion options).card := by
    by_cases sub : s⊆Q
    · have h : s.image f ⊆ s.biUnion options := by
        intro k hk; obtain ⟨i,hi,rfl⟩ := mem_image.mp hk
        exact mem_biUnion.mpr ⟨i,hi,by simp [options,sub hi]⟩
      exact (card_image_of_injective s inj).symm.le.trans (card_le_card h)
    · obtain ⟨i,hi,away⟩ := Finset.not_subset.mp sub
      have h : V⊆s.biUnion options := fun _ hk => mem_biUnion.mpr ⟨i,hi,by simpa [options,away] using hk⟩
      have size : V.card=5 := (List.toFinset_card_of_nodup distinct).trans len
      exact (show s.card≤5 by simpa using card_le_card (subset_univ s)).trans (size.symm.le.trans (card_le_card h))
  obtain ⟨g,injg,hg⟩ := (all_card_le_biUnion_card_iff_existsInjective' options).mp hall
  have same (i : Fin 5) (hi : i∈Q) : g i=f i := by simpa [options,hi] using hg i
  have inside (i : Fin 5) : g i∈ks := by
    by_cases hi : i∈Q
    · rw [same i hi]; exact live i hi
    · simpa [options,hi,V] using hg i
  have a := (List.nodup_finRange 5).map injg
  refine ⟨g,?_,same⟩
  have sub : ((List.finRange 5).map g).toFinset ⊆ ks.toFinset := by
    intro k hk
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hk)
    exact List.mem_toFinset.mpr (inside i)
  have le : ks.toFinset.card≤((List.finRange 5).map g).toFinset.card := by
    rw [List.toFinset_card_of_nodup a,List.toFinset_card_of_nodup distinct,len]
    simp
  have eq := Finset.eq_of_subset_of_card_le sub le
  apply (List.perm_ext_iff_of_nodup a distinct).mpr
  intro k; simpa using Finset.ext_iff.mp eq k

/-- All mandatory slots are retained; exactly 5-q ordinary slots are used.
The chosen colors respect all prescribed physical-city ports. -/
theorem select {q s : Nat} (key : Fin q ⊕ Fin s → Edge)
    (Q : Finset (Fin 5)) (site : Fin 5 → Nat) (space : Q.card+q≤5) (enough : 5≤q+s)
    (room : ∀i∈Q,load Q site (site i)+2≤(incident key (site i)).card) :
    ∃ chosen : List (Fin s),chosen.Nodup ∧ chosen.length=5-q ∧
      ∃ g : Fin 5 → Fin q ⊕ Fin s,
        ((List.finRange 5).map g).Perm ((List.finRange q).map Sum.inl ++ chosen.map Sum.inr) ∧
        ∀i∈Q,meets (key (g i)) (site i)=true := by
  classical
  obtain ⟨f,inj,hf⟩ := assign key Q site (by simpa using enough) room
  let asked := (Q.image f).toRight
  have small : asked.card≤5-q := by
    have h : asked.card≤(Q.image f).card := Finset.card_toRight_le
    rw [card_image_of_injective _ inj] at h; omega
  obtain ⟨S,more,size⟩ := Finset.exists_superset_card_eq small (by simp; omega : 5-q≤Fintype.card (Fin s))
  let chosen := S.toList
  have nd : chosen.Nodup := S.nodup_toList
  have ln : chosen.length=5-q := (S.length_toList).trans size
  let ks : List (Fin q ⊕ Fin s) := (List.finRange q).map Sum.inl ++ chosen.map Sum.inr
  have kd : ks.Nodup := List.nodup_append.mpr ⟨(List.nodup_finRange _).map Sum.inl_injective,
    nd.map Sum.inr_injective,by
      intro k left right
      obtain ⟨a,_,rfl⟩ := List.mem_map.mp left
      obtain ⟨b,_,h⟩ := List.mem_map.mp right
      cases h⟩
  have kl : ks.length=5 := by simp [ks,ln]; omega
  have live (i) (hi : i∈Q) : f i∈ks := by
    cases e : f i with
    | inl a => simp [ks]
    | inr b =>
      have mem : b∈asked := Finset.mem_toRight.mpr (mem_image.mpr ⟨i,hi,e⟩)
      simp [ks,chosen,more mem]
  obtain ⟨g,pg,same⟩ := arrange ks kd kl Q f inj live
  exact ⟨chosen,nd,ln,g,pg,fun i hi => (same i hi).symm ▸ hf i hi⟩

end OrdinaryChordLocalSlots
#print axioms OrdinaryChordLocalSlots.select
