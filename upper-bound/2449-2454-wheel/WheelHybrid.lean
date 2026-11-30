import HybridRounding
import WheelProofCuts

/-! For any actual wheel matching whose cuts meet the expansion inequality,
its incidence lists satisfy the precise expansion hypothesis for XOR rounding.
Unmarked gap labels can be retained in the ambient type: they are isolated
and never occur in the contact or edge lists. -/
namespace WheelHybrid
open Finset WheelProofCuts WheelProofMatching HybridRounding
open scoped BigOperators
variable {I : Type} [Fintype I] [DecidableEq I] {n : ℕ}
abbrev Node (I : Type) (n : ℕ) := Slots n ⊕ I

noncomputable def edgesAt (a : Arcs I n) (i : I) :
    List (Node I n × Node I n) :=
  if i ∈ a.marks then [(.inl (a.src i),.inr i),(.inr i,.inl (a.dst i))]
  else [(.inl (a.src i),.inl (a.dst i))]

noncomputable def wheel (a : Arcs I n) (π : Equiv.Perm (Slots n)) : Wheel (Node I n) where
  contacts := a.marks.toList.map Sum.inr
  edges := univ.toList.flatMap (edgesAt a) ++ (univ : Finset (Fin n)).toList.map
    (fun i => (Sum.inl (π.symm (i,false)),Sum.inl (π.symm (i,true))))

private theorem list_sum (s : Finset A) (f : A → ℕ) : count f s.toList = ∑ i ∈ s, f i := by
  exact s.sum_to_list f

private theorem map_count (s : List A) (f : A → B) (g : B → ℕ) :
    count g (s.map f) = count (fun a => g (f a)) s := by simp [count,Function.comp_def]

private theorem flat_count (s : List A) (f : A → List B) (g : B → ℕ) :
    count g (s.flatMap f) = count (fun x => count g (f x)) s := by
  induction s with
  | nil => rfl
  | cons a s ih => rw [List.flatMap_cons, count_append, ih]; rfl

noncomputable def selected (v : Node I n → Bool) : Finset (Slots n) :=
  univ.filter (fun p => v (.inl p))
noncomputable def contactsOn (a : Arcs I n) (v : Node I n → Bool) : Finset I :=
  a.marks.filter (fun i => v (.inr i))

omit [Fintype I] in
private theorem at_one (a : Arcs I n) (v : Node I n → Bool) (i : I) :
    count (fun e => bitCost (v e.1) (v e.2)) (edgesAt a i) =
      arcCut (decide (i ∈ a.marks)) (decide (a.src i ∈ selected v))
        (decide (a.dst i ∈ selected v)) (decide (i ∈ contactsOn a v)) := by
  by_cases h : i ∈ a.marks <;> simp [edgesAt,h,arcCut,edgeCut,bitCost,selected,contactsOn,count]

theorem boundary_eq (a : Arcs I n) (π : Equiv.Perm (Slots n)) (v : Node I n → Bool) :
    let s := selected v
    let layer : Layer (Slots n) s.card := ⟨s, mem_powersetCard.mpr ⟨subset_univ _,rfl⟩⟩
    disagreements (wheel a π) v = boundary a π layer (contactsOn a v) := by
  dsimp only
  unfold disagreements wheel boundary
  rw [count_append, flat_count, list_sum]
  congr 1
  · exact sum_congr rfl (fun i _ => at_one a v i)
  · rw [map_count]
    change count (fun i : Fin n => bitCost (v (.inl (π.symm (i,false)))) (v (.inl (π.symm (i,true)))))
        univ.toList = _
    rw [list_sum]
    apply sum_congr rfl
    intro i _
    simp [cross, pairLabels, permute, selected, bitCost]

theorem satisfies (a : Arcs I n) (π : Equiv.Perm (Slots n))
    (good : ∀ j (s : Layer (Slots n) j), ¬badAt a π s) : Expands (wheel a π) := by
  intro v
  let s := selected v
  let c := contactsOn a v
  let layer : Layer (Slots n) s.card := ⟨s, mem_powersetCard.mpr ⟨subset_univ _,rfl⟩⟩
  have hc : c ⊆ a.marks := filter_subset .. 
  have hbound : min c.card (a.marks.card-c.card) ≤ boundary a π layer c := by
    by_contra! h
    exact good _ layer ⟨c,mem_powerset.mpr hc,h⟩
  have hf : changedTo (wheel a π) v false = c.card := by
    unfold changedTo wheel
    rw [map_count]
    change count (fun i => bitCost (v (.inr i)) false) a.marks.toList = _
    rw [list_sum]
    calc
      _ = ∑ i ∈ a.marks, (if i ∈ c then 1 else 0 : ℕ) := by
        apply sum_congr rfl
        intro i hi
        cases he : v (.inr i) <;> simp [c, contactsOn,hi,he,bitCost]
      _ = c.card := by simp [Finset.inter_eq_right.mpr hc]
  have ht : changedTo (wheel a π) v true = a.marks.card-c.card := by
    unfold changedTo wheel
    rw [map_count]
    change count (fun i => bitCost (v (.inr i)) true) a.marks.toList = _
    rw [list_sum,← Finset.card_sdiff hc]
    calc
      _ = ∑ i ∈ a.marks, (if i ∈ a.marks \ c then 1 else 0 : ℕ) := by
        apply sum_congr rfl
        intro i hi
        cases he : v (.inr i) <;> simp [c,contactsOn,hi,he,bitCost]
      _ = _ := by
        simp only [Finset.sum_boole]
        apply congrArg Finset.card
        ext i
        simp
  rw [hf,ht,min_comm,boundary_eq]
  exact hbound

end WheelHybrid
