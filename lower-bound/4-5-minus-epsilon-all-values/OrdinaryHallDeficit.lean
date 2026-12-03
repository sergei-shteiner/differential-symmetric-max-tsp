import OrdinaryHallMatching

/-! Count distinct squares implicated in one Hall deficiency of the original
rule. A triangle charges both physical slots when they collapse to one key.
A longer cycle charges each surviving key only once. Every key has at most
three incident cycles, and at most four units of charge. Exceeding three
therefore requires a merged square hit twice by a triangle in the witness.
Both physical slots of that square are incident to two witness cycles each. -/
namespace OrdinaryHallDeficit
open OrdinaryHallMatching Finset
open scoped BigOperators
variable {C K : Type} [Fintype C] [DecidableEq C] [DecidableEq K]

abbrev Raw (C K : Type) := C → Finset (K × Bool)

def row (raw : Raw C K) (c : C) := (raw c).image (key (sourceMerge raw))
def used (raw : Raw C K) (s : Finset C) := s.biUnion (row raw)

def slotUse (raw : Raw C K) (s : Finset C) (k : K) (b : Bool) :=
  (s.filter (fun c => (k,b) ∈ raw c)).card

def SaturatedRepeat (raw : Raw C K) (s : Finset C) (k : K) :=
  (∀ b, slotUse raw s k b = 2) ∧ ∃ c ∈ s, RepeatedAt raw c k

noncomputable def critical (raw : Raw C K) (s : Finset C) : Finset K := by
  classical
  exact ((used raw s).image Prod.fst).filter (SaturatedRepeat raw s)

private def tokens (raw : Raw C K) (c : C) (r : K × Bool) :=
  (raw c).filter (fun e => key (sourceMerge raw) e = r)

private def charge (raw : Raw C K) (c : C) (r : K × Bool) :=
  if (raw c).card = 3 then (tokens raw c r).card else if r ∈ row raw c then 1 else 0

private theorem tok_pos (raw : Raw C K) (c : C) (r : K×Bool) :
    0 < (tokens raw c r).card ↔ r ∈ row raw c := by
  simp [Finset.card_pos,tokens,row,Finset.Nonempty,Finset.mem_image]

private theorem base_charge (raw : Raw C K) (s : Finset C) (c : C) (hc : c ∈ s)
    (size : (raw c).card = 3 ∨ 5 ≤ (raw c).card) :
    3 ≤ ∑ r ∈ used raw s, charge raw c r := by
  have sub (e) (h : e∈raw c) : key (sourceMerge raw) e∈used raw s :=
    mem_biUnion.mpr ⟨c,hc,mem_image_of_mem _ h⟩
  by_cases tri : (raw c).card=3
  · simp only [charge,tri,if_true,tokens]
    rw [← card_eq_sum_card_fiberwise sub,tri]
  · simp only [charge,tri,if_false]
    have union : (used raw s).filter (fun r => r∈row raw c) = row raw c := by
      ext r; simp only [mem_filter,and_iff_right_iff_imp]; exact fun h => mem_biUnion.mpr ⟨c,hc,h⟩
    rw [← Finset.sum_filter,union]; simp only [sum_const,Nat.nsmul_eq_mul,Nat.mul_one]
    have left := size.resolve_left tri
    have twice := two_slots (sourceMerge raw) (raw c)
    change (raw c).card ≤ 2*(row raw c).card at twice
    omega

private theorem charge_le_tokens (raw : Raw C K) (c : C) (r : K×Bool) :
    charge raw c r ≤ (tokens raw c r).card := by
  by_cases tr : (raw c).card=3 <;> by_cases hit : r∈row raw c <;> simp [charge,tr,hit]
  exact Finset.card_pos.mp ((tok_pos raw c r).mpr hit)

private theorem tok_slot (raw : Raw C K) (c : C) (r : K×Bool) :
    (tokens raw c r).card ≤ (if (r.1,false)∈raw c then 1 else 0) + (if (r.1,true)∈raw c then 1 else 0) := by
  have sub : tokens raw c r ⊆ ({(r.1,false),(r.1,true)} : Finset (K×Bool)).filter (fun x => x∈raw c) := by
    intro x hx
    obtain ⟨mem,eq⟩ := mem_filter.mp hx
    have fst := congrArg Prod.fst eq
    change x.1=r.1 at fst
    exact mem_filter.mpr ⟨by rcases x with ⟨k,b⟩; cases b <;> simp_all,mem⟩
  have cap := card_le_card sub
  by_cases a : (r.1,false)∈raw c <;> by_cases b : (r.1,true)∈raw c <;>
    simpa [filter_insert,filter_singleton,a,b] using cap

omit [DecidableEq C] in
private theorem slot_cap (raw : Raw C K) (cap : ∀ e, (neighbors raw e).card ≤ 2)
    (s : Finset C) (k : K) (b : Bool) : slotUse raw s k b ≤ 2 :=
  (card_le_card (filter_subset_filter _ (subset_univ s))).trans (cap (k,b))

private theorem by_slots (raw : Raw C K) (s : Finset C) (r : K×Bool) :
    ∑ c ∈ s, charge raw c r ≤ slotUse raw s r.1 false + slotUse raw s r.1 true := by
  have mass := sum_le_sum (s:=s) (fun c _ => (charge_le_tokens raw c r).trans (tok_slot raw c r))
  simpa only [sum_add_distrib,← Finset.sum_filter,sum_const,Nat.nsmul_eq_mul,Nat.mul_one,slotUse] using mass

private theorem collision (raw : Raw C K) (c : C) (r : K×Bool) (tri : (raw c).card=3)
    (many : 1<(tokens raw c r).card) : RepeatedAt raw c r.1 ∧ r.2=false := by
  obtain ⟨a,ma,b,mb,diff⟩ := Finset.one_lt_card.mp many
  obtain ⟨aIn,ka⟩ := mem_filter.mp ma
  obtain ⟨bIn,kb⟩ := mem_filter.mp mb
  obtain ⟨i,side⟩ := r
  obtain ⟨j,sa⟩ := a
  obtain ⟨l,sb⟩ := b
  have ja : j=i := congrArg Prod.fst ka
  have lb : l=i := congrArg Prod.fst kb
  subst j; subst l
  cases sa <;> cases sb <;> by_cases merges : sourceMerge raw i=true <;>
    simp_all [key,RepeatedAt]

private theorem normal (raw : Raw C K) (cap : ∀ e, (neighbors raw e).card ≤ 2)
    (s : Finset C) (r : K×Bool)
    (no : ¬(r.2=false ∧ ∃ c ∈ s, RepeatedAt raw c r.1)) : ∑ c ∈ s, charge raw c r ≤ 3 := by
  have each (c) (hc : c ∈ s) : charge raw c r ≤ if r∈row raw c then 1 else 0 := by
    by_cases tri : (raw c).card=3
    · have atmost : (tokens raw c r).card ≤ 1 := by
        by_contra! h
        have z := collision raw c r tri h
        exact no ⟨z.2,c,hc,z.1⟩
      by_cases hit : r∈row raw c
      · simpa only [charge,tri,hit,if_true] using atmost
      · have zero := (tok_pos raw c r).not.mpr hit
        simp only [charge,tri,hit,if_true,if_false]; omega
    · simp [charge,tri]
  have mass := sum_le_sum each
  rw [←Finset.sum_filter] at mass
  simp only [sum_const,Nat.nsmul_eq_mul,Nat.mul_one] at mass
  exact mass.trans ((card_le_card (filter_subset_filter _ (subset_univ s))).trans
    (capacity raw (sourceMerge raw) (fun _ x => x) cap r))

/-- The factor three counts distinct square identifiers, even when two
repeated triangles are incident to the same square. -/
theorem deficiency (raw : Raw C K) (size : ∀ c, (raw c).card = 3 ∨ 5 ≤ (raw c).card)
    (cap : ∀ e, (neighbors raw e).card ≤ 2) (s : Finset C) :
    3*(s.card - (used raw s).card) ≤ (critical raw s).card := by
  classical
  let extra := (used raw s).filter (fun r => r.2=false ∧ SaturatedRepeat raw s r.1)
  have inject : extra.card ≤ (critical raw s).card := by
    apply card_le_card_of_injOn Prod.fst
    · intro r hr
      obtain ⟨mem,_,hit⟩ := mem_filter.mp hr
      exact mem_filter.mpr ⟨mem_image_of_mem _ mem,hit⟩
    · intro a ha b hb eq
      exact Prod.ext eq ((mem_filter.mp ha).2.1.trans (mem_filter.mp hb).2.1.symm)
  have left := sum_le_sum (fun c hc => base_charge raw s c hc (size c))
  simp only [sum_const,Nat.nsmul_eq_mul] at left
  rw [sum_comm] at left
  have column (r : K×Bool) (hr : r∈used raw s) :
      ∑ c ∈ s, charge raw c r ≤ 3+(if r∈extra then 1 else 0) := by
    by_cases h : r∈extra
    · simpa [h] using (by_slots raw s r).trans
        (Nat.add_le_add (slot_cap raw cap s r.1 false) (slot_cap raw cap s r.1 true))
    · simp only [h,if_false,Nat.add_zero]
      by_cases full : ∀ b, slotUse raw s r.1 b=2
      · have no : ¬(r.2=false ∧ ∃ c ∈ s, RepeatedAt raw c r.1) := fun z =>
          h (mem_filter.mpr ⟨hr,z.1,full,z.2⟩)
        exact normal raw cap s r no
      · have pair := by_slots raw s r
        have a := slot_cap raw cap s r.1 false
        have b := slot_cap raw cap s r.1 true
        have gap : slotUse raw s r.1 false≠2 ∨ slotUse raw s r.1 true≠2 := by
          by_contra! same; exact full (fun v => by cases v; exact same.1; exact same.2)
        omega
  have right := sum_le_sum column
  rw [sum_add_distrib,← Finset.sum_filter] at right
  have fixed : (used raw s).filter (fun r => r∈extra)=extra := by
    ext r; simp only [mem_filter,and_iff_right_iff_imp]; exact fun h => (mem_filter.mp h).1
  rw [fixed] at right
  simp only [sum_const,Nat.nsmul_eq_mul,Nat.mul_one] at right
  omega

/-- A deficiency produces at least three different saturated repeated squares
inside one witness. This also applies when that witness contains long cycles. -/
theorem failure (raw : Raw C K) (size : ∀ c, (raw c).card = 3 ∨ 5 ≤ (raw c).card)
    (cap : ∀ e, (neighbors raw e).card ≤ 2) (miss : ¬ Assigned raw (sourceMerge raw)) :
    ∃ s : Finset C, (used raw s).card < s.card ∧ 3 ≤ (critical raw s).card := by
  obtain ⟨s,h⟩ := failed_family raw (sourceMerge raw) miss
  change (used raw s).card < s.card at h
  have mass := deficiency raw size cap s
  exact ⟨s,h,by omega⟩

end OrdinaryHallDeficit
#print axioms OrdinaryHallDeficit.deficiency
#print axioms OrdinaryHallDeficit.failure
