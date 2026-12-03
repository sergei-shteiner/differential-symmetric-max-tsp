import OrdinaryDual

/-! Tutte's port construction for an exact degree-constrained edge selection.
An unused edge pairs its two ports. A used edge assigns them to slots at
their respective endpoints. Only one port carries the original reward. -/
namespace OrdinaryFactor
open OrdinaryDual Finset
open scoped BigOperators
variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

abbrev Port (E : Type*) := E × Bool
abbrev Slot (b : V → Nat) := (v : V) × Fin (b v)
abbrev Node (b : V → Nat) (E : Type*) := Slot b ⊕ Port E

def owner (G : Ends V E) (p : Port E) := if p.2 then G.right p.1 else G.left p.1
def mate (p : Port E) : Port E := (p.1,!p.2)

def allowed (G : Ends V E) (b : V → Nat) : Node b E → Node b E → Prop
  | .inl _, .inl _ => False
  | .inl s, .inr p | .inr p, .inl s => s.1 = owner G p
  | .inr p, .inr q => q = mate p

/-- An undirected perfect matching is represented by its mate function. -/
structure Perfect (G : Ends V E) (b : V → Nat) where
  partner : Node b E → Node b E
  twice : Function.Involutive partner
  legal : ∀ v, allowed G b v (partner v)

def isSlot {b : V → Nat} : Node b E → Bool
  | .inl _ => true
  | .inr _ => false

def chosen {G : Ends V E} {b : V → Nat} (M : Perfect G b) : Finset E :=
  univ.filter (fun e => isSlot (M.partner (.inr (e,false))))

omit [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] in
private theorem paired {G : Ends V E} {b : V → Nat} (M : Perfect G b) (e : E) :
    isSlot (M.partner (.inr (e,true))) = isSlot (M.partner (.inr (e,false))) := by
  have eq (p q : Port E) (h : M.partner (.inr p) = .inr q) : q = mate p := by
    have := M.legal (.inr p); rw [h] at this; exact this
  cases h : M.partner (.inr (e,true)) with
  | inl s =>
    cases k : M.partner (.inr (e,false)) with
    | inl r => rfl
    | inr p =>
      have x := eq _ _ k
      subst p
      have z := M.twice (.inr (e,false))
      rw [k] at z
      change M.partner (.inr (e,true)) = _ at z
      rw [h] at z; contradiction
  | inr p =>
    have x := eq _ _ h
    subst p
    have z := M.twice (.inr (e,true))
    rw [h] at z
    change M.partner (.inr (e,false)) = _ at z
    simp [z,isSlot]

omit [Fintype V] [DecidableEq V] [DecidableEq E] in
private theorem is_chosen {G : Ends V E} {b : V → Nat} (M : Perfect G b) (p : Port E) :
    isSlot (M.partner (.inr p)) = true ↔ p.1 ∈ chosen M := by
  rcases p with ⟨e,t⟩
  cases t <;> simp [chosen,paired]

private abbrev Active (G : Ends V E) (X : Finset E) (v : V) :=
  {p : Port E // p.1 ∈ X ∧ owner G p = v}

omit [Fintype V] in
private theorem active_card (G : Ends V E) (X : Finset E) (v : V) :
    Fintype.card (Active G X v) = ∑ e ∈ X, degreeAt G v e := by
  classical
  rw [Fintype.card_subtype]
  rw [card_filter]
  rw [Fintype.sum_prod_type]
  rw [← Fintype.sum_ite_mem X (degreeAt G v)]
  apply sum_congr rfl
  intro e _
  rw [Fintype.sum_bool]
  by_cases hx : e ∈ X <;> by_cases hl : G.left e = v <;> by_cases hr : G.right e = v <;>
    simp [owner,degreeAt,hx,hl,hr,eq_comm,add_comm] <;> simp_all [eq_comm]

omit [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] in
private theorem slot_port {G : Ends V E} {b : V → Nat} (M : Perfect G b) (s : Slot b) :
    ∃ p : Port E, M.partner (.inl s) = .inr p := by
  cases h : M.partner (.inl s) with
  | inl a => have z := M.legal (.inl s); rw [h] at z; exact False.elim z
  | inr p => exact ⟨p,rfl⟩

private noncomputable def toActive {G : Ends V E} {b : V → Nat} (M : Perfect G b)
    (v : V) (k : Fin (b v)) : Active G (chosen M) v := by
  let s : Slot b := ⟨v,k⟩
  let p := (slot_port M s).choose
  have h : M.partner (.inl s) = .inr p := (slot_port M s).choose_spec
  have z := M.legal (.inl s); rw [h] at z
  have t := M.twice (.inl s); rw [h] at t
  exact ⟨p,(is_chosen M p).mp (by rw [t]; rfl),z.symm⟩

omit [Fintype V] [DecidableEq V] [DecidableEq E] in
private theorem toActive_partner {G : Ends V E} {b : V → Nat} (M : Perfect G b)
    (v : V) (k : Fin (b v)) : M.partner (.inl ⟨v,k⟩) = .inr (toActive M v k).val :=
  (slot_port M ⟨v,k⟩).choose_spec

private noncomputable def atVertex {G : Ends V E} {b : V → Nat} (M : Perfect G b) (v : V) :
    Fin (b v) ≃ Active G (chosen M) v :=
  Equiv.ofBijective (toActive M v) (by
    constructor
    · intro k l e
      have h := (toActive_partner M v k).trans (show _ = _ by rw [e,← toActive_partner])
      have eq := Sum.inl.inj (M.twice.injective h)
      simpa using eq
    · intro a
      have t := (is_chosen M a.val).mpr a.property.1
      cases h : M.partner (.inr a.val) with
      | inr p => rw [h] at t; contradiction
      | inl s =>
        have z := M.legal (.inr a.val); rw [h] at z
        have eq : s.1 = v := z.trans a.property.2
        obtain ⟨v',k⟩ := s
        change v' = v at eq
        subst v'
        refine ⟨k, Subtype.ext ?_⟩
        have inv := M.twice (.inr a.val); rw [h,toActive_partner] at inv
        exact Sum.inr.inj inv)

omit [Fintype V] in
theorem projection {G : Ends V E} {b : V → Nat} (M : Perfect G b) :
    Feasible G b (chosen M) := by
  intro v
  rw [← active_card]
  simpa using (Fintype.card_congr (atVertex M v)).symm

private abbrev Used (X : Finset E) := {p : Port E // p.1 ∈ X}

private def asFiber (G : Ends V E) (X : Finset E) (v : V) :
    Active G X v ≃ {p : Used X // owner G p.val = v} where
  toFun p := ⟨⟨p.val,p.property.1⟩,p.property.2⟩
  invFun p := ⟨p.val.val,p.val.property,p.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

private noncomputable def assign (G : Ends V E) (b : V → Nat) (X : Finset E)
    (hx : Feasible G b X) : Slot b ≃ Used X :=
  let loc (v : V) : Fin (b v) ≃ Active G X v :=
    Fintype.equivOfCardEq (by rw [Fintype.card_fin,active_card,hx v])
  (Equiv.sigmaCongrRight (fun v => (loc v).trans (asFiber G X v))).trans
    (Equiv.sigmaFiberEquiv (fun p : Used X => owner G p.val))

omit [Fintype V] in
private theorem assigned_owner (G : Ends V E) (b : V → Nat) (X : Finset E)
    (hx : Feasible G b X) (s : Slot b) : owner G ((assign G b X hx) s).val = s.1 := by
  let loc : Fin (b s.1) ≃ Active G X s.1 := Fintype.equivOfCardEq (by rw [Fintype.card_fin,active_card,hx s.1])
  exact (loc s.2).property.2

private def partners (X : Finset E) (a : Slot b ≃ Used X) : Node b E → Node b E
  | .inl s => .inr (a s).val
  | .inr p => if h : p.1 ∈ X then .inl (a.symm ⟨p,h⟩) else .inr (mate p)

private noncomputable def lift (G : Ends V E) (b : V → Nat) (X : Finset E)
    (hx : Feasible G b X) : Perfect G b := by
  let a := assign G b X hx
  refine ⟨partners X a, ?_, ?_⟩
  · rintro (s|p)
    · change partners X a (.inr (a s).val) = .inl s
      simp [partners,(a s).property]
    · by_cases used : p.1 ∈ X
      · simp [partners,used]
      · rcases p with ⟨e,side⟩
        cases side <;> simp [partners,mate,used]
  · rintro (s|p)
    · exact (assigned_owner G b X hx s).symm
    · by_cases used : p.1 ∈ X
      · simp only [partners,dif_pos used]
        let z : Used X := ⟨p,used⟩
        have h := assigned_owner G b X hx (a.symm z)
        change owner G (a (a.symm z)).val = _ at h
        rw [Equiv.apply_symm_apply] at h
        exact h.symm
      · simp [partners,used,allowed]

private theorem lift_chosen (G : Ends V E) (b : V → Nat) (X : Finset E) (hx : Feasible G b X) :
    chosen (lift G b X hx) = X := by
  ext e
  by_cases h : e ∈ X <;> simp [chosen,lift,partners,isSlot,h]

/-- Every feasible selection lifts to a matching in the explicitly defined
graph, and every such matching projects to a feasible selection. -/
theorem feasible_iff (G : Ends V E) (b : V → Nat) (X : Finset E) :
    Feasible G b X ↔ ∃ M : Perfect G b, chosen M = X :=
  ⟨fun h => ⟨lift G b X h,lift_chosen G b X h⟩, fun ⟨M,h⟩ => h ▸ projection M⟩

/-- Only the false port carries a reward. Each selected edge pays exactly
once on its incident slot, including pairs of parallel original edges. -/
def reward {G : Ends V E} {b : V → Nat} (w : E → ℚ) (M : Perfect G b) (p : Port E) :=
  if p.2 = false ∧ isSlot (M.partner (.inr p)) then w p.1 else 0

omit [Fintype V] [DecidableEq V] in
theorem reward_eq {G : Ends V E} {b : V → Nat} (w : E → ℚ) (M : Perfect G b) :
    ∑ p, reward w M p = ∑ e ∈ chosen M, w e := by
  rw [Fintype.sum_prod_type, ← Fintype.sum_ite_mem (chosen M) w]
  apply sum_congr rfl
  intro e _
  rw [Fintype.sum_bool]
  simp [reward,chosen]

theorem optimal_projection {G : Ends V E} {b : V → Nat} (w : E → ℚ) (M : Perfect G b)
    (best : ∀ T : Perfect G b, ∑ p, reward w T p ≤ ∑ p, reward w M p) :
    Feasible G b (chosen M) ∧ ∀ X, Feasible G b X → ∑ e ∈ X, w e ≤ ∑ e ∈ chosen M, w e := by
  refine ⟨projection M, ?_⟩
  intro X hx
  obtain ⟨T,eq⟩ := (feasible_iff G b X).1 hx
  simpa only [reward_eq,eq] using best T

private def pay {b : V → Nat} (w : E → ℚ) : Node b E → Node b E → ℚ
  | .inr p, .inl _ => if p.2 then 0 else w p.1
  | _, _ => 0

/-- An edge weight on the auxiliary graph fixed before calling the matching
algorithm. Slot–false-port edges carry the original edge weight. -/
def auxWeight {b : V → Nat} (w : E → ℚ) (x y : Node b E) := pay w x y + pay w y x

omit [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] in
theorem auxWeight_sym {b : V → Nat} (w : E → ℚ) (x y : Node b E) :
    auxWeight w x y = auxWeight w y x := add_comm ..

def matchingWeight {G : Ends V E} {b : V → Nat} (w : E → ℚ) (M : Perfect G b) :=
  (∑ x, auxWeight w x (M.partner x)) / 2

omit [DecidableEq V] in
theorem matchingWeight_eq {G : Ends V E} {b : V → Nat} (w : E → ℚ) (M : Perfect G b) :
    matchingWeight w M = ∑ e ∈ chosen M, w e := by
  let perm : Node b E ≃ Node b E := ⟨M.partner,M.partner,M.twice,M.twice⟩
  let f (x : Node b E) := pay w x (M.partner x)
  have rev : (∑ x, pay w (M.partner x) x) = ∑ x, f x := by
    calc _ = ∑ x, f (perm x) := sum_congr rfl (fun x _ => by simp [f,perm,M.twice x])
         _ = _ := perm.sum_comp f
  have one : (∑ x, f x) = ∑ e ∈ chosen M, w e := by
    rw [← reward_eq w M,Fintype.sum_sum_type]
    have slots (s : Slot b) : f (.inl s) = 0 := by
      cases h : M.partner (.inl s) <;> simp [f,h,pay]
    rw [sum_eq_zero (fun s _ => slots s),zero_add]
    apply sum_congr rfl
    rintro ⟨e,side⟩ _
    cases h : M.partner (.inr (e,side)) <;> cases side <;> simp [f,pay,reward,h,isSlot]
  unfold matchingWeight auxWeight
  rw [sum_add_distrib,rev]
  change ((∑ x, f x) + ∑ x, f x) / 2 = _
  rw [one]
  ring

/-- Calling a maximum-weight perfect matching routine with this fixed
symmetric weight matrix solves the original exact-degree maximization. -/
theorem max_weight_factor {G : Ends V E} {b : V → Nat} (w : E → ℚ) (M : Perfect G b)
    (best : ∀ T : Perfect G b, matchingWeight w T ≤ matchingWeight w M) :
    Feasible G b (chosen M) ∧ ∀ X, Feasible G b X → ∑ e ∈ X, w e ≤ ∑ e ∈ chosen M, w e := by
  apply optimal_projection w M
  intro T
  simpa only [reward_eq, matchingWeight_eq] using best T

omit [DecidableEq V] [DecidableEq E] in
theorem gadget_order (b : V → Nat) :
    Fintype.card (Node b E) = (∑ v, b v) + 2 * Fintype.card E := by
  simp [Node,Slot,Port,Fintype.card_sigma,Nat.mul_comm]

end OrdinaryFactor
#print axioms OrdinaryFactor.projection

#print axioms OrdinaryFactor.feasible_iff
#print axioms OrdinaryFactor.reward_eq
#print axioms OrdinaryFactor.optimal_projection
#print axioms OrdinaryFactor.gadget_order
#print axioms OrdinaryFactor.auxWeight_sym
#print axioms OrdinaryFactor.matchingWeight_eq
#print axioms OrdinaryFactor.max_weight_factor
