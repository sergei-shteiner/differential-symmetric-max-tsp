import OrdinaryRelaxedCover

/-! Split the singly selected edges of a kite equally, also balancing the
two degrees at each corner. Feasibility in the split graph bounds the
number of new incidences at a city when either rounding is used. -/
namespace OrdinaryBalancedRounding
open OrdinaryCoverGadgets OrdinaryCoverGraph OrdinaryCoverDecode OrdinaryTourLift
open OrdinaryRelaxedCover

def touches (k : Kite) (v : Fin 4) (e : Fin 6) : Bool :=
  decide (e.val < (edges k).length) && ((endsOf k e).1 == v || (endsOf k e).2 == v)

def incidences (k : Kite) (v : Fin 4) (es : List (Fin 6)) :=
  (es.filter (touches k v)).length

def part (es : List (Fin 6)) (mask : Nat) (side : Bool) :=
  es.filter (fun e => mask.testBit e.val == side)

def balanced (k : Kite) (es : List (Fin 6)) (mask : Nat) : Bool :=
  let a := part es mask true
  let b := part es mask false
  a.length == b.length && (List.finRange 4).all fun v =>
    decide (2 * incidences k v a ≤ incidences k v es + 1 ∧
            2 * incidences k v b ≤ incidences k v es + 1)

def chooseMask (k : Kite) (es : List (Fin 6)) :=
  ((List.range 64).find? (balanced k es)).getD 0

def roundedPart (k : Kite) (X : Finset Tag) (side : Bool) :=
  part (single k X) (chooseMask k (single k X)) side

private theorem sixCases (P : (Fin 6 → Bool) → Prop)
    (test : ∀ a b c d e f : Bool, P ![a,b,c,d,e,f]) (z : Fin 6 → Bool) : P z := by
  have eq : z = ![z 0,z 1,z 2,z 3,z 4,z 5] := by funext i; fin_cases i <;> rfl
  rw [eq]; exact test ..

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 20000 in
private theorem choose_ok (k : Kite) (keep : Fin 6 → Bool)
    (live : ∀ e, keep e = true → e.val < (edges k).length)
    (even : (allEdges.filter keep).length % 2 = 0) :
    balanced k (allEdges.filter keep) (chooseMask k (allEdges.filter keep)) = true := by
  revert even live keep
  apply sixCases
  cases k <;> decide

theorem partition (k : Kite) (X : Finset Tag) :
    (roundedPart k X true ++ roundedPart k X false).Perm (single k X) := by
  unfold roundedPart part
  generalize chooseMask k (single k X) = a
  induction single k X with
  | nil => simp
  | cons e es ih =>
    cases h : a.testBit e.val
    · simpa [h] using (List.perm_middle (a:=e) (l₁:=es.filter (fun x => a.testBit x.val == true))
        (l₂:=es.filter (fun x => a.testBit x.val == false))).trans (ih.cons e)
    · simpa [h] using ih.cons e

private theorem actual_balance (k : Kite) (X : Finset Tag)
    (ok : check k (decode k X) = true) :
    balanced k (single k X) (chooseMask k (single k X)) = true := by
  apply choose_ok k (fun e => multiplicity k X e == 1)
  · intro e he
    by_contra outside
    simp [multiplicity,weightedPorts,outside,count] at he
  · have lengths : (z₁ k X ++ z₂ k X = single k X) ∧ (z₁ k X).length = (z₂ k X).length := by
      cases k <;>
        have h := OrdinaryCoverDecode.balanced _ X (half_count _ _ ok) <;>
        exact ⟨h.1,h.2.1⟩
    obtain ⟨eq,len⟩ := lengths
    have := congrArg List.length eq
    simp only [List.length_append] at this
    change (single k X).length % 2 = 0
    omega

theorem equal_sizes (k : Kite) (X : Finset Tag) (ok : check k (decode k X) = true) :
    (roundedPart k X true).length = (roundedPart k X false).length :=
  beq_iff_eq.mp (Bool.and_eq_true_iff.mp (actual_balance k X ok)).1

private theorem half_degree (k : Kite) (X : Finset Tag) (ok : check k (decode k X) = true)
    (side : Bool) (v : Fin 4) :
    2 * incidences k v (roundedPart k X side) ≤ incidences k v (single k X) + 1 := by
  have h := List.all_eq_true.mp (Bool.and_eq_true_iff.mp (actual_balance k X ok)).2 v (List.mem_finRange v)
  have both := of_decide_eq_true h
  cases side
  · exact both.2
  · exact both.1

def opposite (p : Nat) := if p % 2 = 0 then p+1 else p-1

private theorem opposite_ports : ∀ (k : Kite) (p : Fin 12), p.val ∈ slots k →
    opposite p.val ∈ slots k ∧ opposite p.val / 2 = p.val / 2 := by
  intro k; cases k <;> decide

private theorem count_le {a b : Nat → Bool} (xs : List Nat)
    (h : ∀ p ∈ xs, a p = true → b p = true) : count a xs ≤ count b xs := by
  induction xs with
  | nil => simp [count]
  | cons p xs ih =>
    have step := ih (fun q hq => h q (by simp [hq]))
    have head := h p (by simp)
    change bit (a p) + count a xs ≤ bit (b p) + count b xs
    cases ha : a p <;> cases hb : b p <;> simp_all [bit]
    omega

private theorem foreign_bound (k : Kite) (s : State) (ok : check k s = true) (v : Fin 4) :
    count (fun p => !s.out p && s.out (opposite p)) (rowTags k (.inl v)) ≤ 2 := by
  let row := rowTags k (.inl v)
  cases k with
  | triangle =>
    have le := count_le (a:=fun p => !s.out p && s.out (opposite p)) (b:=fun _ => true) row (by simp)
    have small : ∀ j : Fin 4, count (fun _ => true) (rowTags .triangle (.inl j)) ≤ 2 := by decide
    exact le.trans (small v)
  | square =>
    have split (p : Nat) (hp : p ∈ slots .square) :=
      beq_iff_eq.mp (List.all_eq_true.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).1 p hp)
    have le := count_le (a:=fun p => !s.out p && s.out (opposite p)) (b:=s.aux) row (by
      intro p hp selected
      have inside := (List.mem_filter.mp hp).1
      have lt : p < 12 := List.mem_range.mp inside
      obtain ⟨other,same⟩ := opposite_ports .square ⟨p,lt⟩ inside
      obtain ⟨absent,present⟩ := Bool.and_eq_true_iff.mp selected
      have a := split p inside
      have b := split (opposite p) other
      change bit (s.out p) + bit (s.mate (p/2)) + bit (s.aux p) = 1 at a
      change bit (s.out (opposite p)) + bit (s.mate (opposite p/2)) + bit (s.aux (opposite p)) = 1 at b
      rw [same,present] at b
      cases o : s.out p <;> cases m : s.mate (p/2) <;> cases aux : s.aux p <;>
        simp_all [bit]
      omega)
    have groupEq := (by decide : ∀ q : Fin 4, rowTags .square (.inl q) = ((groups .square)[q.val]!)) v
    have bound := beq_iff_eq.mp (List.all_eq_true.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).2).1
      v.val (List.mem_range.mpr v.isLt))
    change count s.aux ((groups .square)[v.val]!) + bit (s.hub v.val) = 2 at bound
    apply le.trans
    change count s.aux (rowTags .square (.inl v)) ≤ 2
    rw [groupEq]; omega


private def slotEdge (p : Nat) : Fin 6 := ⟨(p/2)%6, Nat.mod_lt _ (by decide)⟩

private theorem row_edges : ∀ (k : Kite) (v : Fin 4),
    ((rowTags k (.inl v)).map slotEdge).Perm (allEdges.filter (touches k v)) := by
  intro k; cases k <;> decide

private theorem counted_filter (f : Fin 6 → Bool) (k : Kite) (v : Fin 4) :
    incidences k v (allEdges.filter f) = count (fun p => f (slotEdge p)) (rowTags k (.inl v)) := by
  have eq := ((row_edges k v).filter f).length_eq
  have length_count (ps : List Nat) : ((ps.map slotEdge).filter f).length =
      count (fun p => f (slotEdge p)) ps := by
    induction ps with
    | nil => simp [count]
    | cons p ps ih =>
      cases h : f (slotEdge p) <;> simp [h,count,bit] at ih ⊢ <;> omega
  rw [←length_count,eq]
  unfold incidences
  simp only [List.filter_filter]
  congr 2
  funext e
  exact Bool.and_comm ..

private theorem pair_slots : ∀ (k : Kite) (p : Fin 12), p.val ∈ slots k →
    (weightedPorts k (slotEdge p.val)).Perm [p.val,opposite p.val] := by
  intro k; cases k <;> decide

private theorem count_perm (f : Nat → Bool) {xs ys : List Nat} (perm : xs.Perm ys) :
    count f xs = count f ys := (perm.map _).sum_eq

private theorem local_charge (k : Kite) (X : Finset Tag) (v : Fin 4) :
    2 * incidences k v (whole k X) + incidences k v (single k X) ≤
      2 * count (selected X) (rowTags k (.inl v)) +
        count (fun p => !selected X p && selected X (opposite p)) (rowTags k (.inl v)) := by
  rw [whole,single,counted_filter,counted_filter]
  have sum_bound (ps : List Nat) (live : ∀ p ∈ ps, p ∈ slots k) :
      2 * count (fun p => multiplicity k X (slotEdge p) == 2) ps +
          count (fun p => multiplicity k X (slotEdge p) == 1) ps ≤
      2 * count (selected X) ps + count (fun p => !selected X p && selected X (opposite p)) ps := by
    induction ps with
    | nil => simp [count]
    | cons p ps ih =>
      have rem := ih (fun q hp => live q (by simp [hp]))
      have hp := live p (by simp)
      have bound : p < 12 := by cases k <;> simp [slots,edges] at hp <;> omega
      have price := count_perm (selected X) (pair_slots k ⟨p,bound⟩ hp)
      change multiplicity k X (slotEdge p) = bit (selected X p) + (bit (selected X (opposite p)) + 0) at price
      have add (f : Nat → Bool) : count f (p::ps) = bit (f p) + count f ps := rfl
      simp only [add]
      cases a : selected X p <;> cases b : selected X (opposite p) <;>
        simp [a,b,bit] at price ⊢ <;> simp [price] <;> omega
  exact sum_bound _ (fun p hp => (List.mem_filter.mp hp).1)

/-- Both complementary choices satisfy this bound at every corner.
The heavier choice therefore preserves the factor weight without ever
adding more than one incidence to the original city degree. -/
theorem corner_degree (k : Kite) (X : Finset Tag) (ok : check k (decode k X) = true)
    (side : Bool) (v : Fin 4) :
    incidences k v (whole k X) + incidences k v (roundedPart k X side) ≤
      count (selected X) (rowTags k (.inl v)) + 1 := by
  have h := half_degree k X ok side v
  have g := local_charge k X v
  have f := foreign_bound k (decode k X) ok v
  change count (fun p => !selected X p && selected X (opposite p)) (rowTags k (.inl v)) ≤ 2 at f
  omega

end OrdinaryBalancedRounding
#print axioms OrdinaryBalancedRounding.partition
#print axioms OrdinaryBalancedRounding.equal_sizes
#print axioms OrdinaryBalancedRounding.corner_degree
