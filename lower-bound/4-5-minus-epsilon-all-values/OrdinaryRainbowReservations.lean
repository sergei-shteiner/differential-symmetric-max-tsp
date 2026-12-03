import OrdinaryRainbowBypass
import Mathlib.Data.List.FinRange
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Card

/-! Lift bipartite edge colors of distinct reserved matching edges to cities.
An unreserved end receives its own dummy vertex, so it imposes no color
constraint on any other edge. -/

namespace OrdinaryRainbowReservations
open OrdinaryColors OrdinaryExchangeRuns PathSplice TourAlgorithm Finset

variable {C E : Type} [DecidableEq C] [DecidableEq E]

def socket (rows : List C) (side : C → Bool) (res : C → Finset E) (b : Bool) (e : E) : C ⊕ E :=
  match rows.find? (fun c => decide (side c = b ∧ e ∈ res c)) with
  | some c => .inl c
  | none => .inr e

def SharedAcross (side : C → Bool) (res : C → Finset E) : Prop :=
  ∀ c d e, e ∈ res c → e ∈ res d → side c = side d → c = d

omit [DecidableEq C] in
theorem socket_reserved (rows : List C) (side : C → Bool) (res : C → Finset E) (ok : SharedAcross side res)
    {c : C} {e : E} (hc : c ∈ rows) (he : e ∈ res c) : socket rows side res (side c) e = .inl c := by
  unfold socket
  split
  next a eq =>
    have h := of_decide_eq_true (List.find?_some (p := fun d => decide (side d = side c ∧ e ∈ res d)) eq)
    rw [ok a c e h.2 he h.1]
  next eq =>
    have h := List.find?_eq_none.mp eq c hc
    exact False.elim (h (decide_eq_true ⟨rfl,he⟩))

omit [DecidableEq C] in
private theorem socket_cases (rows : List C) (side : C → Bool) (res : C → Finset E) (b : Bool) (e : E) :
    match socket rows side res b e with
    | .inl c => e ∈ res c
    | .inr f => e = f := by
  cases eq : rows.find? (fun c => decide (side c = b ∧ e ∈ res c)) with
  | none => simp only [socket,eq]
  | some c =>
    simp only [socket,eq]
    exact (of_decide_eq_true (List.find?_some (p := fun d => decide (side d=b ∧ e ∈ res d)) eq)).2

theorem socket_degree (rows : List C) (side : C → Bool) (res : C → Finset E)
    (size : ∀ c, (res c).card = 3) (edges : List E) (nd : edges.Nodup) (b : Bool) (v : C ⊕ E) :
    (edges.filter (fun e => decide (socket rows side res b e = v))).length ≤ 3 := by
  let xs := edges.filter (fun e => decide (socket rows side res b e = v))
  have simple : xs.Nodup := nd.filter _
  change xs.length ≤ 3
  rw [← List.toFinset_card_of_nodup simple]
  have meaning (e : E) (he : e ∈ xs.toFinset) : socket rows side res b e = v := by
    have f : e ∈ edges.filter (fun x => decide (socket rows side res b x = v)) := List.mem_toFinset.mp he
    have h := ((List.mem_filter (p := fun x => decide (socket rows side res b x = v))).mp f).2
    exact of_decide_eq_true h
  cases v with
  | inl c =>
    apply (Finset.card_le_card (t := res c) ?_).trans (size c).le
    intro e he; have h := socket_cases rows side res b e; rwa [meaning e he] at h
  | inr f =>
    have subset : xs.toFinset ⊆ {f} := by
      intro e he; have h := socket_cases rows side res b e
      rw [meaning e he] at h; simpa using h
    have := Finset.card_le_card subset
    simp only [Finset.card_singleton] at this; omega

omit [DecidableEq E] in
private theorem covers_colors {s : Finset E} (size : s.card = 3) (p : E → Color)
    (inj : Set.InjOn p s) (k : Color) : ∃ e ∈ s, p e = k := by
  have full : s.image p = univ := (s.image p).eq_univ_of_card (by rw [card_image_of_injOn inj,size]; rfl)
  exact mem_image.mp (full ▸ mem_univ k)

section Cities

def table (m : List Edge) (p : Fin m.length → Color) :=
  (List.finRange m.length).flatMap (fun i => [((m.get i).1,p i),((m.get i).2,p i)])

def cityPaint (m : List Edge) (p : Fin m.length → Color) : Nat → Color :=
  let t := table m p
  fun v => (t.lookup v).getD 0

private theorem keys (m : List Edge) (p : Fin m.length → Color) :
    (table m p).map Prod.fst = endpoints m := by
  unfold table endpoints
  rw [List.map_flatMap]
  have h := congrArg (fun es : List Edge => es.flatMap (fun e => [e.1,e.2])) (List.finRange_map_get m)
  dsimp only at h
  rw [List.flatMap_map] at h
  exact h

private theorem lookup_exact {A : Type} (t : List (Nat × A)) (nd : (t.map Prod.fst).Nodup)
    {v : Nat} {k : A} (h : (v,k) ∈ t) : t.lookup v = some k := by
  induction t with
  | nil => simp at h
  | cons a t ih =>
    rcases a with ⟨x, color⟩
    obtain ⟨fresh,simple⟩ := List.nodup_cons.mp nd
    rcases List.mem_cons.mp h with eq|tail
    · cases eq; simp [List.lookup_cons]
    · have ne : v ≠ x := fun e => fresh (e ▸ List.mem_map.mpr ⟨(v,k),tail,rfl⟩)
      simpa only [List.lookup_cons,beq_eq_false_iff_ne.mpr ne] using ih simple tail

theorem both_ports (m : List Edge) (p : Fin m.length → Color) (nd : (endpoints m).Nodup) (e : Fin m.length) :
    cityPaint m p (m.get e).1 = p e ∧ cityPaint m p (m.get e).2 = p e := by
  have simple := (keys m p).symm ▸ nd
  constructor
  · have present : ((m.get e).1,p e) ∈ table m p :=
      List.mem_flatMap.mpr ⟨e,List.mem_finRange _,by simp⟩
    exact congrArg (fun o : Option Color => o.getD 0) (lookup_exact _ simple present)
  · have present : ((m.get e).2,p e) ∈ table m p :=
      List.mem_flatMap.mpr ⟨e,List.mem_finRange _,by simp⟩
    exact congrArg (fun o : Option Color => o.getD 0) (lookup_exact _ simple present)

/-- Every cycle reserves three distinct incident edges. Same-side conflicts
are forbidden. Any proper three-coloring of the resulting bipartite graph
makes all three colors occur on every cycle. -/
theorem lift (cs : List (List Nat)) (m : List Edge) (vs : List Nat)
    (side : Fin cs.length → Bool) (res : Fin cs.length → Finset (Fin m.length))
    (ok : SharedAcross side res) (size : ∀ c, (res c).card = 3)
    (incident : ∀ c e, e ∈ res c → (m.get e).1 ∈ cs.get c ∨ (m.get e).2 ∈ cs.get c)
    (p : Fin m.length → Color)
    (proper : ∀ a b, a ≠ b → (∃ h : Bool,
      socket (List.finRange cs.length) side res h a = socket (List.finRange cs.length) side res h b) → p a ≠ p b)
    (distinct : vs.Nodup) (perfect : (endpoints m).Perm vs) :
    (∀ e ∈ m, cityPaint m p e.1 = cityPaint m p e.2) ∧
    (∀ c ∈ cs, ∀ k : Color, ∃ v ∈ c, cityPaint m p v = k) := by
  have ports := both_ports m p (perfect.nodup_iff.mpr distinct)
  constructor
  · intro e he; obtain ⟨i,rfl⟩ := List.mem_iff_get.mp he
    exact (ports i).1.trans (ports i).2.symm
  · intro c hc k; obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hc
    have inj : Set.InjOn p (res i) := by
      intro a ha b hb eq
      by_contra ne
      apply proper a b ne _ eq
      exact ⟨side i,(socket_reserved _ _ _ ok (List.mem_finRange _) ha).trans
        (socket_reserved _ _ _ ok (List.mem_finRange _) hb).symm⟩
    obtain ⟨e,he,eq⟩ := covers_colors (size i) p inj k
    rcases incident i e he with first|last
    · exact ⟨_,first,(ports e).1.trans eq⟩
    · exact ⟨_,last,(ports e).2.trans eq⟩

end Cities
end OrdinaryRainbowReservations

#print axioms OrdinaryRainbowReservations.socket_degree
#print axioms OrdinaryRainbowReservations.lift
