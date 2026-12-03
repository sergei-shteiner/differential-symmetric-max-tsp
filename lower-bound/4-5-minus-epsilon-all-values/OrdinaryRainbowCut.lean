import Mathlib.Data.Finset.Card

/-! Private matching-edge witnesses for a rainbow coloring of cover cycles.
Loops are internal matching edges and count twice towards the number of city
ports of a row. A frozen row keeps its prescribed side. Every free row is
flipped while more of its external links stay on its side than leave it. -/
namespace OrdinaryRainbowCut

structure Network (C E : Type*) where
  left : E → C
  right : E → C

variable {C E : Type*} [DecidableEq C] (G : Network C E)

def incident (i : C) (e : E) := decide (G.left e = i ∨ G.right e = i)
def internal (i : C) (e : E) := decide (G.left e = i ∧ G.right e = i)
def ports (i : C) (es : List E) :=
  (es.filter (incident G i)).length + (es.filter (internal G i)).length
def across (s : C → Bool) (e : E) := decide (s (G.left e) ≠ s (G.right e))
def toward (s : C → Bool) (i : C) (e : E) := incident G i e && across G s e
def stays (s : C → Bool) (i : C) (e : E) :=
  incident G i e && !internal G i e && !across G s e
def tally (f : E → Bool) (es : List E) := (es.filter f).length
def flip (s : C → Bool) (i : C) (j : C) := if i=j then !(s j) else s j

private theorem next (a : E) (es : List E) (f : E → Bool) :
    tally f (a::es) = (if f a then 1 else 0) + tally f es := by
  cases h : f a <;> simp [tally,h,Nat.add_comm]

/-- The rise in the global cut under a switch equals the number of external
links gained at that row minus the number lost. No subtraction is needed. -/
theorem gain (s : C → Bool) (i : C) (es : List E) :
    tally (across G (flip s i)) es + tally (toward G s i) es =
    tally (across G s) es + tally (stays G s i) es := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    simp only [next]
    by_cases l : G.left e=i <;> by_cases r : G.right e=i <;>
      cases x : s (G.left e) <;> cases y : s (G.right e) <;> cases z : s i <;>
      simp_all [flip,across,toward,stays,incident,internal,eq_comm (a:=i)] <;> omega

private def wants (frozen : C → Bool) (s : C → Bool) (es : List E) (i : C) :=
  !(frozen i) && decide (tally (toward G s i) es < tally (stays G s i) es)

def settle (rows : List C) (es : List E) (frozen : C → Bool) : Nat → (C → Bool) → (C → Bool)
  | 0,s => s
  | k+1,s =>
    match rows.find? (wants G frozen s es) with
    | none => s
    | some i => settle rows es frozen k (flip s i)

def balance (rows : List C) (es : List E) (frozen start : C → Bool) :=
  settle G rows es frozen es.length start

private theorem tally_cap (f : E → Bool) (es : List E) : tally f es ≤ es.length :=
  (List.filter_sublist ..).length_le

private theorem settle_spec (rows : List C) (es : List E) (frozen : C → Bool) (k : Nat) (s : C → Bool)
    (fuel : es.length ≤ k + tally (across G s) es) :
    let out := settle G rows es frozen k s
    (∀ i, frozen i = true → out i = s i) ∧
    ∀ i∈rows, frozen i = false → tally (stays G out i) es ≤ tally (toward G out i) es := by
  induction k generalizing s with
  | zero =>
    refine ⟨fun _ _ => rfl,?_⟩
    intro i _ _
    have h := gain G s i es
    have d := tally_cap (across G (flip s i)) es
    change tally (stays G s i) es ≤ tally (toward G s i) es
    omega
  | succ k ih =>
    simp only [settle]
    cases eq : rows.find? (wants G frozen s es) with
    | none =>
      refine ⟨fun _ _ => rfl,?_⟩
      intro i hi off
      have h := List.find?_eq_none.mp eq i hi
      simpa [wants,off] using h
    | some i =>
      have tag := List.find?_some eq
      simp only [wants,Bool.and_eq_true,Bool.not_eq_true',decide_eq_true_eq] at tag
      have h := gain G s i es
      have expanded := ih (flip s i) (by omega)
      refine ⟨?_,expanded.2⟩
      intro j fixed
      change settle G rows es frozen k (flip s i) j = s j
      rw [expanded.1 j fixed]
      have ne : i≠j := fun eq => by subst j; simp_all
      simp [flip,ne]

theorem balance_spec (rows : List C) (es : List E) (frozen start : C → Bool) :
    let out := balance G rows es frozen start
    (∀ i, frozen i=true → out i=start i) ∧
    ∀ i∈rows, frozen i=false → tally (stays G out i) es ≤ tally (toward G out i) es :=
  settle_spec G rows es frozen es.length start (by omega)

def eligible (frozen s : C → Bool) (i : C) (e : E) :=
  incident G i e && (frozen i || internal G i e || across G s e)

theorem free_count (frozen s : C → Bool) (i : C) (es : List E) (off : frozen i=false) :
    tally (eligible G frozen s i) es = tally (internal G i) es + tally (toward G s i) es ∧
    ports G i es = 2*tally (internal G i) es + tally (toward G s i) es + tally (stays G s i) es := by
  change _ ∧ tally (incident G i) es + tally (internal G i) es = _
  induction es with
  | nil => exact ⟨rfl,rfl⟩
  | cons e es ih =>
    simp only [next]
    by_cases l : G.left e=i <;> by_cases r : G.right e=i <;>
      cases x : s (G.left e) <;> cases y : s (G.right e) <;> cases z : s i <;>
      simp_all [eligible,across,toward,stays,incident,internal] <;> omega

def reserve (frozen s : C → Bool) (es : List E) (i : C) :=
  ((es.filter (eligible G frozen s i)).take 3)

def witnesses [DecidableEq E] (frozen s : C → Bool) (es : List E) (i : C) :=
  (reserve G frozen s es i).toFinset

/-- A frozen row has three incident edge IDs. Other rows have five city ports
and hence at least three eligible IDs at a balanced cut. Shared reservations
between distinct rows have opposite sides. The selector only scans the lists
and performs at most as many improving flips as there are edge IDs. -/
theorem witnesses_spec [DecidableEq E] (rows : List C) (es : List E) (unique : es.Nodup)
    (frozen start : C → Bool)
    (small : ∀ i∈rows, frozen i=true → 3≤(es.filter (incident G i)).length)
    (large : ∀ i∈rows, frozen i=false → 5≤ports G i es)
    (proper : ∀ e∈es, G.left e ≠ G.right e → frozen (G.left e)=true → frozen (G.right e)=true →
      start (G.left e) ≠ start (G.right e)) :
    let out := balance G rows es frozen start
    let W := witnesses G frozen out es
    (∀ i∈rows, (W i).card = 3) ∧
    (∀ i e, e∈W i → e∈es ∧ incident G i e=true) ∧
    (∀ i j e, i≠j → e∈W i → e∈W j → out i ≠ out j) := by
  let out := balance G rows es frozen start
  let W := witnesses G frozen out es
  obtain ⟨fixed,best⟩ := balance_spec G rows es frozen start
  change ∀ i, frozen i=true → out i = start i at fixed
  change ∀ i∈rows, frozen i=false → tally (stays G out i) es ≤ tally (toward G out i) es at best
  have enough (i : C) (present : i∈rows) : 3≤tally (eligible G frozen out i) es := by
    cases off : frozen i with
    | false =>
      obtain ⟨a,b⟩ := free_count G frozen out i es off
      have c := large i present off
      have d := best i present off
      omega
    | true =>
      have eq : eligible G frozen out i = incident G i := by
        funext e; simp [eligible,off]
      rw [eq]; exact small i present off
  have mem {i : C} {e : E} (h : e∈W i) : e∈es ∧ eligible G frozen out i e=true := by
    have take : e∈reserve G frozen out es i := List.mem_toFinset.mp h
    exact List.mem_filter.mp ((List.take_sublist ..).subset take)
  refine ⟨?_,?_,?_⟩
  · intro i hi
    have nd : (reserve G frozen out es i).Nodup := (List.take_sublist ..).nodup (unique.filter _)
    change (reserve G frozen out es i).toFinset.card=3
    rw [List.toFinset_card_of_nodup nd,reserve,List.length_take]
    exact Nat.min_eq_left (enough i hi)
  · intro i e he
    have h := mem he
    exact ⟨h.1,(Bool.and_eq_true_iff.mp h.2).1⟩
  · intro i j e ne hi hj
    obtain ⟨present,hitI⟩ := mem hi
    obtain ⟨_,hitJ⟩ := mem hj
    have sides {i j : C} (dif : i≠j) (l : G.left e=i) (r : G.right e=j)
        (ai : eligible G frozen out i e=true) (aj : eligible G frozen out j e=true) :
        out i≠out j := by
      intro same
      have fi : frozen i=true := by simpa [eligible,incident,internal,across,l,r,Ne.symm dif,same,dif] using ai
      have fj : frozen j=true := by simpa [eligible,incident,internal,across,l,r,Ne.symm dif,same,dif] using aj
      have forbidden := proper e present (by simpa [l,r] using dif) (l ▸ fi) (r ▸ fj)
      rw [l,r,←fixed _ fi,←fixed _ fj] at forbidden
      exact forbidden same
    have I : G.left e=i ∨ G.right e=i := of_decide_eq_true (Bool.and_eq_true_iff.mp hitI).1
    have J : G.left e=j ∨ G.right e=j := of_decide_eq_true (Bool.and_eq_true_iff.mp hitJ).1
    rcases I with l|r <;> rcases J with a|b
    · exact False.elim (ne (l.symm.trans a))
    · exact sides ne l b hitI hitJ
    · exact Ne.symm (sides (Ne.symm ne) a r hitJ hitI)
    · exact False.elim (ne (r.symm.trans b))

end OrdinaryRainbowCut
#print axioms OrdinaryRainbowCut.gain
#print axioms OrdinaryRainbowCut.balance_spec
#print axioms OrdinaryRainbowCut.witnesses_spec
