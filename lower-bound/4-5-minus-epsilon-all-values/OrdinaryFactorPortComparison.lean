import OrdinaryFactor
import OrdinaryFactorWindows

/-! Port indexing for comparing a partial factor to a full one. Common edges
cancel. Each remaining incidence of the partial factor keeps its city and
its opposite endpoint. Unused capacity at a city supplies dummy incidences
of zero price. Only the comparison proof uses the arbitrary pairings. -/
namespace OrdinaryFactorPortComparison
open Finset OrdinaryDual
variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

abbrev Token (X : Finset E) := X × Bool
abbrev Holes (h : V → Nat) := (v : V) × Fin (h v)
abbrev Index (R : Finset E) (h : V → Nat) := Token R ⊕ Holes h

def degree (G : Ends V E) (X : Finset E) (v : V) := ∑ e ∈ X, degreeAt G v e
def city (G : Ends V E) {X : Finset E} (i : Token X) : V :=
  if i.2 then G.right i.1.val else G.left i.1.val
def redCity (G : Ends V E) {R : Finset E} {h : V → Nat} : Index R h → V :=
  Sum.elim (city G) Sigma.fst

def count {T : Type*} [Fintype T] (f : T → V) (v : V) : Nat := ∑ i, if f i = v then 1 else 0

omit [Fintype V] [Fintype E] [DecidableEq E] in
private theorem token_count (G : Ends V E) (X : Finset E) (v : V) :
    count (city G (X:=X)) v = degree G X v := by
  simp only [count,degree,Fintype.sum_prod_type,Fintype.sum_bool,city]
  calc _ = ∑ e : X, degreeAt G v e.val := by
          apply sum_congr rfl
          intro e _
          simp [degreeAt,eq_comm,add_comm]
       _ = _ := Finset.sum_coe_sort X (degreeAt G v)

private theorem holes_count (h : V → Nat) (v : V) :
    count (Sigma.fst : Holes h → V) v = h v := by
  unfold count
  rw [← Finset.univ_sigma_univ,Finset.sum_sigma]
  calc _ = ∑ x : V, if x = v then h x else 0 := by
          apply sum_congr rfl
          intro x _
          by_cases eq : x=v <;> simp [eq]
       _ = h v := by simp

omit [Fintype E] [DecidableEq E] in
private theorem red_count (G : Ends V E) (R : Finset E) (h : V → Nat) (v : V) :
    count (redCity G (R:=R) (h:=h)) v = degree G R v + h v := by
  unfold count
  rw [Fintype.sum_sum_type]
  exact congrArg₂ Nat.add (token_count G R v) (holes_count h v)

omit [Fintype V] in
private theorem fiber_card {T : Type*} [Fintype T] (f : T → V) (v : V) :
    Fintype.card {i // f i = v} = count f v := by
  classical
  rw [Fintype.card_subtype,Finset.card_filter]
  rfl

/-- Transport two finite sets of ports to one another without changing the
city at any position. This is a witness in the proof of the exchange bound. -/
private noncomputable def overCity {T U : Type*} [Fintype T] [Fintype U]
    (f : T → V) (g : U → V) (same : ∀ v, count f v = count g v) : T ≃ U :=
  let loc (v : V) : {i // f i = v} ≃ {i // g i = v} :=
    Fintype.equivOfCardEq (by rw [fiber_card,fiber_card,same])
  ((Equiv.sigmaFiberEquiv f).symm.trans (Equiv.sigmaCongrRight loc)).trans (Equiv.sigmaFiberEquiv g)

omit [Fintype V] in
private theorem overCity_owner {T U : Type*} [Fintype T] [Fintype U] (f : T → V)
    (g : U → V) (same : ∀ v, count f v = count g v) (t : T) :
    g (overCity f g same t) = f t := by
  let loc : {i // f i = f t} ≃ {i // g i = f t} :=
    Fintype.equivOfCardEq (by rw [fiber_card,fiber_card,same])
  exact (loc ⟨t,rfl⟩).property

def missing (G : Ends V E) (A : Finset E) (cap : V → Nat) (v : V) := cap v - degree G A v

omit [Fintype V] [Fintype E] in
private theorem cancel_common (G : Ends V E) (A F : Finset E) (v : V) :
    degree G (A \ F) v + degree G (A ∩ F) v = degree G A v := by
  have eq : A \ (A ∩ F) = A \ F := by ext; simp
  simpa only [degree,← eq] using
    (Finset.sum_sdiff (s₁:=A∩F) (s₂:=A) Finset.inter_subset_left (f:=degreeAt G v))

omit [Fintype E] in
private theorem difference_counts (G : Ends V E) (A F : Finset E) (cap : V → Nat)
    (partialOK : ∀ v, degree G A v ≤ cap v) (full : Feasible G cap F) (v : V) :
    count (redCity G (R:= A \ F) (h:=missing G A cap)) v = count (city G (X:=F \ A)) v := by
  rw [red_count,token_count,missing]
  have ra := cancel_common G A F v
  have bl := cancel_common G F A v
  rw [inter_comm F A] at bl
  have x := partialOK v
  have y : degree G F v = cap v := full v
  omega

noncomputable def blueIso (G : Ends V E) (A F : Finset E) (cap : V → Nat)
    (partialOK : ∀ v, degree G A v ≤ cap v) (full : Feasible G cap F) :
    Index (A \ F) (missing G A cap) ≃ Token (F \ A) :=
  overCity _ _ (difference_counts G A F cap partialOK full)

theorem blueIso_city (G : Ends V E) (A F : Finset E) (cap : V → Nat)
    (partialOK : ∀ v, degree G A v ≤ cap v) (full : Feasible G cap F) (i) :
    city G (blueIso G A F cap partialOK full i) = redCity G i :=
  overCity_owner _ _ _ i

def flip {T : Type*} : Equiv.Perm (T × Bool) where
  toFun x := (x.1,!x.2)
  invFun x := (x.1,!x.2)
  left_inv x := by simp
  right_inv x := by simp

theorem flip_twice {T : Type*} (i : T × Bool) : flip (flip i) = i := by simp [flip]
theorem flip_free {T : Type*} (i : T × Bool) : flip i ≠ i := by
  rintro h
  have eq := congrArg Prod.snd h
  cases i with | mk t b => cases b <;> contradiction

omit [DecidableEq V] [Fintype E] [DecidableEq E] in
private theorem card_holes (R B : Finset E) (h : V → Nat) (q : Index R h ≃ Token B) :
    Fintype.card (Holes h) = Fintype.card (Fin (Fintype.card (Holes h) / 2) × Bool) := by
  have eq := Fintype.card_congr q
  simp only [Index,Token,Fintype.card_sum,Fintype.card_prod,Fintype.card_bool] at eq
  rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_bool]
  omega

noncomputable def dummyIso (R B : Finset E) (h : V → Nat) (q : Index R h ≃ Token B) :
    Holes h ≃ Fin (Fintype.card (Holes h) / 2) × Bool :=
  Fintype.equivOfCardEq (card_holes R B h q)

def conjugate {T U : Type*} (q : T ≃ U) (s : Equiv.Perm U) : Equiv.Perm T :=
  (q.trans s).trans q.symm

theorem conjugate_twice {T U : Type*} (q : T ≃ U) (s : Equiv.Perm U)
    (inv : Function.Involutive s) : Function.Involutive (conjugate q s) := by
  intro t; simp [conjugate,inv (q t)]

theorem conjugate_free {T U : Type*} (q : T ≃ U) (s : Equiv.Perm U)
    (free : ∀ u, s u ≠ u) (t : T) : conjugate q s t ≠ t := by
  intro eq
  exact free (q t) (by simpa [conjugate] using congrArg q eq)

noncomputable def redMate (R B : Finset E) (h : V → Nat) (q : Index R h ≃ Token B) :
    Equiv.Perm (Index R h) := Equiv.sumCongr flip (conjugate (dummyIso R B h q) flip)

omit [DecidableEq V] [Fintype E] [DecidableEq E] in
theorem red_twice (R B : Finset E) (h : V → Nat) (q : Index R h ≃ Token B) :
    Function.Involutive (redMate R B h q) := by
  intro i
  cases i with
  | inl t => exact congrArg Sum.inl (flip_twice t)
  | inr t => exact congrArg Sum.inr (conjugate_twice _ _ flip_twice t)

omit [DecidableEq V] [Fintype E] [DecidableEq E] in
theorem red_free (R B : Finset E) (h : V → Nat) (q : Index R h ≃ Token B) (i) :
    redMate R B h q i ≠ i := by
  cases i with
  | inl t => exact fun eq => flip_free t (Sum.inl.inj eq)
  | inr t => exact fun eq => conjugate_free _ _ flip_free t (Sum.inr.inj eq)

open OrdinaryFactorWindows (Ports hit ghost exchange port_comparison)

def redLabel {R : Finset E} {h : V → Nat} : Index R h → Option E
  | .inl i => some i.1.val
  | .inr _ => none

omit [Fintype V] [Fintype E] [DecidableEq E] in
private theorem token_ends (G : Ends V E) {X : Finset E} (v : V) (t : Token X) :
    degreeAt G v t.1.val = hit v (city G t) + hit v (city G (flip t)) := by
  obtain ⟨e,b⟩ := t
  cases b <;> simp [degreeAt,hit,city,flip,add_comm]

omit [Fintype E] [DecidableEq E] in
private theorem token_id {X : Finset E} (i j : Token X) (eq : i.1.val = j.1.val) :
    i = j ∨ i = flip j := by
  obtain ⟨a,s⟩ := i
  obtain ⟨b,t⟩ := j
  have ab : a=b := Subtype.ext eq
  subst b
  cases s <;> cases t <;> simp [flip]

noncomputable def ports (G : Ends V E) (A F : Finset E) (cap : V → Nat)
    (pa : ∀ v, degree G A v ≤ cap v) (full : Feasible G cap F) :
    Ports G A (Index (A \ F) (missing G A cap)) := by
  let R := A \ F
  let B := F \ A
  let h := missing G A cap
  let q := blueIso G A F cap pa full
  have loc (i) : city G (q i) = redCity G i := blueIso_city G A F cap pa full i
  have partner (i) : city G (flip (q i)) = redCity G (conjugate q flip i) := by
    rw [← loc]; simp [conjugate]
  refine {
    redMate := redMate R B h q
    blueMate := conjugate q flip
    rr := red_twice R B h q
    bb := conjugate_twice _ _ flip_twice
    rf := red_free R B h q
    bf := conjugate_free _ _ flip_free
    city := redCity G
    blue := fun i => (q i).1.val
    red := redLabel
    blueEnds := fun v i => ?_
    redEnds := fun v i e he => ?_
    blueFresh := fun i => (mem_sdiff.mp (q i).1.property).2
    redContained := fun i e he => ?_
    blue_id := fun i j he => ?_
    red_id := fun i j e ri rj => ?_
    red_mate := fun i => ?_
  }
  · rw [←loc i,←partner i]; exact token_ends G v (q i)
  · cases i with
    | inr d => contradiction
    | inl t =>
      have eq : t.1.val = e := Option.some.inj he
      subst e; exact token_ends G v t
  · cases i with
    | inr d => contradiction
    | inl t =>
      have eq : t.1.val = e := Option.some.inj he
      exact eq ▸ (mem_sdiff.mp t.1.property).1
  · rcases token_id (q i) (q j) he with eq | eq
    · exact .inl (q.injective eq)
    · exact .inr (q.injective (by simpa [conjugate] using eq))
  · cases i with
    | inr d => contradiction
    | inl i =>
      cases j with
      | inr d => contradiction
      | inl j =>
        have a : i.1.val = e := Option.some.inj ri
        have b : j.1.val = e := Option.some.inj rj
        rcases token_id i j (a.trans b.symm) with eq|eq
        · exact .inl (congrArg Sum.inl eq)
        · exact .inr (congrArg Sum.inl eq)
  · cases i <;> rfl

theorem room (G : Ends V E) (A F : Finset E) (cap : V → Nat)
    (pa : ∀ v, degree G A v ≤ cap v) (full : Feasible G cap F) (v : V) :
    degree G A v + (∑ i, ghost (ports G A F cap pa full) v i) = cap v := by
  let h := missing G A cap
  rw [Fintype.sum_sum_type]
  have zeros (i : Token (A \ F)) : ghost (ports G A F cap pa full) v (.inl i) = 0 := rfl
  simp only [zeros,sum_const_zero,zero_add]
  have val (i : Holes h) : ghost (ports G A F cap pa full) v (.inr i) =
      if i.1 = v then 1 else 0 := by
    change (if v=i.1 then 1 else 0 : Nat) = _
    by_cases eq : v=i.1 <;> simp [eq,Ne.symm]
  simp only [val]
  rw [← count,holes_count]
  exact Nat.add_sub_of_le (pa v)

omit [Fintype E] [DecidableEq E] in
private theorem token_sum {M : Type*} [AddCommMonoid M] (w : E → M) (X : Finset E) :
    ∑ i : Token X, w i.1.val = (∑ e ∈ X, w e) + (∑ e ∈ X, w e) := by
  simp only [Fintype.sum_prod_type,Fintype.sum_bool,Finset.sum_add_distrib,Finset.sum_coe_sort]

theorem comparison (G : Ends V E) (A F : Finset E) (cap : V → Nat) (w : E → ℚ)
    (nn : ∀ e, 0 ≤ w e) (pa : ∀ v, degree G A v ≤ cap v) (full : Feasible G cap F) (k : Nat)
    (terminal : ∀ added removed : Finset E, added.card ≤ k → removed.card ≤ k+1 →
      (∀ v, degree G (exchange A removed added) v ≤ cap v) →
      (∑ e ∈ exchange A removed added, w e) ≤ ∑ e ∈ A, w e) :
    (k : ℚ)*(∑ e ∈ F, w e) ≤ (k+1 : ℚ)*(∑ e ∈ A, w e) := by
  let p := ports G A F cap pa full
  let q := blueIso G A F cap pa full
  have gap := port_comparison p cap w k (fun v => (room G A F cap pa full v).le) terminal
  have blue : (∑ i, w (p.blue i)) = (∑ e ∈ F \ A, w e) + (∑ e ∈ F \ A, w e) :=
    (Equiv.sum_comp q (fun i => w i.1.val)).trans (token_sum w _)
  have red : (∑ i, (p.red i).elim 0 w) = (∑ e ∈ A \ F, w e) + (∑ e ∈ A \ F, w e) := by
    rw [Fintype.sum_sum_type]
    change (∑ i : Token (A \ F), w i.1.val) + (∑ _ : Holes (missing G A cap), (0:ℚ)) = _
    rw [sum_const_zero,add_zero,token_sum]
  rw [blue,red] at gap
  have split (U D : Finset E) : (∑ e ∈ U \ D, w e) + (∑ e ∈ U ∩ D, w e) = ∑ e ∈ U, w e := by
    have eq : U \ (U ∩ D) = U \ D := by ext; simp
    simpa only [←eq] using (Finset.sum_sdiff (s₁:=U∩D) (s₂:=U) Finset.inter_subset_left (f:=w))
  have a := split A F
  have b := split F A
  rw [inter_comm F A] at b
  have nonneg : 0 ≤ ∑ e ∈ A ∩ F, w e := sum_nonneg (fun e _ => nn e)
  rw [← a,← b]
  linarith

end OrdinaryFactorPortComparison
#print axioms OrdinaryFactorPortComparison.blueIso_city
#print axioms OrdinaryFactorPortComparison.red_free
#print axioms OrdinaryFactorPortComparison.comparison
