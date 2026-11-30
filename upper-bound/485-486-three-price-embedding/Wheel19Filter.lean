import WheelProofFlip

/-! Four-state transfer for a checker colouring of the actual cyclic wheel.
Arcs are indexed by their destinations. The two bits of a state are the
previous and current checker bit. No restriction is imposed across a contact. -/
namespace Wheel19Filter
open Finset WheelProofMatching WheelProofCuts WheelProofCircle WheelProofExistence
  WheelProofMinimal WheelProofFlip
open scoped BigOperators

variable {m n : ℕ}

def allowed (marks : Finset (Fin (m+1))) (i : Fin (m+1)) (a b c : Bool) : Prop :=
  i ∈ marks ∨ prev i ∈ marks ∨ a=b ∨ b=c

def passes (marks : Finset (Fin (m+1))) (x : Fin (m+1) → Bool) : Prop :=
  ∀ i, allowed marks i (x (prev (prev i))) (x (prev i)) (x i)

instance (marks : Finset (Fin (m+1))) (i : Fin (m+1)) (a b c : Bool) :
    Decidable (allowed marks i a b c) := by unfold allowed; infer_instance

instance (marks : Finset (Fin (m+1))) (x : Fin (m+1) → Bool) :
    Decidable (passes marks x) := by unfold passes; infer_instance

theorem minimal_passes (e : Fin (m+1) ≃ Slots n) (hm : 0<m)
    (marks : Finset (Fin (m+1))) (π : Equiv.Perm (Slots n))
    (s : Finset (Slots n)) (contacts : Finset (Fin (m+1)))
    (minimality : minimal (cycleArcs e marks) π s contacts) :
    passes marks (labelling e s) := by
  let a := cycleArcs e marks
  let x := labelling e s
  intro i
  change i∈marks ∨ prev i∈marks ∨ x (prev (prev i))=x (prev i) ∨ x (prev i)=x i
  by_contra! bad
  obtain ⟨hmark, prevmark, left, right⟩ := bad
  have hi : i ∈ ordinary a s := mem_filter.mpr ⟨mem_univ _,hmark,right⟩
  have hp : prev i ∈ ordinary a s := mem_filter.mpr ⟨mem_univ _,prevmark,left⟩
  let center := e (prev i)
  have ep : endpoint a s (x (prev i)) (prev i) = center := by
    change (if x (prev (prev i)) = x (prev i) then _ else _) = center
    rw [if_neg left]
    rfl
  have ei : endpoint a s (x (prev i)) i = center := by
    change (if x (prev i)=x (prev i) then _ else _) = center
    rw [if_pos rfl]
    rfl
  have p1 := endpoint_inc hp contacts (x (prev i))
  have i1 := endpoint_inc hi contacts (x (prev i))
  rw [ep] at p1
  rw [ei] at i1
  have upper := cubic_bound e hm marks π s contacts minimality center
  have sub := sum_le_sum_of_subset_of_nonneg (f := inc a s contacts center)
    (subset_univ ({prev i,i} : Finset (Fin (m+1)))) (fun _ _ _ => Nat.zero_le _)
  rw [sum_pair (prev_ne hm i)] at sub
  change (∑ j, inc a s contacts center j) + _ ≤ 1 at upper
  omega

/-! A trace identity for an arbitrary finite state space, specialized below
to four states. These definitions agree with ordinary matrix products. -/
section FiniteStates
variable {Q : Type*} [Fintype Q] [DecidableEq Q]
abbrev Square (Q : Type*) := Q → Q → ℚ≥0

def prior : {l : ℕ} → Q → (Fin l → Q) → (Fin l → Q)
  | 0, _, _ => Fin.elim0
  | _+1, start, f => Fin.cons start (fun i => f i.castSucc)

def lastState : {l : ℕ} → Q → (Fin l → Q) → Q
  | 0, start, _ => start
  | l+1, _, f => f (Fin.last l)

omit [Fintype Q] [DecidableEq Q] in
theorem prior_cons {l : ℕ} (a b : Q) (f : Fin l → Q) (i : Fin l) :
    prior a (Fin.cons b f) i.succ = prior b f i := by
  cases l with
  | zero => exact Fin.elim0 i
  | succ l => induction i using Fin.cases <;> rfl

def weight {l : ℕ} (A : Fin l → Square Q) (a b : Q) (f : Fin l → Q) :=
  (∏ i, A i (prior a f i) (f i)) * (if lastState a f=b then 1 else 0)

def mulWord : {l : ℕ} → (Fin l → Square Q) → Square Q
  | 0, _ => fun a b => if a=b then 1 else 0
  | _+1, A => fun a b => ∑ c : Q, A 0 a c * mulWord (fun i => A i.succ) c b

theorem walks {l : ℕ} (A : Fin l → Square Q) (a b : Q) :
    (∑ f : Fin l → Q, weight A a b f) = mulWord A a b := by
  induction l generalizing a b with
  | zero => simp [weight,lastState,mulWord]
  | succ l ih =>
    have cons (c : Q) (f : Fin l → Q) :
        weight A a b (Fin.cons c f) = A 0 a c * weight (fun i => A i.succ) c b f := by
      have last : lastState a (Fin.cons c f) = lastState c f := by cases l <;> rfl
      rw [weight, Fin.prod_univ_succ,weight,last]
      simp only [prior_cons, Fin.cons_succ, Fin.cons_zero, mul_assoc]
      rfl
    calc
      _ = ∑ p : Q × (Fin l → Q), weight A a b (Fin.cons p.1 p.2) :=
        (Fin.consEquiv (fun _ : Fin (l+1) => Q)).sum_comp _ |>.symm
      _ = _ := by
        rw [Fintype.sum_prod_type]
        simp only [cons, ← Finset.mul_sum, ih,mulWord]

theorem closed_walks (A : Fin (m+1) → Square Q) :
    (∑ f : Fin (m+1) → Q, ∏ i, A i (f (prev i)) (f i)) = ∑ q : Q, mulWord A q q := by
  simp_rw [← walks]
  rw [Finset.sum_comm]
  refine sum_congr rfl (fun f _ => ?_)
  have wrap (i : Fin (m+1)) : prior (f (Fin.last m)) f i = f (prev i) := by
    induction i using Fin.cases <;> rfl
  have point (q : Q) : weight A q q f =
      if f (Fin.last m) = q then ∏ i, A i (f (prev i)) (f i) else 0 := by
    by_cases eq : f (Fin.last m)=q
    · subst q; simp [weight,lastState,wrap]
    · simp [weight,lastState,eq]
  simp_rw [point]
  simp

end FiniteStates

abbrev State := Bool × Bool

def step (marks : Finset (Fin (m+1))) (w : Fin (m+1) → Bool → Bool → ℚ≥0)
    (i : Fin (m+1)) (p q : State) : ℚ≥0 :=
  if p.2=q.1 ∧ allowed marks i p.1 p.2 q.2 then w i p.2 q.2 else 0

def unpair {I : Type*} : (I → State) ≃ (I → Bool) × (I → Bool) where
  toFun f := (fun i => (f i).2, fun i => (f i).1)
  invFun p := fun i => (p.2 i,p.1 i)
  left_inv _ := rfl
  right_inv _ := rfl

/-- The trace of the actual four-state product = the labelled cyclic sum.
Each passing word contributes exactly its ordinary edge product once. -/
theorem trace_passes (marks : Finset (Fin (m+1))) (w : Fin (m+1) → Bool → Bool → ℚ≥0) :
    ∑ q : State, mulWord (step marks w) q q =
      ∑ x : Fin (m+1) → Bool, (if _ : passes marks x then ∏ i, w i (x (prev i)) (x i) else 0) := by
  classical
  rw [← closed_walks (step marks w)]
  let term (x y : Fin (m+1) → Bool) :=
    ∏ i, step marks w i (y (prev i),x (prev i)) (y i,x i)
  have sep : (∑ f : Fin (m+1) → State, ∏ i, step marks w i (f (prev i)) (f i)) =
      ∑ p : (Fin (m+1) → Bool) × (Fin (m+1) → Bool), term p.1 p.2 :=
    (unpair (I := Fin (m+1))).sum_comp (fun p => term p.1 p.2)
  rw [sep,Fintype.sum_prod_type]
  refine sum_congr rfl (fun x _ => ?_)
  let prevWord := fun i => x (prev i)
  have eq (y : Fin (m+1) → Bool) : term x y =
      if y=prevWord then (if passes marks x then ∏ i, w i (x (prev i)) (x i) else 0) else 0 := by
    by_cases hy : y=prevWord
    · subst y
      rw [if_pos rfl]
      by_cases h : passes marks x
      · rw [if_pos h]
        exact prod_congr rfl fun i _ => by simp [step,prevWord,h i]
      · rw [if_neg h]
        simp only [passes,not_forall] at h
        obtain ⟨i, bad⟩ := h
        exact prod_eq_zero (mem_univ i) (by simp [step,prevWord,bad])
    · rw [if_neg hy]
      obtain ⟨i,bad⟩ : ∃ i, x (prev i) ≠ y i := by
        by_contra! same
        exact hy (funext (fun i => (same i).symm))
      exact prod_eq_zero (mem_univ i) (by simp [step,bad])
  simp_rw [eq]
  simp

def wheelWeight (marks : Finset (Fin (m+1))) (t z γ : ℚ≥0) (D j : ℕ)
    (i : Fin (m+1)) (a b : Bool) :=
  entry t z D j (decide (i ∈ marks)) a b *
    (if !decide (i ∈ marks) && decide (a ≠ b) then γ else 1)

def cutWeight (e : Fin (m+1) ≃ Slots n) (marks : Finset (Fin (m+1)))
    (t z γ : ℚ≥0) (D j : ℕ) (s : Finset (Slots n)) :=
  t ^ bestExp (cycleArcs e marks) D j s * γ ^ (ordinary (cycleArcs e marks) s).card * z ^ s.card

/-- In the integral-exponent normalization of the 2449/2454 wheel, a marked gap
carries an extra factor t^j. The corresponding trace uses exactly the
original cut statistic, the crossing-matching correction, and checker count. -/
theorem weighted_graph_trace (e : Fin (m+1) ≃ Slots n) (marks : Finset (Fin (m+1)))
    (t z γ : ℚ≥0) (D j : ℕ) :
    ∑ q : State, mulWord (step marks (wheelWeight marks t z γ D j)) q q =
      ∑ s : Finset (Slots n), (if passes marks (labelling e s) then cutWeight e marks t z γ D j s else 0) := by
  rw [trace_passes]
  symm
  refine Fintype.sum_equiv (labelling e) _ _ (fun s => ?_)
  by_cases hp : passes marks (labelling e s)
  · simp only [hp, if_pos, dite_true, reduceDIte]
    have correction :
        (∏ i : Fin (m+1), (if !decide (i ∈ marks) &&
          decide (labelling e s (prev i) ≠ labelling e s i) then γ else 1)) =
          γ ^ (ordinary (cycleArcs e marks) s).card := by
      simp [ordinary,cycleArcs,labelling,← Finset.prod_filter]
    simp only [wheelWeight,entry,prod_mul_distrib,prod_pow_eq_pow_sum,label_card,correction,cutWeight]
    rw [mul_right_comm]
    rfl
  · simp [hp]

/-- Any population of actual boundary-minimising checker sets contributes
at most this trace. Each member can have different contact labels. -/
theorem minimal_sum_le_trace (e : Fin (m+1) ≃ Slots n) (hm : 0<m)
    (marks : Finset (Fin (m+1))) (π : Equiv.Perm (Slots n))
    (t z γ : ℚ≥0) (D j : ℕ) (S : Finset (Finset (Slots n)))
    (minimizers : ∀ s ∈ S, ∃ c, minimal (cycleArcs e marks) π s c) :
    ∑ s ∈ S, cutWeight e marks t z γ D j s ≤
      ∑ q : State, mulWord (step marks (wheelWeight marks t z γ D j)) q q := by
  rw [weighted_graph_trace]
  let f (s : Finset (Slots n)) :=
    if passes marks (labelling e s) then cutWeight e marks t z γ D j s else 0
  have agree : ∀ s ∈ S, cutWeight e marks t z γ D j s = f s := by
    intro s hs
    obtain ⟨c, minimality⟩ := minimizers s hs
    simp [f,minimal_passes e hm marks π s c minimality]
  rw [sum_congr rfl agree]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => zero_le _)

/-- The entries before state-overlap and checker-minimality tests, in exactly
the unscaled normalization of the rational row verifier. -/
def rawWeight (marks : Finset (Fin (m+1))) (t z γ : ℚ≥0) (D j : ℕ)
    (i : Fin (m+1)) (a b : Bool) : ℚ≥0 :=
  if i ∈ marks then
    if a then (if b then z/t^j else t^(D-j))
    else (if b then z*t^(D-j) else 1)
  else
    if a=b then (if b then z else 1)
    else (if b then z*t^D*γ else t^D*γ)

theorem scaled_raw (marks : Finset (Fin (m+1))) (t z γ : ℚ≥0) (ht : 0<t)
    (D j : ℕ) (hj : j≤D) (i : Fin (m+1)) (a b : Bool) :
    wheelWeight marks t z γ D j i a b =
      (if i∈marks then t^j else 1) * rawWeight marks t z γ D j i a b := by
  have ex0 (a b : Bool) := (entry_exponents D j hj a b).1
  have ex1 (a b : Bool) := (entry_exponents D j hj a b).2
  have p : t^(D-j) * t^j = t^D := by rw [← pow_add, Nat.sub_add_cancel hj]
  by_cases mark : i∈marks
  · cases a <;> cases b <;> simp [wheelWeight,rawWeight,entry,mark,ex1,bit]
    all_goals first | (rw [←p]; ring) | (rw [mul_comm,div_mul_cancel₀ _ (pow_ne_zero _ (ne_of_gt ht))])
  · cases a <;> cases b <;> simp [wheelWeight,rawWeight,entry,mark,ex0,bit,mul_comm,mul_assoc,mul_left_comm]

/-- The factor that converts the genuine cut weights to the row checker's
four-state trace is one factor t^j per contact, independent of the colouring. -/
theorem raw_graph_trace (e : Fin (m+1) ≃ Slots n) (marks : Finset (Fin (m+1)))
    (t z γ : ℚ≥0) (ht : 0<t) (D j : ℕ) (hj : j≤D) :
    (t^j)^marks.card * (∑ q : State, mulWord (step marks (rawWeight marks t z γ D j)) q q) =
      ∑ s : Finset (Slots n), (if passes marks (labelling e s) then cutWeight e marks t z γ D j s else 0) := by
  rw [← weighted_graph_trace,trace_passes,trace_passes,Finset.mul_sum]
  refine sum_congr rfl (fun x _ => ?_)
  by_cases h : passes marks x
  · simp only [h, dite_true, reduceDIte]
    simp_rw [scaled_raw marks t z γ ht D j hj]
    rw [prod_mul_distrib]
    simp [← Finset.prod_filter]
  · simp [h]

end Wheel19Filter
