import OrdinaryComponentPaths
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Tactic.Ring

/-! Deterministic exposure of an external matching in the Hassin–Rubinstein
algorithm, following van Zuylen (Discrete Applied Mathematics 161, 2013,
Theorem 3.2). The input describes two *adaptive* legal choices at each block.
The choice with the larger sum of endpoint estimators retains at least a
quarter of the external weight after all blocks have been processed. The
proof does not require the choices made at different blocks to be independent.

The local construction of the two legal path-forest moves is a separate
combinatorial lemma. It is not assumed to be a source of random bits. -/
namespace OrdinaryTransferExposure

abbrev Edge := Nat × Nat

/-- `free` records the exposed endpoints of processed blocks. The state may
also contain the current forest, which determines the two next transfers. -/
structure Offers (S : Type) (owner : Nat → Nat) where
  free : S → Nat → Bool
  take : S → Nat → Bool → S
  preserve : ∀ s j b v,owner v<j → free (take s j b) v=free s v
  expose : ∀ s j v,owner v=j → free (take s j false) v=true ∨ free (take s j true) v=true

variable {S : Type} {owner : Nat → Nat}

/-- Twice the lower bound on the probability that a vertex is exposed. -/
def unit (o : Offers S owner) (s : S) (j v : Nat) : Int :=
  if owner v<j then if o.free s v then 2 else 0 else 1

private theorem unit_nn (o : Offers S owner) (s : S) (j v : Nat) : 0≤unit o s j v := by
  unfold unit; split_ifs <;> decide

private theorem kept (o : Offers S owner) (s : S) (j v : Nat) (ne : owner v≠j) (b : Bool) :
    unit o (o.take s j b) (j+1) v=unit o s j v := by
  by_cases old : owner v<j
  · simp [unit,old,show owner v<j+1 by omega,o.preserve s j b v old]
  · simp [unit,old,show ¬owner v<j+1 by omega]

private theorem exposed (o : Offers S owner) (s : S) (j v : Nat) (here : owner v=j) :
    2*unit o s j v≤unit o (o.take s j false) (j+1) v+unit o (o.take s j true) (j+1) v := by
  rcases o.expose s j v here with h|h <;> simp [unit,here,h] <;> split <;> decide

private def edgeUnits (o : Offers S owner) (s : S) (j : Nat) (e : Edge) :=
  unit o s j e.1*unit o s j e.2

private theorem edge_step (o : Offers S owner) (s : S) (j : Nat) (e : Edge)
    (crossing : owner e.1≠owner e.2) :
    2*edgeUnits o s j e≤edgeUnits o (o.take s j false) (j+1) e+edgeUnits o (o.take s j true) (j+1) e := by
  unfold edgeUnits
  by_cases a : owner e.1=j
  · have b : owner e.2≠j := fun h => crossing (a.trans h.symm)
    simp only [kept o s j e.2 b,←add_mul,←mul_assoc]
    exact mul_le_mul_of_nonneg_right (exposed o s j e.1 a) (unit_nn o s j e.2)
  · simp only [kept o s j e.1 a,←mul_add]
    by_cases b : owner e.2=j
    · rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left (exposed o s j e.2 b) (unit_nn o s j e.1)
    · simp only [kept o s j e.2 b]; ring_nf; rfl

/-- Four times the weighted endpoint estimator; only the edges in the
supplied list need to be scored. -/
def score (o : Offers S owner) (w : Edge → Int) (s : S) (j : Nat) (es : List Edge) :=
  (es.map (fun e => w e*edgeUnits o s j e)).sum

private theorem score_step (o : Offers S owner) (w : Edge → Int) (s : S) (j : Nat) (es : List Edge)
    (good : ∀e∈es,0≤w e ∧ owner e.1≠owner e.2) :
    2*score o w s j es≤score o w (o.take s j false) (j+1) es+score o w (o.take s j true) (j+1) es := by
  induction es with
  | nil => simp [score]
  | cons e es ih =>
    have he := good e (.head _)
    have piece := mul_le_mul_of_nonneg_left (edge_step o s j e he.2) he.1
    have tail := ih (fun f mem => good f (.tail _ mem))
    simp only [mul_add,mul_left_comm (w e) 2] at piece
    simp only [score,List.map_cons,List.sum_cons] at tail ⊢
    omega

/-- Each iteration evaluates the two transfers offered by the current
forest. There are exactly two score evaluations per processed block. -/
def run (o : Offers S owner) (w : Edge → Int) (es : List Edge) (start : S) : Nat → S
  | 0 => start
  | j+1 =>
    let s:=run o w es start j
    let a:=o.take s j false
    let b:=o.take s j true
    if score o w a (j+1) es≤score o w b (j+1) es then b else a

private theorem monotone_score (o : Offers S owner) (w : Edge → Int) (es : List Edge) (start : S)
    (good : ∀e∈es,0≤w e ∧ owner e.1≠owner e.2) (k : Nat) :
    (es.map w).sum≤score o w (run o w es start k) k es := by
  induction k with
  | zero => simp [run,score,edgeUnits,unit]
  | succ j ih =>
    have h := score_step o w (run o w es start j) j es good
    rw [run]; split <;> omega

/-- On termination, both ends of a retained edge must be truly free in the
returned state. The estimate holds for every nonnegative external edge list;
in the TSP application that list is a maximum external matching. -/
theorem quarter (o : Offers S owner) (w : Edge → Int) (es : List Edge) (start : S) (k : Nat)
    (good : ∀e∈es,0≤w e ∧ owner e.1≠owner e.2 ∧ owner e.1<k ∧ owner e.2<k) :
    let out:=run o w es start k
    (es.map w).sum≤4*((es.filter fun e => o.free out e.1 && o.free out e.2).map w).sum := by
  let out:=run o w es start k
  have bound := monotone_score o w es start (fun e h => ⟨(good e h).1,(good e h).2.1⟩) k
  have finish (xs : List Edge) (closed : ∀e∈xs,owner e.1<k ∧ owner e.2<k) :
      score o w out k xs=4*((xs.filter fun e => o.free out e.1 && o.free out e.2).map w).sum := by
    induction xs with
    | nil => simp [score]
    | cons e xs ih =>
      have at_e := closed e (.head _)
      have tail := ih (fun f h => closed f (.tail _ h))
      change w e*edgeUnits o out k e+score o w out k xs=_
      rw [tail]; cases l:o.free out e.1 <;> cases r:o.free out e.2 <;>
        (simp [edgeUnits,unit,at_e.1,at_e.2,l,r,List.filter_cons]; try ring)
  exact bound.trans_eq (finish es (fun e h => (good e h).2.2))

/-- After long cycles lose at most a fifth of their weight, the three
Hassin–Rubinstein tour estimates already give a strict gain above 3/4.
`inside` is the part of an optimal tour internal to the initial cover. -/
theorem combine_fifths (opt inside moved t₁ t₂ t₃ : Int)
    (localPaths : 4*inside≤5*t₁) (matching : opt+2*moved≤2*t₂)
    (augmented : 17*opt-inside-16*moved≤16*t₃) :
    100*opt≤133*max t₁ (max t₂ t₃) := by
  have a : t₁≤max t₁ (max t₂ t₃) := le_max_left ..
  have b : t₂≤max t₁ (max t₂ t₃) := (le_max_left ..).trans (le_max_right ..)
  have c : t₃≤max t₁ (max t₂ t₃) := (le_max_right ..).trans (le_max_right ..)
  omega

end OrdinaryTransferExposure
#print axioms OrdinaryTransferExposure.quarter
#print axioms OrdinaryTransferExposure.combine_fifths
