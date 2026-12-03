import OrdinaryFactorLocalEnumeration

/-! A streamed local search with measured word primitives. Current edge
lists have no repeated IDs and every accepted replacement strictly raises
the stored integer price. -/

namespace OrdinaryFactorLocalSolver
open OrdinaryFactorLocalWork OrdinaryFactorLocalSearch OrdinaryFactorLocalEnumeration
open OrdinaryInitialOptimization
open scoped BigOperators
variable {n : Nat}
abbrev State (n : Nat) := List (EdgeId n) × Nat

def Admissible (cap : Nat) (w : EdgeId n → Nat) (s : State n) :=
  s.1.Nodup ∧ Partial cap s.1.toFinset ∧ s.2 = profit w s.1.toFinset

def test (cap : Nat) (w : EdgeId n → Nat) (ids : List (EdgeId n)) (s : State n)
    (a d : List (EdgeId n)) : Counted (Option (State n)) :=
  let z := candidate cap w s.1 a d ids
  (if z.1.2.1 && decide (s.2 < z.1.2.2) then some (z.1.1,z.1.2.2) else none,z.2+5)

def trial (q cap : Nat) (w : EdgeId n → Nat) (ids : List (EdgeId n))
    (opts : List (Option (EdgeId n))) (s : State n) :=
  walk opts (fun a => walk opts (test cap w ids s a) (q+1) []) q []

private theorem test_some (cap : Nat) (w : EdgeId n → Nat) (ids : List (EdgeId n))
    (unique : ids.Nodup) (all : ∀e, e∈ids) (s y : State n) (a d : List (EdgeId n))
    (accept : (test cap w ids s a d).1=some y) :
    Admissible cap w y ∧ s.2 < y.2 ∧ y.1.length ≤ ids.length := by
  let z := candidate cap w s.1 a d ids
  have details := candidate_value cap w s.1 a d ids unique all
  change z.1.1.Nodup ∧ _ ∧ (z.1.2.1=true ↔ _) ∧ z.1.2.2=_ at details
  change (if z.1.2.1 && decide (s.2 < z.1.2.2) then some (z.1.1,z.1.2.2) else none) = some y at accept
  split at accept
  · rename_i guard
    have both : z.1.2.1 = true ∧ decide (s.2 < z.1.2.2) = true := by
      simpa only [Bool.and_eq_true] using guard
    cases accept
    refine ⟨⟨details.1,details.2.2.1.mp both.1,details.2.2.2⟩,of_decide_eq_true both.2,?_⟩
    change (applyMove s.1 a d ids).1.length ≤ ids.length
    rw [move_value]
    exact List.length_filter_le ..
  · contradiction

private theorem trial_some {q cap : Nat} {w : EdgeId n → Nat} {ids : List (EdgeId n)}
    (unique : ids.Nodup) (all : ∀e, e∈ids) {s y : State n}
    (accept : (trial q cap w ids (options ids) s).1 = some y) :
    Admissible cap w y ∧ s.2 < y.2 ∧ y.1.length ≤ ids.length := by
  obtain ⟨a,ha⟩ := walk_some _ _ _ _ accept
  obtain ⟨d,hd⟩ := walk_some _ _ _ _ ha
  exact test_some _ _ _ unique all _ _ _ _ hd

private theorem trial_none {q cap : Nat} {w : EdgeId n → Nat} {ids : List (EdgeId n)}
    (unique : ids.Nodup) (all : ∀e, e∈ids) {s : State n} (valid : Admissible cap w s)
    (miss : (trial q cap w ids (options ids) s).1 = none) :
    LocallyOptimal q cap w s.1.toFinset := by
  intro a d ha hd admissible
  let A := a.sort (·≤·)
  let D := d.sort (·≤·)
  have missA := walk_none ids _ q [] miss A.reverse (by simpa [A] using ha) (fun x _ => all x)
  simp only [List.reverse_reverse, List.append_nil] at missA
  have missD := walk_none ids _ (q+1) [] missA D.reverse (by simpa [D] using hd) (fun x _ => all x)
  simp only [List.reverse_reverse, List.append_nil] at missD
  let z := candidate cap w s.1 A D ids
  have detail := candidate_value cap w s.1 A D ids unique all
  change _ ∧ z.1.1.toFinset = _ ∧ (z.1.2.1=true ↔ _) ∧ z.1.2.2=_ at detail
  have eq : z.1.1.toFinset = (s.1.toFinset \ d) ∪ a := by
    simpa [A,D] using detail.2.1
  have ok := detail.2.2.1.mpr (eq ▸ admissible)
  have price := detail.2.2.2
  rw [eq] at price
  change (if z.1.2.1 && decide (s.2 < z.1.2.2) then some (z.1.1,z.1.2.2) else none) = none at missD
  by_contra! better
  have pos : s.2 < z.1.2.2 := by rw [price,valid.2.2]; exact better
  simp [ok,pos] at missD

def trialBudget (n m q : Nat) :=
  (m+3)^q * ((m+3)^(q+1)*(candidateBudget n m m q (q+1)+17) + 12)

private theorem edit_bound {X A D m q : Nat} (h : X≤m) (ha : A≤q) (hd : D≤q+1) :
    candidateBudget n m X A D ≤ candidateBudget n m m q (q+1) := by
  have t := Nat.add_le_add (Nat.add_le_add h ha) hd
  have u := Nat.mul_le_mul_left m (Nat.add_le_add_left (Nat.mul_le_mul_left 8 t) 11)
  unfold candidateBudget
  omega

theorem trial_cost (q cap : Nat) (w : EdgeId n → Nat) (ids : List (EdgeId n)) (s : State n)
    (len : s.1.length ≤ ids.length) :
    (trial q cap w ids (options ids) s).2 ≤ trialBudget n ids.length q := by
  let opts := options ids
  let B := candidateBudget n ids.length ids.length q (q+1)+5
  let inner := (opts.length+2)^(q+1)*(B+12)
  have part (a : List (EdgeId n)) (short : a.length≤q) :
      (walk opts (test cap w ids s a) (q+1) []).2 ≤ inner := by
    have h := walk_cost opts (test cap w ids s a) (q+1) [] B (by
      intro d hd
      change (candidate cap w s.1 a d ids).2+5 ≤ _
      exact Nat.add_le_add_right ((candidate_cost _ _ _ _ _ _).trans
        (edit_bound len short (by simpa using hd))) 5)
    change _ ≤ (opts.length+2)^(q+1)*(B+12)
    omega
  have h := walk_cost opts (fun a => walk opts (test cap w ids s a) (q+1) []) q [] inner
    (fun a h => part a (by simpa using h))
  have sz : opts.length+2=ids.length+3 := by simp [opts,options]
  change (walk opts _ q []).2 ≤ _
  apply Nat.le_trans (Nat.le_add_right _ 12)
  simpa only [inner, sz, B, Nat.add_assoc, trialBudget] using h

/-- Each iteration evaluates a single streamed neighborhood, retaining the
selected factor and its score. There are no calls to a matching solver. -/
def run (q cap : Nat) (w : EdgeId n → Nat) (ids : List (EdgeId n))
    (opts : List (Option (EdgeId n))) : Nat → State n → Counted (State n)
  | 0,s => (s,1)
  | fuel+1,s =>
    let p := trial q cap w ids opts s
    match p.1 with
    | none => (s,p.2+5)
    | some y =>
      let tail := run q cap w ids opts fuel y
      (tail.1,tail.2+p.2+5)

theorem run_spec (q cap : Nat) (w : EdgeId n → Nat) (ids : List (EdgeId n))
    (unique : ids.Nodup) (all : ∀e, e∈ids) (fuel : Nat) (s : State n)
    (valid : Admissible cap w s) (len : s.1.length ≤ ids.length)
    (enough : profit w Finset.univ ≤ s.2 + fuel) :
    let out := run q cap w ids (options ids) fuel s
    Admissible cap w out.1 ∧ LocallyOptimal q cap w out.1.1.toFinset ∧
      out.2 ≤ fuel*(trialBudget n ids.length q+5)+1 := by
  induction fuel generalizing s with
  | zero =>
    refine ⟨valid,?_,by simp [run]⟩
    intro a d _ _ _
    have bound : profit w ((s.1.toFinset \ d) ∪ a) ≤ profit w Finset.univ :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => Nat.zero_le _)
    change profit w ((s.1.toFinset \ d) ∪ a) ≤ profit w s.1.toFinset
    rw [←valid.2.2]
    omega
  | succ fuel ih =>
    have cost := trial_cost q cap w ids s len
    cases h : (trial q cap w ids (options ids) s).1 with
    | none =>
      simp only [run,h]
      refine ⟨valid,trial_none unique all valid h,?_⟩
      rw [Nat.succ_mul fuel]
      omega
    | some y =>
      have good := trial_some unique all h
      have more := ih y good.1 good.2.2 (by omega)
      simp only [run,h]
      refine ⟨more.1,more.2.1,?_⟩
      rw [Nat.succ_mul fuel]
      have := more.2.2
      omega

end OrdinaryFactorLocalSolver
#print axioms OrdinaryFactorLocalSolver.trial_cost
#print axioms OrdinaryFactorLocalSolver.run_spec
