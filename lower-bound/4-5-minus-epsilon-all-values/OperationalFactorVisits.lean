import OrdinaryFactorLocalSolver

/-! Exact number of candidate invocations in an exhausted neighborhood. A
one-unit surcharge, applied only at candidate calls, identifies the count
even when the individual candidate costs differ. -/
namespace OperationalFactorVisits
open OrdinaryFactorLocalWork (Counted)
open OrdinaryFactorLocalEnumeration (walk first options)
open OrdinaryInitialOptimization (EdgeId complete)
open OrdinaryFactorLocalSolver (test trial Admissible)
open OrdinaryFactorLocalSearch (profit Partial)
open private test_some trial_some trial_none from OrdinaryFactorLocalSolver
open private listSum from OrdinaryInitialOptimizationFactor

private def Extra {Y : Type} (number : Nat) (a b : Counted (Option Y)) : Prop :=
  a.1=none ∧ b.1=none ∧ b.2=a.2+number

private theorem each {E Y : Type} (f g : E → Counted (Option Y)) (cost : Nat)
    (visits : ∀ x, Extra cost (f x) (g x)) (xs : List E) :
    Extra (xs.length*cost) (first f xs) (first g xs) := by
  induction xs with
  | nil => simp [Extra,first]
  | cons x xs ih =>
    obtain ⟨fa,ga,delta⟩ := visits x
    obtain ⟨ff,gg,dd⟩ := ih
    simp only [Extra,first,fa,ga,ff,gg,dd,delta,List.length_cons,Nat.succ_mul,and_self,true_and]
    omega

private theorem words {E Y : Type} (opts : List (Option E)) (f g : List E → Counted (Option Y))
    (cost : Nat) (base : ∀ p, Extra cost (f p) (g p)) (d : Nat) (p : List E) :
    Extra (opts.length^d * cost) (walk opts f d p) (walk opts g d p) := by
  induction d generalizing p with
  | zero => simpa [walk] using base p
  | succ d ih =>
    unfold walk
    rw [pow_succ,Nat.mul_right_comm (opts.length^d) opts.length cost,Nat.mul_comm _ opts.length]
    apply each
    intro o
    obtain ⟨a,b,t⟩ := ih (OrdinaryFactorLocalEnumeration.push o p)
    exact ⟨a,b,by dsimp only; omega⟩

/-- Adding one unit solely at a physical candidate invocation raises an
exhausted trial's counter by exactly |opts|^(2q+1). The branch decisions in
the original and the instrumented search coincide. -/
theorem exhausted {E Y : Type} (opts : List (Option E)) (q : Nat)
    (f : List E → List E → Counted (Option Y)) (miss : ∀ a d, (f a d).1=none) :
    let plain := walk opts (fun a => walk opts (f a) (q+1) []) q []
    let counted := walk opts (fun a => walk opts (fun d => ((f a d).1,(f a d).2+1)) (q+1) []) q []
    plain.1=none ∧ counted.1=none ∧ counted.2=plain.2+opts.length^(2*q+1) := by
  let bumped (a d : List E) := ((f a d).1,(f a d).2+1)
  have inner (a : List E) : Extra (opts.length^(q+1)) (walk opts (f a) (q+1) [])
      (walk opts (bumped a) (q+1) []) := by
    simpa using words opts (f a) (bumped a) 1 (fun d => ⟨miss a d,miss a d,rfl⟩) (q+1) []
  have outer := words opts (fun a => walk opts (f a) (q+1) []) (fun a => walk opts (bumped a) (q+1) [])
    (opts.length^(q+1)) inner q []
  rwa [←pow_add,show q+(q+1)=2*q+1 by omega] at outer

/-- An optimal admitted price makes every actual candidate fail. This
criterion accounts for the strict-improvement test in the production solver. -/
theorem maximal_misses {n : Nat} (cap : Nat) (w : EdgeId n → Nat) (ids : List (EdgeId n))
    (unique : ids.Nodup) (all : ∀e,e∈ids) (s : OrdinaryFactorLocalSolver.State n)
    (top : profit w Finset.univ ≤ s.2) (a d : List (EdgeId n)) : (test cap w ids s a d).1 = none := by
  cases h : (test cap w ids s a d).1 with
  | none => rfl
  | some y =>
    obtain ⟨valid,gain,_⟩ := test_some cap w ids unique all s y a d h
    have le : profit w y.1.toFinset ≤ profit w Finset.univ :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => Nat.zero_le _)
    have prod := valid.2.2
    omega

/-- With one positive edge of price at least two and capacity two, the first trial
from the actual initial state succeeds. The improved state reaches the
total available price, so the second trial is exhausted. This example
works in every graph with at least one edge and for every positive radius. -/
theorem reached_exhaustion {n : Nat} (e : EdgeId n) (ids : List (EdgeId n))
    (unique : ids.Nodup) (all : ∀x,x∈ids) (q price : Nat) (pos : 0<q) (two : 2≤price) :
    let w := fun j : EdgeId n => if j=e then price else 0
    ∃ s : OrdinaryFactorLocalSolver.State n,
      (trial q 2 w ids (options ids) ([],0)).1 = some s ∧ s.2 = price ∧
      (∀ a d, (test 2 w ids s a d).1 = none) ∧ (ids.map w).sum = price := by
  let w := fun j : EdgeId n => if j=e then price else 0
  have score (x : Finset (EdgeId n)) : profit w x = (if e∈x then price else 0) := by
    classical
    simp [profit,w]
  have zero : Admissible 2 w ([],0) := by
    refine ⟨by simp,?_,?_⟩
    · simp [Partial]
    · simp [profit]
  have cap : Partial 2 ({e} : Finset _) := by
    intro v
    simp only [Finset.sum_singleton,OrdinaryDual.degreeAt]
    split <;> split <;> decide
  cases firstHit : (trial q 2 w ids (options ids) ([],0)).1 with
  | none =>
    have opt := trial_none unique all zero firstHit
    have eq := opt {e} ∅ (by simpa using pos) (by simp) (by simpa using cap)
    simp [score] at eq
    omega
  | some s =>
    obtain ⟨valid,improves,_⟩ := trial_some unique all firstHit
    have eq : s.2=price := by
      have amount := (valid.2.2).trans (score s.1.toFinset)
      split at amount <;> omega
    refine ⟨s,firstHit,eq,maximal_misses 2 w ids unique all s (by simp [score,eq]),?_⟩
    have full : ids.toFinset=Finset.univ := by ext j; simp [all j]
    exact (listSum ids w unique).trans (show profit w ids.toFinset = price by simp [full,score])

end OperationalFactorVisits
#print axioms OperationalFactorVisits.exhausted
#print axioms OperationalFactorVisits.reached_exhaustion
