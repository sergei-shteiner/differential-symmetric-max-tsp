import Operational751Dispatch
import OrdinaryFactorLocalSolver

/-! A pushdown implementation of the two neighborhood searches and of the
outer improvement loop. Each transition advances one search position, one
continuation, or one instruction of the supplied candidate tester. It never
builds the set of edit words or invokes a complete candidate test in a step. -/
namespace OperationalFactorTrial
open Operational751Dispatch (Leaf Port)
open OperationalTrace (Within)
open OrdinaryFactorLocalWork (Counted)
open OrdinaryFactorLocalEnumeration (first push walk)
open OrdinaryInitialOptimization (EdgeId)

inductive Phase (E : Type) where
  | add
  | drop (additions : List E)

inductive Frame (E Y : Type) where
  | siblings (current : Y) (phase : Phase E) (depth : Nat) (edits : List E) (rest : List (Option E))
  | improve (remaining : Nat) (current : Y)

abbrev Tester (E Y : Type) := Leaf (Y × List E × List E) (Option Y)

inductive Control (E Y : Type) (test : Tester E Y) where
  | descend (current : Y) (phase : Phase E) (depth : Nat) (edits : List E)
  | choices (current : Y) (phase : Phase E) (depth : Nat) (edits : List E) (rest : List (Option E))
  | candidate (s : test.Frame)
  | answer (hit : Option Y)
  | improve (remaining : Nat) (current : Y)
  | done (current : Y)

abbrev State {E Y : Type} (t : Tester E Y) := Control E Y t × List (Frame E Y)

def step {E Y : Type} (q : Nat) (opts : List (Option E)) (test : Tester E Y) :
    State test → State test
  | (.descend s phase depth p,k) => match depth with
    | 0 => match phase with
      | .add => (.descend s (.drop p) (q+1) [],k)
      | .drop a => (.candidate (.start (s,a,p)),k)
    | d+1 => (.choices s phase d p opts,k)
  | (.choices _ _ _ _ [],k) => (.answer none,k)
  | (.choices s phase d p (o::os),k) =>
    (.descend s phase d (push o p),.siblings s phase d p os::k)
  | (.candidate (.returned hit),k) => (.answer hit,k)
  | (.candidate x,k) => (.candidate (test.step x),k)
  | (.answer none,.siblings s phase d p os::k) => (.choices s phase d p os,k)
  | (.answer (some y),.siblings _ _ _ _ _::k) => (.answer (some y),k)
  | (.improve 0 s,k) => (.done s,k)
  | (.improve (fuel+1) s,k) => (.descend s .add q [],.improve fuel s::k)
  | (.answer none,.improve _ s::k) => (.done s,k)
  | (.answer (some y),.improve fuel _::k) => (.improve fuel y,k)
  | (x,k) => (x,k)

variable {E Y : Type} (q : Nat) (opts : List (Option E)) (test : Tester E Y)
private abbrev Run (a b : Control E Y test) (k : List (Frame E Y)) (cost : Nat) :=
  Within (step q opts test) (a,k) (b,k) cost

private theorem walk_run (current : Y) (phase : Phase E) (leaf : List E → Counted (Option Y))
    (C extra : Nat) (pos : 0<C) (slack : extra≤6)
    (base : ∀ p k, Run q opts test (.descend current phase 0 p) (.answer (leaf p).1) k (C*(leaf p).2+extra))
    (depth : Nat) (p : List E) (k : List (Frame E Y)) :
    Run q opts test (.descend current phase depth p) (.answer (walk opts leaf depth p).1) k
      (C*(walk opts leaf depth p).2+extra+1) := by
  induction depth generalizing p k with
  | zero => exact (base p k).mono (by simp only [walk]; omega)
  | succ depth visit =>
    let branch (o : Option E) := let t := walk opts leaf depth (push o p); (t.1,t.2+4)
    have sweep (os : List (Option E)) :
        Run q opts test (.choices current phase depth p os) (.answer (first branch os).1) k
          (C*(first branch os).2) := by
      induction os with
      | nil =>
        apply (Within.single (step := step q opts test) (.choices current phase depth p [],k)).mono
        simpa [first] using pos
      | cons o os next =>
        let fk := Frame.siblings current phase depth p os
        have v := (Within.single (step := step q opts test) (.choices current phase depth p (o::os),k)).seq
          (visit (push o p) (fk::k))
        cases h : (walk opts leaf depth (push o p)).1 with
        | none =>
          rw [h] at v
          simp only [first,branch,h]
          apply ((v.seq (Within.single _)).seq next).mono
          simp only [Nat.mul_add]; dsimp only [branch] at *; omega
        | some y =>
          rw [h] at v
          simp only [first,branch,h]
          apply (v.seq (Within.single _)).mono
          simp only [Nat.mul_add]; dsimp only [branch] at *; omega
    apply ((Within.single (step := step q opts test) (.descend current phase (depth+1) p,k)).seq (sweep opts)).mono
    change 1+C*(first branch opts).2 ≤ C*(first branch opts).2+extra+1
    omega

private theorem test_run (current : Y) (a d : List E) (k : List (Frame E Y)) (out : Option Y) (bill : Nat)
    (h : test.Call (current,a,d) out bill) :
    Run q opts test (.descend current (.drop a) 0 d) (.answer out) k (bill+2) := by
  have inside := Within.lift (outer := step q opts test) (fun s => (Control.candidate s,k))
    (by intro s; cases s <;> first | exact Or.inl rfl | exact Or.inr rfl) h
  have t := (Within.single (step := step q opts test) (.descend current (.drop a) 0 d,k)).seq inside
  apply (t.seq (Within.single _)).mono
  omega

/-- All trace premises concern actual candidate tests. Enumeration, early exit
and both nested stacks are implemented above. -/
theorem trial_run (current : Y) (check : List E → List E → Counted (Option Y)) (C : Nat) (pos : 0<C)
    (tests : ∀ a d, test.Call (current,a,d) (check a d).1 (C*(check a d).2))
    (k : List (Frame E Y)) :
    let trial := walk opts (fun a => walk opts (check a) (q+1) []) q []
    Run q opts test (.descend current .add q []) (.answer trial.1) k (C*trial.2+5) := by
  let inner (a : List E) := walk opts (check a) (q+1) []
  apply walk_run q opts test current .add inner C 4 pos (by decide)
  intro a stack
  have nested := walk_run q opts test current (.drop a) (check a) C 2 pos (by decide)
    (fun d s => test_run q opts test current a d s _ _ (tests a d)) (q+1) [] stack
  apply ((Within.single (step := step q opts test) (.descend current .add 0 a,stack)).seq nested).mono
  change 1+(C*(inner a).2+2+1) ≤ C*(inner a).2+4
  omega

/-- At the production entry, every improvement is followed by the same next
state. No price monotonicity or admissibility assumption is needed to simulate
the step count or the returned state. -/
theorem solver_run {n : Nat} (q cap : Nat) (w : EdgeId n → Nat) (ids : List (EdgeId n))
    (opts : List (Option (EdgeId n))) (device : Tester (EdgeId n) (OrdinaryFactorLocalSolver.State n))
    (C : Nat) (positive : 0<C)
    (tests : ∀ s a d, let z := OrdinaryFactorLocalSolver.test cap w ids s a d
      device.Call (s,a,d) z.1 (C*z.2))
    (fuel : Nat) (s : OrdinaryFactorLocalSolver.State n) (k : List (Frame _ _)) :
    let z := OrdinaryFactorLocalSolver.run q cap w ids opts fuel s
    Run q opts device (.improve fuel s) (.done z.1) k ((C+2)*z.2) := by
  induction fuel generalizing s with
  | zero =>
    apply (Within.single (step := step q opts device) (.improve 0 s,k)).mono
    simp [OrdinaryFactorLocalSolver.run]
  | succ fuel ih =>
    let p := OrdinaryFactorLocalSolver.trial q cap w ids opts s
    have tr := trial_run q opts device s (OrdinaryFactorLocalSolver.test cap w ids s)
      C positive (tests s) (.improve fuel s::k)
    change Run q opts device _ (.answer p.1) _ (C*p.2+5) at tr
    have h := (Within.single (step := step q opts device) (.improve (fuel+1) s,k)).seq tr
    cases hit : p.1 with
    | none =>
      rw [hit] at h
      simp only [OrdinaryFactorLocalSolver.run,show OrdinaryFactorLocalSolver.trial q cap w ids opts s = p from rfl,hit]
      apply (h.seq (Within.single _)).mono
      simp only [Nat.mul_add,Nat.add_mul]; omega
    | some y =>
      rw [hit] at h
      simp only [OrdinaryFactorLocalSolver.run,show OrdinaryFactorLocalSolver.trial q cap w ids opts s = p from rfl,hit]
      apply ((h.seq (Within.single _)).seq (ih y)).mono
      simp only [Nat.mul_add,Nat.add_mul]; omega

end OperationalFactorTrial
#print axioms OperationalFactorTrial.trial_run
#print axioms OperationalFactorTrial.solver_run
