import OperationalMatchingPredicates

/-! Insertion sort and endpoint labelling for the exact representation
expected after a factor search. All lexicographic comparisons run on the
unary comparison machine. -/
namespace OperationalMatchingEdgeOrder
open OperationalTrace (Within)
open OrdinaryInitialOptimization (EdgeId label)
open OrdinaryColors (Edge)
open OrdinaryFactorEdgeListBits (edgeListBits)
open private ins sort before labelList from OrdinaryFactorEdgeListBits


inductive Frame (n : Nat) where
  | insert (e : EdgeId n)
  | check (e a : EdgeId n) (tail : List (EdgeId n))
  | cons (a : EdgeId n)
  | labels
  | output (a : Edge)

inductive Control (n : Nat) where
  | start (xs : List (EdgeId n))
  | sort (xs : List (EdgeId n))
  | insert (e : EdgeId n) (xs : List (EdgeId n))
  | edges (xs : List (EdgeId n))
  | test (s : OperationalMatchingPredicates.State)
  | label (xs : List (EdgeId n))
  | result (es : List Edge)
  | invalid
abbrev State (n : Nat) := Control n × List (Frame n)

def step {n : Nat} : State n → State n
  | (.start xs,k) => (.sort xs,.labels::k)
  | (.sort [],k) => (.edges [],k)
  | (.sort (a::xs),k) => (.sort xs,.insert a::k)
  | (.edges xs,.insert a::k) => (.insert a xs,k)
  | (.insert e [],k) => (.edges [e],k)
  | (.insert e (a::xs),k) => (.test (.expr (OperationalMatchingPredicates.before e a),[]),.check e a xs::k)
  | (.test (.flag true,[]),.check e a xs::k) => (.edges (e::a::xs),k)
  | (.test (.flag false,[]),.check e a xs::k) => (.insert e xs,.cons a::k)
  | (.test s,k) => (.test (OperationalMatchingPredicates.step s),k)
  | (.edges xs,.cons a::k) => (.edges (a::xs),k)
  | (.edges xs,.labels::k) => (.label xs,k)
  | (.label [],k) => (.result [],k)
  | (.label (a::xs),k) => (.label xs,.output (label a)::k)
  | (.result t,.output a::k) => (.result (a::t),k)
  | (.result t,[]) => (.result t,[])
  | _ => (.invalid,[])

private abbrev Run {n : Nat} (a b : Control n) (k : List (Frame n)) (c : Nat) :=
  Within step (a,k) (b,k) c
private abbrev one {n : Nat} (s : State n) := Within.single (step:=step) s

private theorem cmp_run {n : Nat} (e a : EdgeId n) (xs : List (EdgeId n)) (k : List (Frame n)) :
    Run (.test (.expr (OperationalMatchingPredicates.before e a),[])) (.test (.flag (before e a).1,[])) (.check e a xs::k)
      (OperationalMatchingPredicates.eval (OperationalMatchingPredicates.before e a)).2 := by
  apply Within.lift (fun s => (Control.test s,.check e a xs::k)) _ (OperationalMatchingPredicates.run (OperationalMatchingPredicates.before e a) [])
  intro s
  obtain ⟨c,fs⟩ := s
  cases c with
  | expr _ => exact Or.inl rfl
  | flag b => cases fs <;> cases b <;> first | exact Or.inl rfl | exact Or.inr rfl

private theorem insert_run {n : Nat} (e : EdgeId n) (xs : List (EdgeId n)) (k : List (Frame n)) :
    Run (.insert e xs) (.edges (ins e xs).1) k (2*(ins e xs).2) := by
  induction xs generalizing k with
  | nil => exact (one _).mono (by decide : 1≤2*3)
  | cons a xs ih =>
    have t := (one (.insert e (a::xs),k)).seq (cmp_run e a xs k)
    have cost : (OperationalMatchingPredicates.eval (OperationalMatchingPredicates.before e a)).2 ≤ (before e a).2 := by
      unfold OperationalMatchingPredicates.before before; simp only [OperationalMatchingPredicates.eval]; omega
    cases b : (before e a).1 with
    | true =>
      rw [b] at t
      simp only [ins,b,if_true]
      exact (t.seq (one _)).mono (by omega)
    | false =>
      rw [b] at t
      simp only [ins,b,Bool.false_eq_true,if_false]
      have r := (t.seq (one _)).seq (ih (.cons a::k))
      apply (r.seq (one (.edges (ins e xs).1,.cons a::k))).mono
      omega

private theorem sort_run {n : Nat} (xs : List (EdgeId n)) (k : List (Frame n)) :
    Run (.sort xs) (.edges (sort xs).1) k (2*(sort xs).2) := by
  induction xs generalizing k with
  | nil => exact (one _).mono (by decide : 1≤2*1)
  | cons a xs ih =>
    have t := (one (.sort (a::xs),k)).seq (ih (.insert a::k))
    apply ((t.seq (one _)).seq (insert_run a (sort xs).1 k)).mono
    simp only [sort]; omega

private theorem label_run {n : Nat} (xs : List (EdgeId n)) (k : List (Frame n)) :
    Run (.label xs) (.result (labelList xs).1) k (labelList xs).2 := by
  induction xs generalizing k with
  | nil => exact one _
  | cons a xs ih =>
    have t := (one (.label (a::xs),k)).seq (ih (.output (label a)::k))
    apply (t.seq (one _)).mono
    simp only [labelList]; omega

theorem run {n : Nat} (xs : List (EdgeId n)) :
    Run (.start xs) (.result (edgeListBits xs).1) [] (2*(edgeListBits xs).2) := by
  have t := (one (.start xs,[])).seq (sort_run xs [.labels])
  apply ((t.seq (one _)).seq (label_run (sort xs).1 [])).mono
  simp only [edgeListBits]; omega

end OperationalMatchingEdgeOrder
#print axioms OperationalMatchingEdgeOrder.run
