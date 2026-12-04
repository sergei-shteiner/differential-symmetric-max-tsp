import OperationalMatchingPredicates
import OrdinaryFactorCompletionFull

/-! Reconstruct an ordered list of degree-factor edge identifiers by tracing
closed rows in both orientations. Equality tests inspect unary city labels.
Every search and every result-list cons has a separate transition. -/
namespace OperationalTwoCollect
open OperationalTrace (Within)
open OrdinaryInitialOptimization (EdgeId label)
open OperationalMatchingPredicates (paired eval)
open private sameEdge walk onCycle onRows reconstruct from OrdinaryFactorCompletionFull
abbrev Rows := List (List Nat)
abbrev Edges (n : Nat) := List (EdgeId n)
inductive Frame (n : Nat) where
  | restWalk (e : EdgeId n) (b z : Nat) (bs : List Nat)
  | restRows (e : EdgeId n) (rs : Rows)
  | either (b : Bool)
  | restEdges (rs : Rows) (e : EdgeId n) (es : Edges n)
  | consIf (b : Bool) (e : EdgeId n)
inductive Control (n : Nat) where
  | compare (s : OperationalMatchingPredicates.State)
  | walk (e : EdgeId n) (a z : Nat) (xs : List Nat)
  | cycle (e : EdgeId n) (xs : List Nat)
  | rows (e : EdgeId n) (rs : Rows)
  | collect (rs : Rows) (es : Edges n)
  | flag (b : Bool)
  | result (es : Edges n)
  | invalid
abbrev State (n : Nat) := Control n × List (Frame n)
private def test {n : Nat} (e : EdgeId n) (a b : Nat) : Control n := .compare (.expr (paired e a b),[])
def start {n : Nat} (rs : Rows) (ids : Edges n) : State n := (.collect rs ids,[])
def step {n : Nat} : State n → State n
  | (.compare (.flag b,[]),k) => (.flag b,k)
  | (.compare s,k) => (.compare (OperationalMatchingPredicates.step s),k)
  | (.walk e a z [],k) => (test e a z,k)
  | (.walk e a z (b::bs),k) => (test e a b,.restWalk e b z bs::k)
  | (.flag b,.restWalk e v z bs::k) => (.walk e v z bs,.either b::k)
  | (.flag t,.either b::k) => (.flag (b||t),k)
  | (.cycle _ [],k) => (.flag false,k)
  | (.cycle e (a::xs),k) => (.walk e a a xs,k)
  | (.rows _ [],k) => (.flag false,k)
  | (.rows e (r::rs),k) => (.cycle e r,.restRows e rs::k)
  | (.flag b,.restRows e rs::k) => (.rows e rs,.either b::k)
  | (.collect _ [],k) => (.result [],k)
  | (.collect rs (e::es),k) => (.rows e rs,.restEdges rs e es::k)
  | (.flag b,.restEdges rs e es::k) => (.collect rs es,.consIf b e::k)
  | (.result es,.consIf b e::k) => (.result (if b then e::es else es),k)
  | (.result es,[]) => (.result es,[])
  | _ => (.invalid,[])
private abbrev Run {n : Nat} (a b : Control n) (k : List (Frame n)) (u : Nat) := Within step (a,k) (b,k) u
private abbrev one {n : Nat} (s : State n) := Within.single (step:=step) s

private theorem compare {n : Nat} (e : EdgeId n) (a b : Nat) (k : List (Frame n)) :
    Run (test e a b) (.flag (sameEdge e a b).1) k ((sameEdge e a b).2+1) := by
  have t := Within.lift (outer:=step) (fun s => (Control.compare s,k)) (by
    rintro ⟨c,l⟩; cases c <;> cases l <;> first | exact Or.inl rfl | exact Or.inr rfl)
    (OperationalMatchingPredicates.run (paired e a b) [])
  apply (t.seq (one _)).mono
  dsimp only [paired,eval,sameEdge]; omega

private theorem walk_run {n : Nat} (e : EdgeId n) (a z : Nat) (xs : List Nat) (k : List (Frame n)) :
    Run (.walk e a z xs) (.flag (walk e a z xs).1) k (2*(walk e a z xs).2) := by
  induction xs generalizing a k with
  | nil =>
    apply ((one (.walk e a z [],k)).seq (compare e a z k)).mono
    simp only [walk]; omega
  | cons b bs ih =>
    have t := (one (.walk e a z (b::bs),k)).seq (compare e a b (.restWalk e b z bs::k))
    have u := (t.seq (one _)).seq (ih b (.either (sameEdge e a b).1::k))
    apply (u.seq (one _)).mono
    simp only [walk]; omega

private theorem cycle_run {n : Nat} (e : EdgeId n) (xs : List Nat) (k : List (Frame n)) :
    Run (.cycle e xs) (.flag (onCycle e xs).1) k (2*(onCycle e xs).2) := by
  cases xs with
  | nil => exact (one _).mono (by decide : 1≤2)
  | cons a xs =>
    apply ((one (.cycle e (a::xs),k)).seq (walk_run e a a xs k)).mono
    simp only [onCycle]; omega

private theorem rows_run {n : Nat} (e : EdgeId n) (rs : Rows) (k : List (Frame n)) :
    Run (.rows e rs) (.flag (onRows e rs).1) k (2*(onRows e rs).2) := by
  induction rs generalizing k with
  | nil => exact (one _).mono (by decide : 1≤2)
  | cons r rs ih =>
    have t := (one (.rows e (r::rs),k)).seq (cycle_run e r (.restRows e rs::k))
    have u := (t.seq (one _)).seq (ih (.either (onCycle e r).1::k))
    apply (u.seq (one _)).mono
    simp only [onRows]; omega

private theorem collect {n : Nat} (rs : Rows) (es : Edges n) (k : List (Frame n)) :
    Run (.collect rs es) (.result (reconstruct rs es).1) k (2*(reconstruct rs es).2) := by
  induction es generalizing k with
  | nil => exact (one _).mono (by decide : 1≤2)
  | cons e es ih =>
    have t := (one (.collect rs (e::es),k)).seq (rows_run e rs (.restEdges rs e es::k))
    have u := (t.seq (one _)).seq (ih (.consIf (onRows e rs).1 e::k))
    apply (u.seq (one _)).mono
    simp only [reconstruct]; omega

theorem run {n : Nat} (rs : Rows) (ids : Edges n) :
    Within step (start rs ids) (.result (reconstruct rs ids).1,[]) (2*(reconstruct rs ids).2) :=
  collect rs ids []
end OperationalTwoCollect
#print axioms OperationalTwoCollect.run
