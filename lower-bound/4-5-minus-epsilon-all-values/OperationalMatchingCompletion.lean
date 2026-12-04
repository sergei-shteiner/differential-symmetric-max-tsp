import Differential751Polynomial
import OperationalMatchingEdgeOrder
import OperationalFactorAlphabet
import OperationalFactorMoves

/-! Complete a degree-one selection and return the sorted list of endpoint
pairs. The machine lists the free cities, groups consecutive free cities
into pairs, then filters the dense alphabet and labels the sorted result. -/
namespace OperationalMatchingCompletion
open OperationalTrace (Within)
open OrdinaryInitialOptimization (EdgeId label edgeList)
open OrdinaryColors (Edge)
open OrdinaryFactorLocalInput (alphabet alphabet_spec)
open OrdinaryFactorLocalComplexity (wrap)
open OrdinaryFactorLocalWork (member)
open OrdinaryFactorEdgeListBits (edgeListBits)
open OrdinaryFactorCompletion (completeOne)
open private rangeFrom from OrdinaryRepairBitWork
open private occupied findFree paired filterEdges from OrdinaryMatchingCompletionBits
open private oneList one_list from OrdinaryLargeFactorWork
open private wrap_spec from OrdinaryFactorLocalComplexity
open OperationalMatchingPredicates (incident)

abbrev Edges (n : Nat) := List (EdgeId n)
inductive Frame (n : Nat) where
  | beginFree (old : Edges n)
  | gather (old : Edges n)
  | consCity (v : Nat)
  | moreOccupied (v : Nat) (tail : Edges n)
  | keepCity (old : Edges n) (v : Nat) (tail : List Nat)
  | morePairs (e : EdgeId n) (tail : List Nat)
  | inOld (old : Edges n) (free : List Nat) (e : EdgeId n) (tail : Edges n)
  | inPairs (old : Edges n) (free : List Nat) (e : EdgeId n) (tail : Edges n) (prev : Bool)
  | emit (e : EdgeId n) (keep : Bool)
  | order

inductive Control (n : Nat) where
  | start (old : Edges n)
  | range (start count : Nat)
  | cities (xs : List Nat)
  | free (old : Edges n) (vs : List Nat)
  | occupied (v : Nat) (es : Edges n)
  | paired (e : EdgeId n) (vs : List Nat)
  | predicate (s : OperationalMatchingPredicates.State)
  | membership (s : OperationalFactorMoves.State n)
  | alphabet (old : Edges n) (free : List Nat) (s : OperationalFactorAlphabet.State n)
  | filter (old : Edges n) (free : List Nat) (ids : Edges n)
  | flag (b : Bool)
  | edges (xs : Edges n)
  | ordering (s : OperationalMatchingEdgeOrder.State n)
  | result (es : List Edge)
  | invalid
abbrev State (n : Nat) := Control n × List (Frame n)

def step {n : Nat} : State n → State n
  | (.start old,k) => (.range 0 n,.beginFree old::k)
  | (.range _ 0,k) => (.cities [],k)
  | (.range s (v+1),k) => (.range (s+1) v,.consCity s::k)
  | (.cities xs,.consCity v::k) => (.cities (v::xs),k)
  | (.cities vs,.beginFree old::k) => (.free old vs,.gather old::k)
  | (.free _ [],k) => (.cities [],k)
  | (.free old (v::vs),k) => (.occupied v old,.keepCity old v vs::k)
  | (.occupied _ [],k) => (.flag false,k)
  | (.occupied v (e::es),k) => (.predicate (.expr (incident v e),[]),.moreOccupied v es::k)
  | (.predicate (.flag b,[]),k) => (.flag b,k)
  | (.predicate s,k) => (.predicate (OperationalMatchingPredicates.step s),k)
  | (.flag true,.moreOccupied _ _::k) => (.flag true,k)
  | (.flag false,.moreOccupied v es::k) => (.occupied v es,k)
  | (.flag true,.keepCity old _ vs::k) => (.free old vs,k)
  | (.flag false,.keepCity old v vs::k) => (.free old vs,.consCity v::k)
  | (.cities vs,.gather old::k) => (.alphabet old vs (.start,[]),k)
  | (.alphabet old vs (.done ids _,[]),k) => (.filter old vs ids,.order::k)
  | (.alphabet old vs st,k) => (.alphabet old vs (OperationalFactorAlphabet.step st),k)
  | (.filter _ _ [],k) => (.edges [],k)
  | (.filter old vs (e::es),k) => (.membership (.member e old,[]),.inOld old vs e es::k)
  | (.membership (.flag b,[]),k) => (.flag b,k)
  | (.membership st,k) => (.membership (OperationalFactorMoves.step st),k)
  | (.flag b,.inOld old vs e es::k) => (.paired e vs,.inPairs old vs e es b::k)
  | (.paired e (a::b::xs),k) =>
    (.predicate (.expr (OperationalMatchingPredicates.paired e a b),[]),.morePairs e xs::k)
  | (.paired _ _,k) => (.flag false,k)
  | (.flag true,.morePairs _ _::k) => (.flag true,k)
  | (.flag false,.morePairs e xs::k) => (.paired e xs,k)
  | (.flag b,.inPairs old vs e es prev::k) => (.filter old vs es,.emit e (prev || b)::k)
  | (.edges xs,.emit e keep::k) => (.edges (if keep then e::xs else xs),k)
  | (.edges xs,.order::k) => (.ordering (.start xs,[]),k)
  | (.ordering (.result out,[]),k) => (.result out,k)
  | (.ordering st,k) => (.ordering (OperationalMatchingEdgeOrder.step st),k)
  | (.result out,k) => (.result out,k)
  | _ => (.invalid,[])

private abbrev Run {n : Nat} (a b : Control n) (k : List (Frame n)) (c : Nat) :=
  Within step (a,k) (b,k) c
private abbrev one {n : Nat} (s : State n) := Within.single (step:=step) s

private theorem predicate_run {n : Nat} (p : OperationalMatchingPredicates.Expr) (k : List (Frame n)) :
    Run (.predicate (.expr p,[])) (.flag (OperationalMatchingPredicates.eval p).1) k
      ((OperationalMatchingPredicates.eval p).2+1) := by
  have t := Within.lift (outer:=step) (fun s => (Control.predicate s,k))
    (by intro ⟨c,fs⟩; cases c <;> cases fs <;> first | exact Or.inl rfl | exact Or.inr rfl)
    (OperationalMatchingPredicates.run p [])
  exact t.seq (one _)

private theorem member_run {n : Nat} (e : EdgeId n) (es : Edges n) (k : List (Frame n)) :
    Run (.membership (.member e es,[])) (.flag (member e es).1) k ((n+3)*(member e es).2+1) := by
  have t := Within.lift (outer:=step) (fun s => (Control.membership s,k))
    (by intro ⟨c,fs⟩; cases c <;> cases fs <;> first | exact Or.inl rfl | exact Or.inr rfl)
    (OperationalFactorMoves.member_steps e es [])
  exact t.seq (one _)

private theorem range_run {n : Nat} (s v : Nat) (k : List (Frame n)) :
    Run (.range s v) (.cities (rangeFrom s v).1) k (rangeFrom s v).2 := by
  induction v generalizing s k with
  | zero => exact one _
  | succ v ih =>
    have t := (one (.range s (v+1),k)).seq (ih (s+1) (.consCity s::k))
    apply (t.seq (one _)).mono
    simp only [rangeFrom]; omega

private theorem occupied_run {n : Nat} (v : Nat) (es : Edges n) (k : List (Frame n)) :
    Run (.occupied v es) (.flag (occupied v es).1) k (2*(occupied v es).2) := by
  induction es with
  | nil => exact (one _).mono (by decide : 1≤2*1)
  | cons e es ih =>
    let p := incident v e
    have t := (one (.occupied v (e::es),k)).seq (predicate_run p (.moreOccupied v es::k))
    cases b : (OperationalMatchingPredicates.eval p).1 with
    | true =>
      rw [b] at t
      simp only [p,incident,OperationalMatchingPredicates.eval,OperationalMatchingPredicates.Op.apply] at b
      simp only [occupied,b,if_true]
      apply (t.seq (one _)).mono
      simp only [p,incident,OperationalMatchingPredicates.eval]; omega
    | false =>
      rw [b] at t
      simp only [p,incident,OperationalMatchingPredicates.eval,OperationalMatchingPredicates.Op.apply] at b
      simp only [occupied,b,Bool.false_eq_true,if_false]
      apply ((t.seq (one _)).seq ih).mono
      simp only [p,incident,OperationalMatchingPredicates.eval]; omega

private theorem free_run {n : Nat} (old : Edges n) (vs : List Nat) (k : List (Frame n)) :
    Run (.free old vs) (.cities (findFree old vs).1) k (2*(findFree old vs).2) := by
  induction vs generalizing k with
  | nil => exact (one _).mono (by decide : 1≤2*1)
  | cons v vs ih =>
    have t := (one (.free old (v::vs),k)).seq (occupied_run v old (.keepCity old v vs::k))
    cases b : (occupied v old).1 with
    | true =>
      rw [b] at t
      simp only [findFree,b,if_true]
      exact ((t.seq (one _)).seq (ih k)).mono (by omega)
    | false =>
      rw [b] at t
      simp only [findFree,b,Bool.false_eq_true,if_false]
      have r := (t.seq (one _)).seq (ih (.consCity v::k))
      exact (r.seq (one _)).mono (by omega)

private theorem paired_run {n : Nat} (e : EdgeId n) (vs : List Nat) (k : List (Frame n)) :
    Run (.paired e vs) (.flag (paired e vs).1) k (2*(paired e vs).2) := by
  induction vs using OrdinaryColors.pairs.induct with
  | case1 a b xs ih =>
    let p := OperationalMatchingPredicates.paired e a b
    have t := (one (.paired e (a::b::xs),k)).seq (predicate_run p (.morePairs e xs::k))
    simp only [paired]
    cases test : (OperationalMatchingPredicates.eval p).1 with
    | true =>
      rw [test] at t
      simp only [p,OperationalMatchingPredicates.paired,OperationalMatchingPredicates.eval,
        OperationalMatchingPredicates.Op.apply] at test
      simp only [test,if_pos rfl,if_true]
      apply (t.seq (one _)).mono
      simp only [p,OperationalMatchingPredicates.paired,OperationalMatchingPredicates.eval, if_true]; omega
    | false =>
      rw [test] at t
      simp only [p,OperationalMatchingPredicates.paired,OperationalMatchingPredicates.eval,
        OperationalMatchingPredicates.Op.apply] at test
      rw [test]; simp only [Bool.false_eq_true,if_false]
      apply ((t.seq (one _)).seq ih).mono
      simp only [p,OperationalMatchingPredicates.paired,OperationalMatchingPredicates.eval, if_true]; omega
  | case2 xs h =>
    cases xs with
    | nil => exact (one _).mono (by decide : 1≤2*2)
    | cons x xs =>
      cases xs with
      | nil => exact (one _).mono (by decide : 1≤2*2)
      | cons y ys => exact False.elim (h x y ys rfl)

private theorem filter_run {n : Nat} (old : Edges n) (vs : List Nat) (ids : Edges n) (k : List (Frame n)) :
    Run (.filter old vs ids) (.edges (filterEdges old vs ids).1) k ((n+3)*(filterEdges old vs ids).2) := by
  induction ids generalizing k with
  | nil => exact (one _).mono (by simp [filterEdges])
  | cons e es ih =>
    let a := (member e old).1
    let b := (paired e vs).1
    have t := (one (.filter old vs (e::es),k)).seq (member_run e old (.inOld old vs e es::k))
    have sa : step (.flag a,.inOld old vs e es::k) = (.paired e vs,.inPairs old vs e es a::k) := by
      cases a <;> rfl
    have sb : step (.flag b,.inPairs old vs e es a::k) = (.filter old vs es,.emit e (a || b)::k) := by
      cases b <;> rfl
    have r := (t.seq (Within.one sa)).seq (paired_run e vs (.inPairs old vs e es a::k))
    have z := (r.seq (Within.one sb)).seq (ih (.emit e (a || b)::k))
    apply (z.seq (one _)).mono
    have m := Nat.le_mul_of_pos_right (member e old).2 (by omega : 0<2*n+2)
    have m' := Nat.mul_le_mul_left (n+3) m
    have b' := Nat.mul_le_mul_right (paired e vs).2 (by omega : 2≤n+3)
    simp only [filterEdges,Nat.mul_add] at m' ⊢
    omega

private theorem setup_run {n : Nat} (old : Edges n) (free : List Nat) (k : List (Frame n)) :
    Run (.alphabet old free (.start,[])) (.alphabet old free
      (.done (alphabet n).1 (none::(wrap (alphabet n).1).1),[])) k
        ((n+3)*((alphabet n).2+(wrap (alphabet n).1).2+2)) := by
  apply Within.lift (fun s => (Control.alphabet old free s,k)) _ (OperationalFactorAlphabet.setup n)
  intro ⟨c,fs⟩
  cases c <;> cases fs <;> first | exact Or.inl rfl | exact Or.inr rfl

private theorem ordered_run {n : Nat} (ids : Edges n) (k : List (Frame n)) :
    Run (.ordering (.start ids,[])) (.result (edgeListBits ids).1) k (2*(edgeListBits ids).2+1) := by
  have t := Within.lift (outer:=step) (fun s => (Control.ordering s,k))
    (by intro ⟨c,fs⟩; cases c <;> cases fs <;> first | exact Or.inl rfl | exact Or.inr rfl)
    (OperationalMatchingEdgeOrder.run ids)
  exact t.seq (one _)

/-- The trace agrees with both existing stages, including their list order. -/
theorem stages {n : Nat} (old : Edges n) :
    Run (.start old) (.result (edgeListBits (oneList old).1).1) []
      ((n+3)*((oneList old).2+(wrap (alphabet n).1).2+20)+2*(edgeListBits (oneList old).1).2+20) := by
  let vs := rangeFrom 0 n
  let free := findFree old vs.1
  let ids := alphabet n
  let kept := filterEdges old free.1 ids.1
  have p := (one (.start old,[])).seq (range_run 0 n [.beginFree old])
  have q := (p.seq (one (.cities vs.1,[.beginFree old]))).seq (free_run old vs.1 [.gather old])
  have r := (q.seq (one (.cities free.1,[.gather old]))).seq (setup_run old free.1 [])
  have f := (r.seq (one (.alphabet old free.1 (.done ids.1 (none::(wrap ids.1).1),[]),[]))).seq
    (filter_run old free.1 ids.1 [.order])
  apply ((f.seq (one (.edges kept.1,[.order]))).seq (ordered_run kept.1 [])).mono
  change 1 + vs.2 + 1 + 2*free.2 + 1 + (n+3)*(ids.2+(wrap ids.1).2+2) + 1 +
    (n+3)*kept.2 + 1 + (2*(edgeListBits kept.1).2+1) ≤
    (n+3)*((vs.2+free.2+ids.2*(2*n+2)+kept.2+5)+(wrap ids.1).2+20) +
      2*(edgeListBits kept.1).2+20
  have rv := Nat.le_mul_of_pos_left vs.2 (by omega : 0<n+3)
  have rf := Nat.mul_le_mul_right free.2 (by omega : 2≤n+3)
  have ra := Nat.mul_le_mul_left (n+3) (Nat.le_mul_of_pos_right ids.2 (by omega : 0<2*n+2))
  simp only [Nat.mul_add] at ra ⊢
  omega

def budget (n : Nat) :=
  (n+3)*(OrdinaryMatchingCompletionBits.budget n + 5*n^2 + 21) +
    2*OrdinaryFactorEdgeListBits.budget n+20

/-- This conclusion names the same sorted endpoint pairs as the factor
construction. Distinctness holds for the selected state of the search. -/
theorem complete {n : Nat} (old : Edges n) (distinct : old.Nodup) :
    Run (.start old) (.result (edgeList (completeOne old.toFinset))) [] (budget n) := by
  obtain ⟨nd,eq,cap⟩ := one_list old distinct
  obtain ⟨lab,cost⟩ := OrdinaryFactorEdgeListBits.edge_list (oneList old).1 nd
  have tr := stages old
  rw [lab,eq] at tr
  apply tr.mono
  rw [wrap_spec]
  have len := (alphabet_spec n).2.2.1
  have w := Nat.mul_le_mul_left 5 len
  have sum : (oneList old).2 + (5*(alphabet n).1.length+1) + 20 ≤
      OrdinaryMatchingCompletionBits.budget n+5*n^2+21 := by omega
  unfold budget
  exact Nat.add_le_add_right (Nat.add_le_add (Nat.mul_le_mul_left (n+3) sum)
    (Nat.mul_le_mul_left 2 cost)) _

theorem bounded : Differential751Polynomial.Bounded (fun n _ => budget n) := by
  dsimp only [budget,OrdinaryMatchingCompletionBits.budget,OrdinaryFactorEdgeListBits.budget]
  checked_poly

end OperationalMatchingCompletion
#print axioms OperationalMatchingCompletion.stages
#print axioms OperationalMatchingCompletion.complete
#print axioms OperationalMatchingCompletion.bounded
