import OperationalFactorAlphabet
import OperationalFactorTrial
import OperationalFactorTest
import OrdinaryLargeFactorPolynomial

/-! Complete operational local improvement search for an already materialized
rounded edge-price table. Every stage, including the candidate test, is a
specific first-order transition system. No oracle or time premise is passed
to the runner. The price bound is used solely to state its running time. -/
namespace OperationalFactorSolve
open OperationalTrace (Within)
open OrdinaryInitialOptimization (EdgeId)
open OrdinaryRoundedTableWork (Table getUnary)
open OrdinaryFactorLocalComplexity (solve wrap)
open OrdinaryFactorLocalInput (alphabet)
open OrdinaryFactorLocalWork (tally tally_spec)
abbrev Factor (n : Nat) := OrdinaryFactorLocalSolver.State n
abbrev Edges (n : Nat) := List (EdgeId n)

inductive State {n : Nat} (cap : Nat) (ts : Table n) where
  | alphabet (s : OperationalFactorAlphabet.State n)
  | fuel (ids : Edges n) (opts : List (Option (EdgeId n))) (s : OperationalFactorScoring.State n)
  | search (ids : Edges n) (opts : List (Option (EdgeId n)))
      (s : OperationalFactorTrial.State (OperationalFactorTest.leaf n cap ts ids))
  | done (result : Factor n)

def step {n : Nat} (q cap : Nat) (ts : Table n) : State cap ts → State cap ts
  | .alphabet (.done ids opts,[]) => .fuel ids opts (OperationalFactorScoring.start ts ids)
  | .alphabet s => .alphabet (OperationalFactorAlphabet.step s)
  | .fuel ids opts (.number price) => .search ids opts (.improve price ([],0),[])
  | .fuel ids opts s => .fuel ids opts (OperationalFactorScoring.step s)
  | .search _ _ (.done found,[]) => .done found
  | .search ids opts s => .search ids opts (OperationalFactorTrial.step q opts (OperationalFactorTest.leaf n cap ts ids) s)
  | .done z => .done z

def initial {n : Nat} (cap : Nat) (ts : Table n) : State cap ts := .alphabet (.start,[])

/-- Padding over the source's counted operations. Each term covers,
respectively, alphabet generation, reading and summing prices, or searching.
All four arguments have polynomial bounds at the production call. -/
def rate (n t m W : Nat) : Nat :=
  (n+3) + (t*(8*n+11)+W+12) + (OperationalFactorTest.rate n t m W+4) + 10

private theorem combine (n D R m a b run : Nat) :
    (n+3)*(a+b+2)+1+(m*D+5)+1+((R+2)+2)*run+1 ≤
       ((n+3)+D+(R+4)+10)*(a+b+(5*m+1)+run+6) := by
  let factor := (n+3)+D+(R+4)+10
  have ab := Nat.mul_le_mul_right (a+b+2) (by dsimp [factor]; omega : n+3≤factor)
  have prices := Nat.mul_le_mul_right m (by dsimp [factor]; omega : D≤factor)
  have work := Nat.mul_le_mul_right run (by dsimp [factor]; omega : R+2+2≤factor)
  have rest : 8 ≤ factor*5 := by dsimp [factor]; omega
  change _ ≤ factor*(a+b+(5*m+1)+run+6)
  rw [Nat.mul_comm m D]
  have fuel := Nat.mul_le_mul_left factor (by omega : m ≤ 5*m+1)
  simp only [Nat.mul_add] at ab fuel ⊢
  omega

theorem solve_steps {n : Nat} (q cap : Nat) (ts : Table n) (W : Nat)
    (bound : ∀ e,(getUnary ts e).1 ≤ W) :
    let w := fun e => (getUnary ts e).1
    let out := solve q cap w
    Within (step q cap ts) (initial cap ts) (.done out.1)
      (rate n ts.length (alphabet n).1.length W * out.2) := by
  let w := fun e => (getUnary ts e).1
  let ids := (alphabet n).1
  let opts := none::(wrap ids).1
  let F := (ids.map w).sum
  let D := ts.length*(8*n+11)+W+12
  let R := OperationalFactorTest.rate n ts.length ids.length W
  let dev := OperationalFactorTest.leaf n cap ts ids
  let localRun := OrdinaryFactorLocalSolver.run q cap w ids opts F ([],0)
  have setup := Within.lift (outer := step q cap ts) State.alphabet (by
    rintro ⟨ctl,stack⟩
    cases ctl <;> cases stack <;> first | exact Or.inl rfl | exact Or.inr rfl)
    (OperationalFactorAlphabet.setup n)
  have counted := Within.lift (outer := step q cap ts) (State.fuel ids opts)
    (by intro s; cases s <;> first | exact Or.inl rfl | exact Or.inr rfl)
    (OperationalFactorScoring.score_steps ts ids W bound)
  have search := OperationalFactorTrial.solver_run q cap w ids opts dev (R+2) (by omega)
    (OperationalFactorTest.call cap ts ids W bound) F ([],0) []
  have searched := Within.lift (outer := step q cap ts) (State.search ids opts) (by
    rintro ⟨ctl,stack⟩
    cases ctl <;> cases stack <;> first | exact Or.inl rfl | exact Or.inr rfl) search
  have a := (setup.seq (Within.single _)).seq counted
  have b := (a.seq (Within.single _)).seq searched
  have z := b.seq (Within.single _)
  have eqfuel : tally w 5 ids = (F,5*ids.length+1) := tally_spec ..
  unfold solve
  change Within (step q cap ts) (initial cap ts) (State.done (OrdinaryFactorLocalSolver.run q cap w ids opts (tally w 5 ids).1 ([],0)).1)
    (rate n ts.length ids.length W * ((alphabet n).2+(wrap ids).2+(tally w 5 ids).2+
      (OrdinaryFactorLocalSolver.run q cap w ids opts (tally w 5 ids).1 ([],0)).2+6))
  rw [eqfuel]
  apply z.mono
  exact combine n D R ids.length (alphabet n).2 (wrap ids).2 localRun.2

open OrdinaryMatchingRounding (precision)
open OrdinaryFallbackLocal (radius)
open OrdinaryFactorLocalComplexity (wordBudget)

/-- A uniform time bound for the fixed production radius, independent of the
matrix contents and the capacity. The materialized table has at most n² rows
and its prices are bounded by the production rounding precision. -/
def budget (n : Nat) := rate n (n^2) (n^2) (precision n) * wordBudget n radius (precision n)

theorem production_steps {n : Nat} (cap : Nat) (ts : Table n)
    (size : ts.length≤n^2) (bound : ∀ e,(getUnary ts e).1≤precision n) :
    Within (step radius cap ts) (initial cap ts)
      (.done (solve radius cap (fun e => (getUnary ts e).1)).1) (budget n) := by
  have m := (OrdinaryFactorLocalInput.alphabet_spec n).2.2.1
  have rateBound : rate n ts.length (alphabet n).1.length (precision n) ≤
      rate n (n^2) (n^2) (precision n) := by
    unfold rate OperationalFactorTest.rate OperationalFactorDegrees.perVertex
    gcongr
  have cost := (OrdinaryFactorLocalComplexity.solve_spec radius cap _ _ bound).2.2
  exact (solve_steps radius cap ts (precision n) bound).mono (Nat.mul_le_mul rateBound cost)

set_option maxHeartbeats 1500000 in
theorem polynomial : Differential751Polynomial.Bounded (fun n _ => budget n) := by
  apply Differential751Polynomial.multiply _ OrdinaryLargeFactorPolynomial.search_words
  dsimp only [rate,OperationalFactorTest.rate,OperationalFactorDegrees.perVertex,precision]
  checked_poly

end OperationalFactorSolve
#print axioms OperationalFactorSolve.solve_steps
#print axioms OperationalFactorSolve.production_steps
#print axioms OperationalFactorSolve.polynomial
