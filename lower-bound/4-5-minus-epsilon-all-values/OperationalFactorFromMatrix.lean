import OperationalFactorPrices
import OperationalFactorSolve
import OrdinaryLargeFactorPolynomial

/-! The selected partial factor from the actual signed binary matrix used
by the large ordinary solver. This includes rounding, generation of the
complete edge alphabet, calculation of the search fuel and every candidate
of every local improvement. Factor completion is a subsequent stage. -/
namespace OperationalFactorFromMatrix
open OperationalTrace (Within)
open OrdinaryTourBitWork (Matrix Fits)
open OrdinaryInitialOptimization (EdgeId)
open OrdinaryRoundedTableWork (Table prepare prepareBudget getUnary)
open OrdinaryFactorLocalComplexity (solve wordBudget)
open OrdinaryFactorLocalInput (alphabet)
open OrdinaryMatchingRounding (precision)
open OrdinaryFallbackLocal (radius)
open private rounded_bound from OrdinaryFallbackLocal

inductive State (n cap : Nat) where
  | countCities (remaining total : Nat)
  | countUnit (cities units total : Nat)
  | preparing (precision : Nat) (s : OperationalFactorPrices.State n)
  | searching (ts : Table n) (s : OperationalFactorSolve.State cap ts)
  | done (result : OrdinaryFactorLocalSolver.State n)

def initial (n cap : Nat) : State n cap := .countCities n 0
def step {n cap : Nat} (q : Nat) (m : Matrix) : State n cap → State n cap
  | .countCities 0 p => .preparing p (OperationalFactorPrices.start n)
  | .countCities (k+1) p => .countUnit k 1000000 p
  | .countUnit k 0 p => .countCities k p
  | .countUnit k (a+1) p => .countUnit k a (p+1)
  | .preparing _ (.done ts) => .searching ts (OperationalFactorSolve.initial cap ts)
  | .preparing p s => .preparing p (OperationalFactorPrices.step p m s)
  | .searching _ (.done y) => .done y
  | .searching ts s => .searching ts (OperationalFactorSolve.step q cap ts s)
  | .done y => .done y

/-- Materializing the unary precision once uses one tick per successor
and two control transitions per city. -/
private theorem units {n cap : Nat} (q : Nat) (m : Matrix) (k a p : Nat) :
    Within (step (n:=n) (cap:=cap) q m) (.countUnit k a p) (.countCities k (p+a)) (a+1) := by
  induction a generalizing p with
  | zero => exact Within.single _
  | succ a ih =>
    have t := (Within.single (step:=step (n:=n) (cap:=cap) q m) (.countUnit k (a+1) p)).seq (ih (p+1))
    simpa only [Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using t

private theorem countPrecision {n cap : Nat} (q : Nat) (m : Matrix) (k p : Nat) :
    Within (step (n:=n) (cap:=cap) q m) (.countCities k p)
      (.preparing (p+1000000*k) (OperationalFactorPrices.start n)) (k*1000002+1) := by
  induction k generalizing p with
  | zero => exact Within.single _
  | succ k ih =>
    have t := ((Within.single (step:=step (n:=n) (cap:=cap) q m) (.countCities (k+1) p)).seq
      (units (n:=n) (cap:=cap) q m k 1000000 p)).seq (ih (p+1000000))
    have total : p+1000000*(k+1)=p+1000000+1000000*k := by rw [Nat.mul_succ 1000000 k]; omega
    rw [total]
    exact t.mono (by rw [Nat.succ_mul k 1000002]; omega)

def selected (n q cap : Nat) (m : Matrix) :=
  let ts := (prepare n (precision n) m).1
  (solve q cap (fun e => (getUnary ts e).1)).1

def budget (n q B : Nat) :=
  OperationalFactorPrices.rate n * prepareBudget n (precision n) B +
    OperationalFactorSolve.rate n (n^2) (n^2) (precision n) * wordBudget n q (precision n) + n*1000002+3

theorem from_matrix (n q cap B : Nat) (m : Matrix) (fit : Fits m n B) :
    Within (step q m) (initial n cap) (.done (selected n q cap m)) (budget n q B) := by
  let prep := prepare n (precision n) m
  let ts := prep.1
  let w := fun e => (getUnary ts e).1
  let out := solve q cap w
  have source := OrdinaryRoundedTableWork.prepared n B m fit
  have ready := OrdinaryRoundedTableWork.prepare_spec n (precision n) B m fit
  have weights (e : EdgeId n) : w e ≤ precision n := by
    change (getUnary ts e).1 ≤ _
    rw [(OrdinaryRoundedTableWork.getUnary_spec ts e).1,(source.1 e).1]
    exact rounded_bound _ _
  have init := countPrecision (n:=n) (cap:=cap) q m n 0
  simp only [Nat.zero_add] at init
  have input := Within.lift (outer:=step (cap:=cap) q m) (State.preparing (precision n))
    (fun s => by cases s <;> first | exact Or.inr rfl | exact Or.inl rfl)
    (OperationalFactorPrices.prepare_steps n (precision n) m)
  have search := Within.lift (outer:=step (cap:=cap) q m) (State.searching ts)
    (fun s => by cases s <;> first | exact Or.inr rfl | exact Or.inl rfl)
    (OperationalFactorSolve.solve_steps q cap ts (precision n) weights)
  have total := (((init.seq input).seq (Within.single (step:=step (cap:=cap) q m) (.preparing (precision n) (.done ts)))).seq search).seq
    (Within.single (step:=step (cap:=cap) q m) (.searching ts (.done out.1)))
  have count := (OrdinaryFactorLocalComplexity.solve_spec q cap w (precision n) weights).2.2
  have left := Nat.mul_le_mul_left (OperationalFactorPrices.rate n) source.2
  have ids := (OrdinaryFactorLocalInput.alphabet_spec n).2.2.1
  have len : ts.length ≤ n^2 := ready.2.1
  have factor : OperationalFactorSolve.rate n ts.length (alphabet n).1.length (precision n) ≤
      OperationalFactorSolve.rate n (n^2) (n^2) (precision n) := by
    unfold OperationalFactorSolve.rate OperationalFactorTest.rate OperationalFactorDegrees.perVertex
    gcongr
  have right := Nat.mul_le_mul factor count
  apply total.mono
  change n*1000002+1+OperationalFactorPrices.rate n * prep.2 + 1 +
    OperationalFactorSolve.rate n ts.length (alphabet n).1.length (precision n)*out.2 + 1 ≤ _
  dsimp only [budget]
  change OperationalFactorPrices.rate n * prep.2 ≤ _ at left
  change OperationalFactorSolve.rate n ts.length (alphabet n).1.length (precision n)*out.2 ≤ _ at right
  omega

open Differential751Polynomial in
theorem bounded : Bounded (fun n B => budget n radius B) := by
  have pre : Bounded (fun n _ => OperationalFactorPrices.rate n) := by
    dsimp only [OperationalFactorPrices.rate]; checked_poly
  have search : Bounded (fun n _ => OperationalFactorSolve.rate n (n^2) (n^2) (precision n)) := by
    dsimp only [OperationalFactorSolve.rate,OperationalFactorTest.rate,OperationalFactorDegrees.perVertex,precision]
    checked_poly
  exact add (add (add (multiply pre OrdinaryLargeFactorPolynomial.rounding)
    (multiply search OrdinaryLargeFactorPolynomial.search_words)) (multiply firstVar (constant 1000002))) (constant 3)

theorem polynomial : ∃ A k : Nat, ∀ n cap B (m : Matrix), Fits m n B →
    Within (step radius m) (initial n cap) (.done (selected n radius cap m)) (A*(n+B+1)^k) := by
  obtain ⟨A,k,bound⟩ := bounded
  exact ⟨A,k,fun n cap B m h => (from_matrix n radius cap B m h).mono (bound n B)⟩

end OperationalFactorFromMatrix
#print axioms OperationalFactorFromMatrix.from_matrix
#print axioms OperationalFactorFromMatrix.polynomial
