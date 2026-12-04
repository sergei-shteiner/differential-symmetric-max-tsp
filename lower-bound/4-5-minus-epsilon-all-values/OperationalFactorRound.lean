import OperationalTourWinner
import OrdinaryRoundedTableWork

/-! Bit-serial rounding for the local factor solver. The quotient visits
at most P candidate multiples and returns the same integer as the source
on every signed-word input, including a zero or negative divisor. -/
namespace OperationalFactorRound
open OperationalTrace (Within)
open CenterBitDistances (Number plus lessEq zero)
open OrdinaryRoundedTableWork (scale quotient round)

inductive Frame where
  | more (x : Number)
  | check (d target : Number) (fuel : Nat)
  | advance (d target acc : Number) (fuel : Nat)
  | unit
  | divisor (p : Nat) (d x : Number)
  | scaled (p : Nat) (d : Number)
inductive Control where
  | round (p : Nat) (d x : Number)
  | scale (x : Number) (p : Nat)
  | quotient (d target : Number) (fuel : Nat) (acc : Number)
  | basic (s : OperationalTourWinner.State)
  | number (v : Number)
  | integer (q : Nat)
  | flag (b : Bool)
  | invalid
abbrev State := Control × List Frame

def step : State → State
  | (.round p d x,k) => (.basic (.less d zero,[]),.divisor p d x :: k)
  | (.flag b,.divisor p d x :: k) => if b then (.integer 0,k) else (.scale x p,.scaled p d :: k)
  | (.scale _ 0,k) => (.number zero,k)
  | (.scale x (p+1),k) => (.scale x p,.more x :: k)
  | (.number t,.more x :: k) => (.basic (.sum t x,[]),k)
  | (.number t,.scaled p d :: k) => (.quotient d t p zero,k)
  | (.quotient _ _ 0 _,k) => (.integer 0,k)
  | (.quotient d t (f+1) acc,k) => (.basic (.sum acc d,[]),.check d t f :: k)
  | (.number v,.check d t f :: k) => (.basic (.less v t,[]),.advance d t v f :: k)
  | (.flag b,.advance d t v f :: k) => if b then (.quotient d t f v,.unit :: k) else (.integer 0,k)
  | (.integer q,.unit :: k) => (.integer (q+1),k)
  | (.basic (.num v,[]),k) => (.number v,k)
  | (.basic (.flag b,[]),k) => (.flag b,k)
  | (.basic sub,k) => (.basic (OperationalTourWinner.step sub),k)
  | (.integer q,[]) => (.integer q,[])
  | _ => (.invalid,[])

private abbrev Run (a b : Control) (k : List Frame) (u : Nat) := Within step (a,k) (b,k) u
private abbrev next (s : State) := Within.single (step:=step) s
private theorem push (s : State) {b : State} {u : Nat} (h : Within step (step s) b u) :
    Within step s b (u+1) := Within.enter h

private theorem basic {a b : OperationalTourWinner.State} {u : Nat} (k : List Frame)
    (trace : Within OperationalTourWinner.step a b u) : Run (.basic a) (.basic b) k u :=
  Within.lift (fun t => (Control.basic t,k)) (fun ⟨s,l⟩ => by
    cases s <;> try exact Or.inl rfl
    all_goals cases l <;> try exact Or.inl rfl
    all_goals first | exact Or.inr rfl | next b => cases b <;> exact Or.inr rfl) trace

private theorem sum (a b : Number) (k : List Frame) :
    Run (.basic (.sum a b,[])) (.number (plus a b).1) k (3*(plus a b).2+1) :=
  (basic k (OperationalTourWinner.sum_steps a b [])).seq (next _)

private theorem test (a b : Number) (k : List Frame) :
    Run (.basic (.less a b,[])) (.flag (lessEq a b).1) k (3*(lessEq a b).2+1) :=
  (basic k (OperationalTourWinner.less_steps a b [])).seq (next _)

private theorem scaled (x : Number) (p : Nat) (k : List Frame) :
    Run (.scale x p) (.number (scale x p).1) k (4*(scale x p).2) := by
  induction p generalizing k with
  | zero => exact (next _).mono (by change 1≤4; decide)
  | succ p ih =>
    have t := push (.scale x (p+1),k) (ih (.more x :: k))
    apply (t.seq (push (.number (scale x p).1,.more x :: k) (sum _ x k))).mono
    simp only [scale]; omega

private theorem quotient_steps (d target : Number) (fuel : Nat) (acc : Number) (k : List Frame) :
    Run (.quotient d target fuel acc) (.integer (quotient d target fuel acc).1) k
      (4*(quotient d target fuel acc).2) := by
  induction fuel generalizing acc k with
  | zero => exact (next _).mono (by change 1≤4; decide)
  | succ fuel ih =>
    let v := (plus acc d).1
    have q := push (.quotient d target (fuel+1) acc,k) (sum acc d (.check d target fuel :: k))
    have c := q.seq (push (.number v,.check d target fuel :: k) (test v target (.advance d target v fuel :: k)))
    cases h : (lessEq v target).1 with
    | false =>
      rw [h] at c
      simp only [quotient,show (plus acc d).1=v from rfl,h,Bool.false_eq_true,if_false]
      apply (c.seq (next _)).mono; omega
    | true =>
      rw [h] at c
      have tail := push (.flag true,.advance d target v fuel :: k) (ih v (.unit::k))
      simp only [quotient,show (plus acc d).1=v from rfl,h,if_true]
      apply ((c.seq tail).seq (next _)).mono; omega

theorem round_steps (p : Nat) (d x : Number) (k : List Frame) :
    Run (.round p d x) (.integer (round p d x).1) k (5*(round p d x).2) := by
  have check := push (.round p d x,k) (test d zero (.divisor p d x :: k))
  cases h : (lessEq d zero).1 with
  | true =>
    rw [h] at check
    simp only [OrdinaryRoundedTableWork.round,h,if_true]
    apply (check.seq (next _)).mono; omega
  | false =>
    rw [h] at check
    have v := push (.flag false,.divisor p d x :: k) (scaled x p (.scaled p d :: k))
    have q := push (.number (scale x p).1,.scaled p d :: k) (quotient_steps d (scale x p).1 p zero k)
    simp only [OrdinaryRoundedTableWork.round,h,Bool.false_eq_true,if_false]
    apply ((check.seq v).seq q).mono; omega

end OperationalFactorRound
#print axioms OperationalFactorRound.round_steps
