import OperationalOddGuess
import OperationalCheckedTour
import Differential751Verified

/-! Lift a concrete even machine through the full parity program. The only
parameter is its even submachine. Odd-order inputs construct each contracted
matrix, expand its tour, score the catalog, and check the returned tour. -/
namespace OperationalOddParity
open OperationalTrace (Within)
open Operational751Dispatch (Leaf Port)
open OrdinaryTourBitWork (Matrix Fits weights)
open OrdinaryLargeParity (program trial)
open OrdinaryFiniteMatrix (contract check)
open OrdinaryFallbackLocal (radius)
open Differential751Program (Backend parameter)
open TourAlgorithm (Tour cutoff)
open OrdinaryParityBitWork (oddTour)
open private parity parity_spec from OrdinaryLargeParity
abbrev Family := (n : Nat) → OperationalOddGuess.Even n
inductive State (E : Family) (n : Nat) (m : Matrix) where
  | count (left : Nat) (even : Bool) | tested (even : Bool)
  | evenRun (s : (E n).Frame)
  | oddRun (s : OperationalOddCatalog.State (OperationalOddGuess.leaf (E (n-1)) m))
  | checking (s : (OperationalCheckedTour.leaf n).Frame)
  | done (tour : Tour (List.range n))

def start (E : Family) (n : Nat) (m : Matrix) : State E n m := .count n true
private def afterOdd (E : Family) (m : Matrix) : (n : Nat) → State E n m
  | 0 => .done ⟨[],.nil⟩
  | k+1 => .oddRun (OperationalOddCatalog.start (OperationalOddGuess.leaf (E k) m) k)

def step (E : Family) (n : Nat) (m : Matrix) : State E n m → State E n m
  | .count 0 b => .tested b
  | .count (k+1) b => .count k (!b)
  | .tested true => .evenRun (.start m)
  | .tested false => afterOdd E m n
  | .evenRun (.returned t) => .done t
  | .evenRun s => .evenRun ((E n).step s)
  | .oddRun (.result xs,[]) => .checking (.start xs)
  | .oddRun s => .oddRun (OperationalOddCatalog.step (OperationalOddGuess.leaf (E (n-1)) m) (n-1) m s)
  | .checking (.returned t) => .done t
  | .checking s => .checking ((OperationalCheckedTour.leaf n).step s)
  | .done t => .done t

private theorem counted (E : Family) (n : Nat) (m : Matrix) (k : Nat) (b : Bool) :
    Within (step E n m) (.count k b) (.tested (if b then (parity k).1 else !(parity k).1)) (parity k).2 := by
  induction k generalizing b with
  | zero => cases b <;> exact Within.single _
  | succ k ih =>
    have v := Within.enter (a:=State.count (k+1) b) (ih (!b))
    cases b <;> simp only [parity,Bool.not_false,Bool.not_true,if_true,Bool.false_eq_true,if_false,Bool.not_not] at * <;>
      exact v.mono (by omega)

theorem even_run (E : Family) (f : Backend) (n T : Nat) (m : Matrix) (he : n%2=0)
    (ok : (E n).Call m (f n m).1 T) :
    Within (step E n m) (start E n m) (.done (program f n m).1) ((T+12)*(program f n m).2) := by
  have p := counted E n m n true
  have yes : (parity n).1=true := (parity_spec n).1.trans (decide_eq_true he)
  simp only [if_true,yes] at p
  have t := Within.lift (outer:=step E n m) State.evenRun (by intro s; cases s <;> first | exact Or.inl rfl | exact Or.inr rfl) ok
  simp only [program,yes,if_true]
  apply (((p.seq (Within.single _)).seq t).seq (Within.single _)).mono
  simp only [Nat.add_mul,Nat.mul_add]; omega

theorem odd_run (E : Family) (f : Backend) (n T : Nat) (m : Matrix) (ho : (n+1)%2≠0)
    (ok : ∀ h<n,∀ l<n,∀ r<n, (E n).Call (contract m n h l r).1 (f n (contract m n h l r).1).1 T) :
    Within (step E (n+1) m) (start E (n+1) m) (.done (program f (n+1) m).1) ((T+12)*(program f (n+1) m).2) := by
  let odd := oddTour m n (trial f m n)
  have p := counted E (n+1) m (n+1) true
  have no : (parity (n+1)).1=false := (parity_spec (n+1)).1.trans (decide_eq_false ho)
  simp only [if_true,no] at p
  have c := OperationalOddCatalog.run (OperationalOddGuess.leaf (E n) m) n m (trial f m n) (T+12) (by omega)
    (fun h hh l lh r rh => OperationalOddGuess.call (E n) f m h l r T (ok h hh l lh r rh))
  have z := Within.lift (outer:=step E (n+1) m) State.oddRun (by
    rintro ⟨ctl,k⟩; cases ctl <;> cases k <;> first | exact Or.inl rfl | exact Or.inr rfl) c
  have t := Within.lift (outer:=step E (n+1) m) State.checking
    (by intro s; cases s <;> first | exact Or.inl rfl | exact Or.inr rfl) (OperationalCheckedTour.call (n+1) odd.1)
  have a := (p.seq (Within.single _)).seq z
  have out := ((a.seq (Within.single _)).seq t).seq (Within.single _)
  simp only [program,no,Bool.false_eq_true,if_false]
  apply out.mono
  change (parity (n+1)).2+1+(T+12)*odd.2+1+((check (n+1) odd.1).2+2)+1 ≤
    (T+12)*((parity (n+1)).2+odd.2+(check (n+1) odd.1).2+4)
  simp only [Nat.mul_add,Nat.add_mul]; omega

/-- The wrapper can also be evaluated on 0 and 1 cities. At zero its own
parity bit directs it straight to the even backend. At one the catalog is
empty and the signed winner comparison has just its base tour. -/
theorem zero (E : Family) (f : Backend) (m : Matrix) (T : Nat) (ok : (E 0).Call m (f 0 m).1 T) :
    Within (step E 0 m) (start E 0 m) (.done (program f 0 m).1) ((T+12)*(program f 0 m).2) :=
  even_run E f 0 T m (by decide) ok

theorem one (E : Family) (f : Backend) (m : Matrix) : Within (step E 1 m) (start E 1 m)
    (.done (program f 1 m).1) (12*(program f 1 m).2) :=
  odd_run E f 0 0 m (by decide) (fun _ hh => (Nat.not_lt_zero _ hh).elim)

/-- The input contract for the large even solver. At odd order all of its
calls have one fewer city, on explicitly generated bounded, symmetric and
nonnegative contracted matrices. -/
def EvenTime (E : Family) (f : Backend) (T : Nat → Nat → Nat) : Prop :=
  ∀ n, radius≤n → n%2=0 → ∀ (m : Matrix) B, Fits m n B →
    (∀ i j,weights m i j=weights m j i) → (∀i j,0≤weights m i j) →
    (E n).Call m (f n m).1 (T n B)

def leaf (E : Family) (n : Nat) : Leaf Matrix (Tour (List.range n)) where
  Memory := Σ m : Matrix, State E n m
  instruction
    | .inl m => .inl ⟨m,start E n m⟩
    | .inr ⟨_,.done t⟩ => .inr t
    | .inr ⟨m,s⟩ => .inl ⟨m,step E n m s⟩

private theorem as_call (E : Family) (n : Nat) (m : Matrix) (v : Tour (List.range n)) (work : Nat)
    (h : Within (step E n m) (start E n m) (.done v) work) : (leaf E n).Call m v (work+2) := by
  have t := Within.lift (outer:=(leaf E n).step) (fun s => Port.work ⟨m,s⟩) (by
    intro s; cases s <;> first | exact Or.inl rfl | exact Or.inr rfl) h
  exact (((Within.single (step:=(leaf E n).step) (.start m)).seq t).seq (Within.single _)).mono (by omega)

def rate (T : Nat → Nat → Nat) (n B : Nat) := T n B+T (n-1) B+12

theorem large (E : Family) (f : Backend) (T : Nat → Nat → Nat) (even : EvenTime E f T)
    (n B : Nat) (size : cutoff parameter ≤ n) (m : Matrix) (fit : Fits m n B)
    (sym : ∀ i j,weights m i j=weights m j i) (nn : ∀i j,0≤weights m i j) :
    (leaf E n).Call m (program f n m).1 (rate T n B*(program f n m).2+2) := by
  have large : radius+1≤n := (show radius+1≤cutoff parameter by
    norm_num [cutoff,TourAlgorithm.capacity,TourAlgorithm.layers,parameter]).trans size
  apply as_call
  by_cases he : n%2=0
  · apply (even_run E f n (T n B) m he (even n (by omega) he m B fit sym nn)).mono
    apply Nat.mul_le_mul_right; unfold rate; omega
  · cases n with
    | zero => exact (he rfl).elim
    | succ k =>
      apply (odd_run E f k (T k B) m he ?_).mono
      · apply Nat.mul_le_mul_right; unfold rate; simp only [Nat.add_sub_cancel]; omega
      · intro h hh l lh r rh
        obtain ⟨eq,hf,_⟩ := OrdinaryFiniteMatrix.contract_spec m k h l r B fit hh lh rh
        let w := OrdinaryParity.contracted (weights m) k h l r
        have hs := OrdinaryFiniteOracle.symmetric k w (OrdinaryParity.contracted_sym _ sym k h l r)
        have hn := OrdinaryFiniteOracle.nonnegative k w (OrdinaryParity.contracted_nn _ nn k h l r)
        exact even k (by omega) (by omega) _ B hf (eq ▸ hs) (eq ▸ hn)

def budget (T : Nat → Nat → Nat) (n B : Nat) := rate T n B * OrdinaryLargeParity.budget OrdinaryLargeEven.budget n B + 2

theorem production (E : Family) (T : Nat → Nat → Nat) (even : EvenTime E OrdinaryLargeEven.program T)
    (n B : Nat) (size : cutoff parameter ≤ n) (m : Matrix) (fit : Fits m n B)
    (sym : ∀ i j,weights m i j=weights m j i) (nn : ∀i j,0≤weights m i j) :
    (leaf E n).Call m (program OrdinaryLargeEven.program n m).1 (budget T n B) := by
  have s := large E _ T even n B size m fit sym nn
  have z := (OrdinaryLargeParity.correct _ _ OrdinaryLargeEven.correct n size m B fit sym nn).2
  exact s.mono (Nat.add_le_add_right (Nat.mul_le_mul_left (rate T n B) z) _)

open Differential751Polynomial in
theorem polynomial (T : Nat → Nat → Nat) (bound : Bounded T) : Bounded (budget T) := by
  have prev : Bounded (fun n _ => n-1) := subtract (fun _ _ => 1) firstVar
  have R := add (add bound (compose bound prev secondVar)) (constant 12)
  exact add (multiply R Differential751Verified.ordinary_bounded) (constant 2)
end OperationalOddParity
#print axioms OperationalOddParity.one
#print axioms OperationalOddParity.large
#print axioms OperationalOddParity.production
#print axioms OperationalOddParity.polynomial
