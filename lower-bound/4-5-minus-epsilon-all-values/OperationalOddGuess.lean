import OperationalOddExpand
import OperationalOddCatalog
import OperationalMatrixReads
import OrdinaryLargeParity

/-! A concrete guessed triple constructs its contracted matrix, calls the
supplied even machine on that matrix, and expands the actual returned tour.
Its only time premise refers to the single even call made on that input. -/
namespace OperationalOddGuess
open OperationalTrace (Within)
open Operational751Dispatch (Leaf Port)
open OrdinaryTourBitWork (Matrix)
open OrdinaryFiniteMatrix (contract)
open TourAlgorithm (Tour)
open Differential751Program (Backend)
open OrdinaryParityBitWork (expand)
open private oneGuess from OrdinaryParityBitWork
abbrev Even (n : Nat) := Leaf Matrix (Tour (List.range n))
inductive State (E : Even n) (m : Matrix) where
  | grid (h l r : Nat) (s : OperationalGridBuild.State (OperationalMatrixReads.leaf (.contract m n h l r)))
  | evenRun (h : Nat) (s : E.Frame)
  | expand (s : OperationalOddExpand.State)
  | done (xs : List Nat)

def start {n} (E : Even n) (m : Matrix) (h l r : Nat) : State E m := .grid h l r (.rows n 0 n,[])
def step {n} (E : Even n) (m : Matrix) : State E m → State E m
  | .grid h _ _ (.matrix g,[]) => .evenRun h (.start g)
  | .grid h l r s => .grid h l r (OperationalGridBuild.step (OperationalMatrixReads.leaf (.contract m n h l r)) s)
  | .evenRun h (.returned tour) => .expand (OperationalOddExpand.start m n h tour.val)
  | .evenRun h s => .evenRun h (E.step s)
  | .expand (.result xs,[]) => .done xs
  | .expand s => .expand (OperationalOddExpand.step s)
  | .done xs => .done xs

def leaf {n} (E : Even n) (m : Matrix) : OperationalOddCatalog.Guesser where
  Memory := State E m
  instruction
    | .inl (h,l,r) => .inl (start E m h l r)
    | .inr (.done xs) => .inr xs
    | .inr s => .inl (step E m s)

theorem call {n : Nat} (E : Even n) (f : Backend) (m : Matrix) (h l r T : Nat)
    (ok : E.Call (contract m n h l r).1 (f n (contract m n h l r).1).1 T) :
    let trial := OrdinaryLargeParity.trial f m n
    (leaf E m).Call (h,l,r) (OperationalOddCatalog.expandVal m n trial h l r)
      ((T+12)*(oneGuess m n trial h l r).2) := by
  let grid := contract m n h l r
  let z := f n grid.1
  let opened := expand m n h z.1.val
  have g := Within.lift (outer:=step E m) (State.grid h l r) (by
    rintro ⟨c,k⟩; cases c <;> cases k <;> first | exact Or.inl rfl | exact Or.inr rfl)
    (OperationalMatrixReads.contracted_grid m n h l r)
  have t := Within.lift (outer:=step E m) (State.evenRun h)
    (by intro s; cases s <;> first | exact Or.inl rfl | exact Or.inr rfl) ok
  have e := Within.lift (outer:=step E m) State.expand (by
    rintro ⟨c,k⟩; cases c <;> cases k <;> first | exact Or.inl rfl | exact Or.inr rfl)
    (OperationalOddExpand.run m n h z.1.val)
  have joined := ((((g.seq (Within.single _)).seq t).seq (Within.single _)).seq e).seq (Within.single _)
  have v := Within.lift (outer:=(leaf E m).step) Port.work (by
    intro s; cases s <;> first | exact Or.inl rfl | exact Or.inr rfl) joined
  have ret := ((Within.single (step:=(leaf E m).step) (.start (h,l,r))).seq v).seq (Within.single _)
  apply ret.mono
  change 1 + (7*grid.2+1+T+1+8*opened.2+1)+1 ≤ (T+12)*(grid.2+z.2+2+opened.2+1)
  simp only [Nat.add_mul,Nat.mul_add]; omega
end OperationalOddGuess
#print axioms OperationalOddGuess.call
