import OperationalInputSplit
import OperationalBitsClearRows
import OperationalInputMatrix

/-! Complete operational rational-input preparation. The three phases
split the keyed input, clear denominators, and tabulate the dense matrix.
Each phase exposes its nested machine steps. -/
namespace OperationalBitsPrepare
open OperationalTrace (Within)
open OrdinaryRationalExactWork (Input Key Represents prepare payload prepareBudget)
open RationalInput (Instance)
open OrdinaryTourBitWork (Matrix)
open private matrix split_spec from OrdinaryRationalExactWork

inductive State (n : Nat) where
  | splitting (sub : OperationalInputSplit.State n)
  | clearing (keys : List (Key n)) (sub : OperationalBitsClearRows.State)
  | table (sub : OperationalInputMatrix.State n)
  | done (m : Matrix)

def start {n : Nat} (data : Input n) : State n := .splitting (.read data [])

def step {n : Nat} : State n → State n
  | .splitting (.emit [] ks fs) => .clearing ks (OperationalBitsClearRows.start [] fs)
  | .splitting sub => .splitting (OperationalInputSplit.tick sub)
  | .clearing ks (.done vs) => .table (OperationalInputMatrix.start ks vs)
  | .clearing ks sub => .clearing ks (OperationalBitsClearRows.step sub)
  | .table (.finished m) => .done m
  | .table sub => .table (OperationalInputMatrix.step sub)
  | .done m => .done m

theorem prepare_steps {n : Nat} (data : Input n) :
    Within step (start data) (.done (prepare data).1) (5*(prepare data).2) := by
  let ks := data.map Prod.fst
  let fs := data.map Prod.snd
  let vs := (RationalBitPreparation.clearRows [] fs).1
  have split := Within.lift (outer := step) (State.splitting (n := n))
    (fun s => by
      cases s <;> try exact Or.inl rfl
      case emit remaining keys values =>
        cases remaining <;> first | exact Or.inl rfl | exact Or.inr rfl)
    (OperationalInputSplit.within_production data)
  simp only [split_spec] at split
  have clearing := Within.lift (outer := step) (State.clearing ks)
    (fun s => by cases s <;> first | exact Or.inl rfl | exact Or.inr rfl)
    (OperationalBitsClearRows.trace [] fs)
  have table := Within.lift (outer := step) (State.table (n := n))
    (fun s => by cases s <;> first | exact Or.inl rfl | exact Or.inr rfl)
    (OperationalInputMatrix.matrix_steps ks vs)
  have rows := ((split.seq (Within.single (step := step) (.splitting (.emit [] ks fs)))).seq clearing).seq
    (Within.single (step := step) (.clearing ks (.done vs)))
  have out := (rows.seq table).seq
    (Within.single (step := step) (.table (.finished (matrix ks vs).1)))
  simp only [prepare,split_spec]
  apply out.mono
  dsimp only [ks,vs,fs]
  omega

theorem polynomial {n : Nat} (data : Input n) (w : Instance n) (valid : Represents data w) :
    Within step (start data) (.done (prepare data).1) (5*prepareBudget (payload data)) :=
  (prepare_steps data).mono (Nat.mul_le_mul_left 5 (OrdinaryRationalExactWork.prepare_spec data w valid).2.2)

end OperationalBitsPrepare
#print axioms OperationalBitsPrepare.prepare_steps
#print axioms OperationalBitsPrepare.polynomial
