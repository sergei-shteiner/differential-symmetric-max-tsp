import OperationalCenterProgram
import OperationalCenterChart

/-! Run rational centering directly on the encoded city-pair list. The
quality theorem takes the potential projection; the machine producing it
computes the entire pair, including the mass table. -/
namespace OperationalRationalCenter
open Operational751Dispatch (Leaf Port)
open OperationalTrace (Within)
open OrdinaryRationalExactWork (Input Represents payload)
open RationalInput (Instance)
open CenterBitDistances (Number)
open Differential751Polynomial (Bounded)
abbrev Result := List Number × List (List Nat)
inductive State (n : Nat) where
  | prepare (s : OperationalCenterChart.State n)
  | optimize (t : CenterBitTranslation.Input) (s : OperationalCenterProgram.State n t)
  | done (r : Result)

def start {n} (data : Input n) : State n := .prepare (OperationalCenterChart.start data)
def step {n : Nat} (d : Nat) : State n → State n
  | .prepare (.done t) => .optimize t (OperationalCenterProgram.start n t)
  | .prepare s => .prepare (OperationalCenterChart.step s)
  | .optimize _ (.done r) => .done r
  | .optimize t s => .optimize t (OperationalCenterProgram.step n d t s)
  | .done r => .done r

def budget (d n U : Nat) :=
  OperationalCenterChart.budget n U + OperationalCenterProgram.budget n d (2*U+2)+4

theorem center_steps {n : Nat} (data : Input n) (w : Instance n) (valid : Represents data w)
    (d : Nat) (degree : d<n) :
    Within (step d) (start data) (.done (CenterRationalProgram.run data d).1)
      (budget d n (payload data)-2) := by
  let t := (CenterRationalChart.prepare data).1
  let out := (CenterBitFull.program n d t).1
  have a := Within.lift (outer:=step d) State.prepare
    (fun s => by cases s <;> first | exact Or.inr rfl | exact Or.inl rfl)
    (OperationalCenterChart.prepare_steps data w valid)
  obtain ⟨eq,bounded,_⟩ := CenterRationalChart.prepare_spec data w valid
  have b := OperationalCenterProgram.program_steps n d (2*payload data+2) degree
    (CenterRationalChart.source data) (fun i j => (bounded i j).2)
  dsimp only at b
  rw [←eq] at b
  have z := Within.lift (outer:=step d) (State.optimize t)
    (fun s => by cases s <;> first | exact Or.inr rfl | exact Or.inl rfl) b
  have r := ((a.seq (Within.single (step:=step d) (.prepare (.done t)))).seq z).seq
    (Within.single (step:=step d) (.optimize t (.done out)))
  apply r.mono; unfold budget; omega

def leaf (d n : Nat) : Leaf (Input n) (List Number) where
  Memory := State n
  instruction
    | .inl data => .inl (start data)
    | .inr (.done r) => .inr r.1
    | .inr s => .inl (step d s)

theorem call {n : Nat} (data : Input n) (w : Instance n) (valid : Represents data w) (d : Nat) (degree : d<n) :
    (leaf d n).Call data (CenterRationalProgram.run data d).1.1 (budget d n (payload data)) := by
  have h := Within.lift (outer:=(leaf d n).step) Port.work
    (fun s => by cases s <;> first | exact Or.inr rfl | exact Or.inl rfl) (center_steps data w valid d degree)
  have f := ((Within.single (step:=(leaf d n).step) (.start data)).seq h).seq (Within.single _)
  apply f.mono; unfold budget; omega

theorem polynomial (d : Nat) : Bounded (budget d) := by
  have a : Bounded (fun _ U => 2*U+2) :=
    Differential751Polynomial.add (Differential751Polynomial.multiply (Differential751Polynomial.constant 2)
      Differential751Polynomial.secondVar) (Differential751Polynomial.constant 2)
  have b := OperationalCenterProgram.polynomial Differential751Polynomial.firstVar (Differential751Polynomial.constant d) a
  have c : Bounded (fun n U => OperationalCenterChart.budget n U) := by
    dsimp only [OperationalCenterChart.budget,OrdinaryRationalExactWork.prepareBudget,OperationalCityNames.budget]
    checked_poly
  exact Differential751Polynomial.add (Differential751Polynomial.add c b) (Differential751Polynomial.constant 4)

end OperationalRationalCenter
#print axioms OperationalRationalCenter.center_steps
#print axioms OperationalRationalCenter.polynomial
