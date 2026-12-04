import OperationalBitsAdd
import CenterBitSeed

/-! Materialize the binary names of cities 0 through n−1 in input order.
The unary loop counter is decremented once per city; the binary name is
advanced by the explicit carry machine. -/
namespace OperationalCityNames
open OperationalTrace (Within)
open RationalBitPreparation (Word add)
open private carry fullAdd from RationalBitPreparation
open private inc inc_bits from CenterBitSeed

inductive State where
  | names (remaining : Nat) (current : Word) (rev : List Word)
  | increment (remaining : Nat) (rev : List Word) (sub : OperationalBitsAdd.State)
  | emit (rev out : List Word)
  | done (names : List Word)

def start (n : Nat) : State := .names n [] []

def step : State → State
  | .names 0 _ rev => .emit rev []
  | .names (k+1) current rev => .increment k (current::rev) (OperationalBitsAdd.start current [] true)
  | .increment k rev (.done value) => .names k value rev
  | .increment k rev sub => .increment k rev (OperationalBitsAdd.step sub)
  | .emit [] out => .done out
  | .emit (x::xs) out => .emit xs (x::out)
  | .done names => .done names

private theorem noCarry (xs : Word) : (carry xs false).1 = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases x <;> simp [carry,fullAdd,ih]

private theorem incrementBits (k : Nat) : (add k.bits [] true).1 = (k+1).bits := by
  have withCarry (xs : Word) : (carry xs true).1 = (inc xs).1 := by
    induction xs with
    | nil => rfl
    | cons x xs ih => cases x <;> simp [carry,fullAdd,inc,noCarry,ih]
  have eq (xs : Word) : add xs [] true = carry xs true := by cases xs <;> rfl
  rw [eq,withCarry,inc_bits]

private theorem emitTrace (rev out : List Word) :
    Within step (.emit rev out) (.done (rev.reverse++out)) (rev.length+1) := by
  induction rev generalizing out with
  | nil => exact Within.single _
  | cons x xs ih =>
    have t := (Within.single (step := step) (.emit (x::xs) out)).seq (ih (x::out))
    simpa [List.append_assoc,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using t

private theorem namesTrace (n i k : Nat) (rev : List Word) (room : i+k≤n) :
    Within step (.names k i.bits rev) (.done (rev.reverse++(List.range' i k).map Nat.bits))
      (k*(2*n+8)+rev.length+2) := by
  induction k generalizing i rev with
  | zero =>
    have t := (Within.single (step := step) (.names 0 i.bits rev)).seq (emitTrace rev [])
    simpa [Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using t
  | succ k ih =>
    have call := Within.lift (outer := step) (State.increment k (i.bits::rev))
      (fun s => by cases s <;> first | exact Or.inl rfl | exact Or.inr rfl)
      (OperationalBitsAdd.trace i.bits [] true)
    rw [incrementBits] at call
    have ret := Within.single (step := step) (.increment k (i.bits::rev) (.done (i+1).bits))
    have tail := ih (i+1) (i.bits::rev) (by omega)
    have out := (((Within.single (step := step) (.names (k+1) i.bits rev)).seq call).seq ret).seq tail
    simp only [List.range'_succ,List.map_cons,List.reverse_cons,List.append_assoc,List.singleton_append] at out ⊢
    apply out.mono
    have l := CenterBitSeed.bits_length i
    simp only [List.length_nil,Nat.max_zero,List.length_cons,Nat.succ_mul]
    omega

def budget (n : Nat) := n*(2*n+8)+2

theorem names_steps (n : Nat) :
    Within step (start n) (.done ((List.range n).map Nat.bits)) (budget n) := by
  simpa [start,budget,List.range_eq_range'] using namesTrace n 0 n [] (by omega)

end OperationalCityNames
#print axioms OperationalCityNames.names_steps
