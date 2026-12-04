import OperationalBitsAdd

/-! Schoolbook multiplication with an explicit continuation tape. Each
unwind step handles one multiplier bit. A set bit starts the addition
machine and its individual transitions are executed by this machine. -/
namespace OperationalBitsMultiply
open OperationalTrace (Within)
open RationalBitPreparation (Word add multiply)

inductive State where
  | scan (xs ys pending : Word)
  | resume (ys pending value : Word)
  | adding (ys pending : Word) (sub : OperationalBitsAdd.State)
  | done (value : Word)

def start (xs ys : Word) : State := .scan xs ys []

def step : State → State
  | .scan [] ys pending => .resume ys pending []
  | .scan (x::xs) ys pending => .scan xs ys (x::pending)
  | .resume _ [] value => .done value
  | .resume ys (false::pending) value => .resume ys pending (false::value)
  | .resume ys (true::pending) value =>
    .adding ys pending (OperationalBitsAdd.start ys (false::value) false)
  | .adding ys pending (.done out) => .resume ys pending out
  | .adding ys pending sub => .adding ys pending (OperationalBitsAdd.step sub)
  | .done value => .done value

structure Implements {σ : Type*} (next : σ → σ) (wrap : State → σ) : Prop where
  scan (xs ys pending : Word) :
    next (wrap (.scan xs ys pending)) = wrap (step (.scan xs ys pending))
  resume (ys pending value : Word) :
    next (wrap (.resume ys pending value)) = wrap (step (.resume ys pending value))
  adding (ys pending : Word) (sub : OperationalBitsAdd.State) :
    next (wrap (.adding ys pending sub)) = wrap (step (.adding ys pending sub))

private theorem productTrace {σ : Type*} {next : σ → σ} {wrap : State → σ}
    (h : Implements next wrap) (xs ys pending : Word) :
    Within next (wrap (.scan xs ys pending)) (wrap (.resume ys pending (multiply xs ys).1))
      (2*(multiply xs ys).2) := by
  induction xs generalizing pending with
  | nil => exact (Within.one (h.scan [] ys pending)).mono (by simp [multiply])
  | cons x xs ih =>
    have tail := (Within.one (h.scan (x::xs) ys pending)).seq (ih (x::pending))
    cases x with
    | false =>
      have out := tail.seq (Within.one (h.resume ys (false::pending) (multiply xs ys).1))
      exact out.mono (by simp only [multiply,Bool.false_eq_true,if_false]; omega)
    | true =>
      let a := (multiply xs ys).1
      let sub := OperationalBitsAdd.start ys (false::a) false
      let ans := (add ys (false::a) false).1
      let inject := fun s => wrap (.adding ys pending s)
      have supports : OperationalBitsAdd.Implements next inject := by
        constructor
        · intro l r c rev; exact h.adding ys pending (.scan l r c rev)
        · intro rev out; cases rev <;> exact h.adding ys pending (.emit _ out)
      have call := OperationalBitsAdd.lift_trace supports ys (false::a) false
      have time : 2*max ys.length (false::a).length+2 ≤ 2*(add ys (false::a) false).2 := by
        rw [OperationalBitsAdd.addCost]; omega
      have out := ((tail.seq (Within.one (h.resume ys (true::pending) a))).seq (call.mono time)).seq
        (Within.one (h.adding ys pending (.done ans)))
      exact out.mono (by simp only [multiply,if_true]; dsimp only [a]; omega)

theorem lift_trace {σ : Type*} {next : σ → σ} {wrap : State → σ}
    (h : Implements next wrap) (xs ys : Word) :
    Within next (wrap (start xs ys)) (wrap (.done (multiply xs ys).1)) (3*(multiply xs ys).2) := by
  have out := (productTrace h xs ys []).seq (Within.one (h.resume ys [] (multiply xs ys).1))
  have pos : 0 < (multiply xs ys).2 := by cases xs with
    | nil => simp [multiply]
    | cons x xs => cases x <;> simp [multiply]
  exact out.mono (by omega)

theorem trace (xs ys : Word) :
    Within step (start xs ys) (.done (multiply xs ys).1) (3*(multiply xs ys).2) :=
  lift_trace (wrap := id) ⟨fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl⟩ xs ys

theorem polynomial (xs ys : Word) :
    Within step (start xs ys) (.done (multiply xs ys).1)
      (48*(xs.length+1)*(ys.length+2*xs.length+2)) := by
  apply (trace xs ys).mono
  have t := (RationalBitPreparation.multiply_spec xs ys).2.2
  nlinarith

end OperationalBitsMultiply
#print axioms OperationalBitsMultiply.lift_trace
#print axioms OperationalBitsMultiply.polynomial
