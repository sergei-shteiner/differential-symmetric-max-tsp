import OperationalBitsMultiply

/-! Iterated multiplication, retaining each unfinished factor on a list
of word references. Every nested multiplication and addition transition
is a transition of this machine. -/
namespace OperationalBitsProduct
open OperationalTrace (Within)
open RationalBitPreparation (Word multiply product volume)

inductive State where
  | scan (xs pending : List Word)
  | resume (pending : List Word) (value : Word)
  | multiplying (pending : List Word) (sub : OperationalBitsMultiply.State)
  | done (value : Word)

def start (xs : List Word) : State := .scan xs []

def step : State → State
  | .scan [] pending => .resume pending [true]
  | .scan (x::xs) pending => .scan xs (x::pending)
  | .resume [] value => .done value
  | .resume (x::pending) value => .multiplying pending (OperationalBitsMultiply.start x value)
  | .multiplying pending (.done out) => .resume pending out
  | .multiplying pending sub => .multiplying pending (OperationalBitsMultiply.step sub)
  | .done value => .done value

structure Implements {σ : Type*} (next : σ → σ) (wrap : State → σ) : Prop where
  scan (xs pending : List Word) : next (wrap (.scan xs pending)) = wrap (step (.scan xs pending))
  resume (pending : List Word) (value : Word) :
    next (wrap (.resume pending value)) = wrap (step (.resume pending value))
  multiplying (pending : List Word) (sub : OperationalBitsMultiply.State) :
    next (wrap (.multiplying pending sub)) = wrap (step (.multiplying pending sub))

private theorem productTrace {σ : Type*} {next : σ → σ} {wrap : State → σ}
    (h : Implements next wrap) (xs pending : List Word) :
    Within next (wrap (.scan xs pending)) (wrap (.resume pending (product xs).1))
      (4*(product xs).2) := by
  induction xs generalizing pending with
  | nil => exact (Within.one (h.scan [] pending)).mono (by decide)
  | cons x xs ih =>
    let a := (product xs).1
    let inject := fun s => wrap (.multiplying pending s)
    have supports : OperationalBitsMultiply.Implements next inject := by
      constructor
      · intro l r k; exact h.multiplying pending (.scan l r k)
      · intro r k v; exact h.multiplying pending (.resume r k v)
      · intro r k s; exact h.multiplying pending (.adding r k s)
    have tail := (Within.one (h.scan (x::xs) pending)).seq (ih (x::pending))
    have call := OperationalBitsMultiply.lift_trace supports x a
    have out := ((tail.seq (Within.one (h.resume (x::pending) a))).seq call).seq
      (Within.one (h.multiplying pending (.done (multiply x a).1)))
    exact out.mono (by simp only [product]; dsimp only [a]; omega)

theorem lift_trace {σ : Type*} {next : σ → σ} {wrap : State → σ}
    (h : Implements next wrap) (xs : List Word) :
    Within next (wrap (start xs)) (wrap (.done (product xs).1)) (5*(product xs).2) := by
  have out := (productTrace h xs []).seq (Within.one (h.resume [] (product xs).1))
  have pos : 0 < (product xs).2 := by cases xs <;> simp [product]
  exact out.mono (by omega)

theorem trace (xs : List Word) :
    Within step (start xs) (.done (product xs).1) (5*(product xs).2) :=
  lift_trace (wrap := id) ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩ xs

theorem polynomial (xs : List Word) :
    Within step (start xs) (.done (product xs).1) (320*(volume xs+1)^2) := by
  apply (trace xs).mono
  have t := (RationalBitPreparation.product_spec xs).2.2
  omega

end OperationalBitsProduct
#print axioms OperationalBitsProduct.lift_trace
#print axioms OperationalBitsProduct.polynomial
