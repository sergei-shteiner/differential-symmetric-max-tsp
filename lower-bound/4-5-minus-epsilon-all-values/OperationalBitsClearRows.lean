import OperationalBitsProduct

/-! A bit-list machine clearing rational denominators in their input
order. It builds each row's list of factors explicitly, runs the product
machine, and restores output order one cell at a time. -/
namespace OperationalBitsClearRows
open OperationalTrace (Within)
open RationalBitPreparation (Word Fraction SignedWord product clearRows volume inputVolume)

structure Row where
  before : List Word
  head : Fraction
  tail : List Fraction
  previous : List SignedWord

inductive State where
  | rows (before : List Word) (xs : List Fraction) (previous : List SignedWord)
  | prefixWords (row : Row) (remaining rev : List Word)
  | suffixWords (row : Row) (remaining : List Fraction) (rev : List Word)
  | reverseWords (row : Row) (rev out : List Word)
  | computing (row : Row) (sub : OperationalBitsProduct.State)
  | emit (previous out : List SignedWord)
  | done (out : List SignedWord)

def start (before : List Word) (xs : List Fraction) : State := .rows before xs []

def step : State → State
  | .rows _ [] previous => .emit previous []
  | .rows before (a::xs) previous => .prefixWords ⟨before,a,xs,previous⟩ before []
  | .prefixWords row [] rev => .suffixWords row row.tail rev
  | .prefixWords row (b::bs) rev => .prefixWords row bs (b::rev)
  | .suffixWords row [] rev => .reverseWords row rev []
  | .suffixWords row (b::bs) rev => .suffixWords row bs (b.den::rev)
  | .reverseWords row [] out => .computing row (OperationalBitsProduct.start (row.head.num::out))
  | .reverseWords row (b::bs) out => .reverseWords row bs (b::out)
  | .computing row (.done value) =>
    .rows (row.head.den::row.before) row.tail ((row.head.negative,value)::row.previous)
  | .computing row sub => .computing row (OperationalBitsProduct.step sub)
  | .emit [] out => .done out
  | .emit (b::bs) out => .emit bs (b::out)
  | .done out => .done out

def active : State → Bool
  | .done _ => false
  | _ => true

/-- Dispatch after the result is available is left to the caller. -/
def Implements {σ : Type*} (next : σ → σ) (wrap : State → σ) : Prop :=
  ∀ s, active s = true → next (wrap s) = wrap (step s)

section
variable {σ : Type*} {next : σ → σ} {wrap : State → σ} (h : Implements next wrap)
include h

private theorem emitTrace (prev out : List SignedWord) :
    Within next (wrap (.emit prev out)) (wrap (.done (prev.reverse ++ out))) (prev.length+1) := by
  induction prev generalizing out with
  | nil => exact Within.one (h (.emit [] out) rfl)
  | cons b bs ih =>
    have t := (Within.one (h (.emit (b::bs) out) rfl)).seq (ih (b::out))
    simpa [step,List.append_assoc,Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using t

private theorem reverseTrace (row : Row) (rev out : List Word) :
    Within next (wrap (.reverseWords row rev out))
      (wrap (.computing row (OperationalBitsProduct.start (row.head.num :: (rev.reverse ++ out)))))
      (rev.length+1) := by
  induction rev generalizing out with
  | nil => exact Within.one (h (.reverseWords row [] out) rfl)
  | cons b bs ih =>
    have t := (Within.one (h (.reverseWords row (b::bs) out) rfl)).seq (ih (b::out))
    simpa [step,List.append_assoc,Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using t

private theorem suffixTrace (row : Row) (suffix : List Fraction) (rev : List Word) :
    Within next (wrap (.suffixWords row suffix rev))
      (wrap (.computing row (OperationalBitsProduct.start (row.head.num :: (rev.reverse ++ suffix.map Fraction.den)))))
      (2*suffix.length+rev.length+2) := by
  induction suffix generalizing rev with
  | nil =>
    have t := (Within.one (h (.suffixWords row [] rev) rfl)).seq (reverseTrace h row rev [])
    simpa [step,Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using t
  | cons b bs ih =>
    have t := (Within.one (h (.suffixWords row (b::bs) rev) rfl)).seq (ih (b.den::rev))
    simp [step,List.append_assoc,Nat.mul_succ] at t ⊢
    exact t.mono (by omega)

private theorem prefixTrace (row : Row) (pre rev : List Word) :
    Within next (wrap (.prefixWords row pre rev))
      (wrap (.computing row (OperationalBitsProduct.start
        (row.head.num :: (rev.reverse ++ pre ++ row.tail.map Fraction.den)))))
      (2*pre.length+2*row.tail.length+rev.length+3) := by
  induction pre generalizing rev with
  | nil =>
    have t := (Within.one (h (.prefixWords row [] rev) rfl)).seq (suffixTrace h row row.tail rev)
    simp only [step,List.append_nil,List.length_nil,Nat.mul_zero,Nat.zero_add] at t ⊢
    exact t.mono (by omega)
  | cons b bs ih =>
    have t := (Within.one (h (.prefixWords row (b::bs) rev) rfl)).seq (ih (b::rev))
    simp [step,List.append_assoc,Nat.mul_succ] at t ⊢
    exact t.mono (by omega)

private theorem rowsTrace (before : List Word) (xs : List Fraction) (previous : List SignedWord) :
    Within next (wrap (.rows before xs previous))
      (wrap (.done (previous.reverse ++ (clearRows before xs).1))) (5*(clearRows before xs).2+previous.length) := by
  induction xs generalizing before previous with
  | nil =>
    have t := (Within.one (h (.rows before [] previous) rfl)).seq (emitTrace h previous [])
    exact t.mono (by simp only [clearRows]; omega)
  | cons a xs ih =>
    let row : Row := ⟨before,a,xs,previous⟩
    let factors := a.num :: (before ++ xs.map Fraction.den)
    let v := (product factors).1
    let inject := fun s => wrap (.computing row s)
    have supports : OperationalBitsProduct.Implements next inject := by
      constructor
      · intro l k; exact h (.computing row (.scan l k)) rfl
      · intro k v; exact h (.computing row (.resume k v)) rfl
      · intro k s; exact h (.computing row (.multiplying k s)) rfl
    have initial := (Within.one (h (.rows before (a::xs) previous) rfl)).seq (prefixTrace h row before [])
    have ready : Within next (wrap (.rows before (a::xs) previous))
        (wrap (.computing row (OperationalBitsProduct.start factors)))
        (1+(2*before.length+2*xs.length+0+3)) := by simpa [row,factors] using initial
    have call := OperationalBitsProduct.lift_trace supports factors
    have tail := ih (a.den::before) ((a.negative,v)::previous)
    have out := ((ready.seq call).seq (Within.one (h (.computing row (.done v)) rfl))).seq tail
    simp only [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons] at out
    apply out.mono
    simp only [clearRows]
    dsimp only [factors]
    omega

theorem lift_trace (before : List Word) (xs : List Fraction) :
    Within next (wrap (start before xs)) (wrap (.done (clearRows before xs).1)) (5*(clearRows before xs).2) := by
  simpa [start] using rowsTrace h before xs []
end

theorem trace (before : List Word) (xs : List Fraction) :
    Within step (start before xs) (.done (clearRows before xs).1) (5*(clearRows before xs).2) :=
  lift_trace (wrap := id) (fun _ _ => rfl) before xs

theorem polynomial (before : List Word) (xs : List Fraction) (U : Nat)
    (room : volume before + inputVolume xs ≤ U) :
    Within step (start before xs) (.done (clearRows before xs).1) (5*(xs.length*(80*(U+1)^2)+1)) :=
  (trace before xs).mono (Nat.mul_le_mul_left 5 (RationalBitPreparation.clearRows_cost before xs U room))

end OperationalBitsClearRows
#print axioms OperationalBitsClearRows.lift_trace
#print axioms OperationalBitsClearRows.polynomial
