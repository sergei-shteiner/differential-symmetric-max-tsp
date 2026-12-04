import OperationalTourWinner
import CenterBitTranslation

/-! Compute the physical maximum magnitude and its number of binary
scales. The order of ties agrees even for distinct zero-padded words. -/
namespace OperationalCenterRadius
open OperationalTrace (Within)
open RationalBitPreparation (Word SignedWord)
open CenterBitDistances (lessEq)
open CenterBitScaling (unsigned)
open CenterBitTranslation (Input maximum radius highest rounds)
open private rowWords magnitudes from CenterBitTranslation

abbrev Row := List (Word × SignedWord)
inductive State where
  | rows (rest : Input) (stack : List Word)
  | cols (rest : Input) (row : Row) (stack : List Word)
  | fold (rest : List Word) (best : Word)
  | compare (rest : List Word) (candidate best : Word) (s : OperationalTourWinner.State)
  | down (r rest rev : Word)
  | up (r rev : Word) (idx : Option Nat)
  | done (r : Word) (k : Nat)

def start (t : Input) : State := .rows t []
def step : State → State
  | .rows [] stack => .fold stack []
  | .rows ((_,row)::rs) stack => .cols rs row stack
  | .cols rs [] stack => .rows rs stack
  | .cols rs ((_,_,w)::ws) stack => .cols rs ws (w::stack)
  | .fold [] best => .down best (false::best) []
  | .fold (a::as) best => .compare as a best (.less (unsigned a) (unsigned best),[])
  | .compare as a best (.flag b,[]) => .fold as (if b then best else a)
  | .compare as a best s => .compare as a best (OperationalTourWinner.step s)
  | .down r [] rev => .up r rev none
  | .down r (b::bs) rev => .down r bs (b::rev)
  | .up r [] idx => .done r (idx.getD 0 + 1)
  | .up r (b::bs) none => .up r bs (if b then some 0 else none)
  | .up r (_::bs) (some i) => .up r bs (some (i+1))
  | .done r k => .done r k

private theorem colsTrace (rs : Input) (row : Row) (stack : List Word) :
    Within step (.cols rs row stack) (.rows rs ((rowWords row).reverse++stack)) (row.length+1) := by
  induction row generalizing stack with
  | nil => exact Within.single _
  | cons a xs ih =>
    have h := (Within.single (step := step) (.cols rs (a::xs) stack)).seq (ih (a.2.2::stack))
    simpa [rowWords,List.append_assoc,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using h

private theorem gatherTrace (t : Input) (stack : List Word) :
    Within step (.rows t stack) (.fold ((magnitudes t).reverse++stack) [])
      ((magnitudes t).length+2*t.length+1) := by
  induction t generalizing stack with
  | nil => exact Within.single _
  | cons a xs ih =>
    have h := ((Within.single (step := step) (.rows (a::xs) stack)).seq
      (colsTrace xs a.2 stack)).seq (ih ((rowWords a.2).reverse++stack))
    simp only [magnitudes,List.flatMap_cons,List.reverse_append,List.append_assoc,List.length_append,
      rowWords,List.length_map,List.length_cons] at h ⊢
    exact h.mono (by omega)

private theorem foldTrace (xs pending : List Word) :
    Within step (.fold (xs.reverse++pending) []) (.fold pending (maximum xs).1) (3*(maximum xs).2) := by
  induction xs generalizing pending with
  | nil => exact (Within.refl _).mono (by decide)
  | cons a xs ih =>
    let b := (maximum xs).1
    let e := lessEq (unsigned a) (unsigned b)
    have sub := Within.lift (outer := step) (State.compare pending a b)
      (fun s => by
        rcases s with ⟨c,fs⟩; cases c <;> try exact Or.inl rfl
        case flag b => cases fs <;> first | exact Or.inl rfl | (cases b <;> exact Or.inr rfl))
      (OperationalTourWinner.less_steps (unsigned a) (unsigned b) [])
    have h := (((ih (a::pending)).seq (Within.single (step := step) (.fold (a::pending) b))).seq sub).seq
      (Within.single (step := step) (.compare pending a b (.flag e.1,[])))
    simp only [List.reverse_cons,List.append_assoc,List.singleton_append]
    apply h.mono
    simp only [maximum,b,e]; omega

private theorem highestTrace (r w rev : Word) :
    Within step (.down r w rev) (.up r rev (highest w)) (2*w.length+1) := by
  induction w generalizing rev with
  | nil => exact Within.single _
  | cons b bs ih =>
    have h := ((Within.single (step := step) (.down r (b::bs) rev)).seq (ih (b::rev))).seq
      (Within.single (step := step) (.up r (b::rev) (highest bs)))
    cases e : highest bs <;> rw [e] at h <;> simp only [highest,e,List.length_cons] <;> exact h.mono (by omega)

theorem radius_steps (t : Input) :
    let ref := radius t
    Within step (start t) (.done ref.1 (rounds ref.1)) (3*ref.2+2*(ref.1.length+2)) := by
  let r := (radius t).1
  have f := foldTrace (magnitudes t) []
  simp only [List.append_nil] at f
  have g := gatherTrace t []
  simp only [List.append_nil] at g
  have h := ((((g.seq f).seq (Within.single (step := step) (.fold [] r))).seq
    (highestTrace r (false::r) [])).seq (Within.single (step := step) (.up r [] (highest (false::r)))))
  apply h.mono
  simp only [r,radius,List.length_cons]; omega
end OperationalCenterRadius
#print axioms OperationalCenterRadius.radius_steps
