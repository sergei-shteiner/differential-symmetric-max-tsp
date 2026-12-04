import OperationalAssignmentScore
import OperationalBest

/-! Build the conditional-expectation assignment one prefix at a time.
Each round scores the same six calls made by bestBits, including the
repeated initial choice, and uses its tie-breaking rule. -/
namespace OperationalAssignmentTable
open OperationalTrace (Within)
open OrdinaryTourBitWork (Matrix bestBits)
open OrdinaryAssignmentBitWork (table)
open private scoreBits from OrdinaryAssignmentBitWork
open private appendCount from OrdinaryParityBitWork
open OperationalAssignmentMultiplier (Rows Choices)
open OperationalAssignmentScore (Edges)

inductive State (m : Matrix) (rs : Rows) (es : Edges) where
  | rounds (left : Nat) (saved : List Nat)
  | choices (xs : Choices) (saved : List Nat)
  | winner (xs : Choices) (j : Nat) (saved : List Nat)
      (s : OperationalBest.State (OperationalAssignmentScore.leaf m rs xs j es))
  | append (saved : List Nat) (s : OperationalAssignmentLists.State (Fin 5))
  | done (xs : Choices)

variable {m : Matrix} {rs : Rows} {es : Edges}

def initial (k : Nat) : State m rs es := .rounds k []

def step : State m rs es → State m rs es
  | .rounds 0 saved => .choices [] saved
  | .rounds (j+1) saved => .rounds j (j::saved)
  | .choices xs [] => .done xs
  | .choices xs (j::saved) => .winner xs j saved (.descend 0 (List.finRange 5) [])
  | .winner xs _ saved (.done a _) => .append saved (.app xs [a] [])
  | .winner xs j saved s => .winner xs j saved (OperationalBest.step (OperationalAssignmentScore.leaf m rs xs j es) s)
  | .append saved (.list xs) => .choices xs saved
  | .append saved s => .append saved (OperationalAssignmentLists.step s)
  | .done xs => .done xs

private theorem rounds (m : Matrix) (rs : Rows) (es : Edges) (k : Nat) (saved : List Nat) :
    Within step (.rounds k saved : State m rs es) (.choices (table m rs es k).1 saved)
      (18*(table m rs es k).2) := by
  induction k generalizing saved with
  | zero => exact (Within.single _).mono (by decide : 1 ≤ 18*1)
  | succ j ih =>
    let xs := (table m rs es j).1
    let gain := fun i => scoreBits m rs xs j i es
    let best := bestBits gain (0 : Fin 5) (List.finRange 5)
    let p := OperationalAssignmentScore.leaf m rs xs j es
    let out := appendCount xs [best.item]
    have w := Within.lift (outer:=step) (State.winner (m:=m) (rs:=rs) (es:=es) xs j saved)
      (by intro s; cases s <;> first | exact Or.inl rfl | exact Or.inr rfl)
      (OperationalBest.winner gain p 10 (OperationalAssignmentScore.call m rs xs j es) 0 (List.finRange 5))
    have ap := Within.lift (outer:=step) (State.append (m:=m) (rs:=rs) (es:=es) saved)
      (by intro s; cases s <;> first | exact Or.inl rfl | exact Or.inr rfl)
      (OperationalAssignmentLists.append_steps xs [best.item])
    have one := Within.single (step:=step (m:=m) (rs:=rs) (es:=es))
    have prev := (one (.rounds (j+1) saved)).seq (ih (j::saved))
    have a := (one (.choices xs (j::saved))).seq w
    have b := (one (.winner xs j saved (.done best.item best.price))).seq ap
    have t := ((prev.seq a).seq b).seq (one (.append saved (.list out.1)))
    apply t.mono
    change _ ≤ 18*((table m rs es j).2+best.work+out.2+4)
    change 1 + 18*(table m rs es j).2 + (1+((10+5)*best.work+1)) + (1+(out.2+1))+1 ≤ _
    omega

theorem run (m : Matrix) (rs : Rows) (es : Edges) (k : Nat) :
    Within step (initial (m:=m) (rs:=rs) (es:=es) k) (.done (table m rs es k).1)
      (18*(table m rs es k).2+1) :=
  (rounds m rs es k []).seq (Within.single _)

theorem bounded (m : Matrix) {n B : Nat} (fits : OrdinaryTourBitWork.Fits m n B)
    (rs : Rows) (rsSize : rs.length ≤ n) (cities : rs.flatten.length ≤ n) (es : Edges)
    (L : Nat) (sz : es.length ≤ L) (labels : ∀ e∈es, e.1≤n ∧ e.2≤n) (k : Nat) (lim : k≤n) :
    Within step (initial (m:=m) (rs:=rs) (es:=es) k) (.done (table m rs es k).1)
      (18*(1+k*OrdinaryAssignmentBitWork.roundBound n B L)+1) := by
  have t := (OrdinaryAssignmentBitWork.table_spec m fits rs rsSize cities es L sz labels k lim).2
  exact (run m rs es k).mono (by omega)

end OperationalAssignmentTable
#print axioms OperationalAssignmentTable.run
#print axioms OperationalAssignmentTable.bounded
