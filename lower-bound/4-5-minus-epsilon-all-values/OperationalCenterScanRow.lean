import OperationalCenterExtend

/-! One complete row relaxation in the residual negative-cycle search.
Previous walks are materialized as an association list. Every guard,
saved-path lookup, repeated-vertex extension, and competitor comparison
is run as a small-step machine. -/
namespace OperationalCenterScanRow
open OperationalTrace (Within)
open CenterBitReaders (Cells nodeEq nodeArc nodeRead)
open CenterBitScan (Outcome scanRow extendOnce cheaper)
open OperationalCenterPathPrice (Vertex)
open private equality equalTrace from OperationalCenterExtend

abbrev Paths := List (Vertex × List Vertex)
def previous : Paths → Vertex → List Vertex × Nat
  | [],_ => ([],1)
  | (u,p)::rest,x =>
    let c := nodeEq id x u
    if c.1 then (p,c.2+1) else let z := previous rest x; (z.1,c.2+z.2+2)

inductive Reader where
  | seek (xs : Paths) (x : Vertex)
  | check (x : Vertex) (p : List Vertex) (rest : Paths) (sub : OperationalCenterLookup.EqState)
  | done (path : List Vertex)

def readStep : Reader → Reader
  | .seek [] _ => .done []
  | .seek ((u,p)::rest) x => .check x p rest (equality x u)
  | .check _ p _ (.done true) => .done p
  | .check x _ rest (.done false) => .seek rest x
  | .check x p rest sub => .check x p rest (OperationalCenterLookup.eqStep sub)
  | .done path => .done path

theorem previous_steps (xs : Paths) (x : Vertex) :
    Within readStep (.seek xs x) (.done (previous xs x).1) (2*(previous xs x).2) := by
  induction xs with
  | nil => exact (Within.single _).mono (by simp [previous])
  | cons ent rest ih =>
    rcases ent with ⟨u,p⟩
    have cmp := Within.lift (outer := readStep) (Reader.check x p rest)
      (fun s => by cases s with
        | test _ _ => exact Or.inl rfl
        | done _ => exact Or.inr rfl)
      (equalTrace x u)
    have enter := (Within.single (step := readStep) (.seek ((u,p)::rest) x)).seq cmp
    cases h : (nodeEq id x u).1 with
    | true =>
      rw [h] at enter
      have t := enter.seq (Within.single (step := readStep) (.check x p rest (.done true)))
      simp only [previous,h,if_true]; exact t.mono (by omega)
    | false =>
      rw [h] at enter
      have t := (enter.seq (Within.single (step := readStep) (.check x p rest (.done false)))).seq ih
      simp only [previous,h,Bool.false_eq_true,if_false]; exact t.mono (by omega)

inductive State where
  | descend (rest stack : List Vertex)
  | relay (stack : List Vertex) (out : Outcome Vertex)
  | guard (v : Vertex) (stack old : List Vertex) (sub : OperationalCenterResidualArc.State)
  | fetch (v : Vertex) (stack old : List Vertex) (sub : Reader)
  | extend (stack old : List Vertex) (sub : OperationalCenterExtend.State)
  | choose (stack fresh old : List Vertex) (sub : OperationalCenterPathPrice.Compare)
  | done (out : Outcome Vertex)

def start (vertices : List Vertex) : State := .descend vertices []

def step (t : Cells) (p : Paths) (u : Vertex) : State → State
  | .descend [] stack => .relay stack (.ok [])
  | .descend (v::vs) stack => .descend vs (v::stack)
  | .relay [] result => .done result
  | .relay (_::stack) (.error e) => .relay stack (.error e)
  | .relay (v::stack) (.ok old) => .guard v stack old (OperationalCenterResidualArc.arcStart t u v)
  | .guard _ stack old (.allowed false) => .relay stack (.ok old)
  | .guard v stack old (.allowed true) => .fetch v stack old (.seek p v)
  | .guard v stack old sub => .guard v stack old (OperationalCenterResidualArc.step sub)
  | .fetch v stack old (.done walk) => .extend stack old (OperationalCenterExtend.start t u v walk)
  | .fetch v stack old sub => .fetch v stack old (readStep sub)
  | .extend stack _ (.done (.error e)) => .relay stack (.error e)
  | .extend stack old (.done (.ok fresh)) => .choose stack fresh old (OperationalCenterPathPrice.compareStart t u fresh old)
  | .extend stack old sub => .extend stack old (OperationalCenterExtend.step sub)
  | .choose stack fresh old (.done b) => .relay stack (.ok (if b then fresh else old))
  | .choose stack fresh old sub => .choose stack fresh old (OperationalCenterPathPrice.compareStep sub)
  | .done result => .done result

abbrev runRow (t : Cells) (p : Paths) (u : Vertex) := scanRow (nodeEq id) (nodeRead t id) (nodeArc t id) (previous p) u

private theorem rowTrace (t : Cells) (p : Paths) (u : Vertex) (vs stack : List Vertex) :
    Within (step t p u) (.descend vs stack) (.relay stack (runRow t p u vs).1) (6*(runRow t p u vs).2) := by
  induction vs generalizing stack with
  | nil => exact (Within.single _).mono (by simp [runRow,scanRow])
  | cons v vs ih =>
    let next := step t p u
    let rest := runRow t p u vs
    have tail := (Within.single (step := next) (.descend (v::vs) stack)).seq (ih (v::stack))
    cases hr : rest.1 with
    | error e =>
      change (runRow t p u vs).1 = _ at hr; rw [hr] at tail
      have out := tail.seq (Within.single (step := next) (.relay (v::stack) (.error e)))
      simp only [runRow,scanRow,show (scanRow _ _ _ _ u vs).1 = _ from hr]
      exact out.mono (by dsimp only [runRow]; omega)
    | ok old =>
      change (runRow t p u vs).1 = _ at hr; rw [hr] at tail
      have check := Within.lift (outer := next) (State.guard v stack old)
        (fun s => by cases s with
          | allowed b => exact Or.inr rfl
          | _ => exact Or.inl rfl)
        (OperationalCenterResidualArc.arc_steps t u v)
      have guard := (tail.seq (Within.single (step := next) (.relay (v::stack) (.ok old)))).seq check
      cases hg : (nodeArc t id u v).1 with
      | false =>
        rw [hg] at guard
        have out := guard.seq (Within.single (step := next) (.guard v stack old (.allowed false)))
        simp only [runRow,scanRow,show (scanRow _ _ _ _ u vs).1 = _ from hr,hg,Bool.false_eq_true,if_false]
        exact out.mono (by dsimp only [runRow]; omega)
      | true =>
        rw [hg] at guard
        have read := Within.lift (outer := next) (State.fetch v stack old)
          (fun s => by cases s <;> first | exact Or.inl rfl | exact Or.inr rfl)
          (previous_steps p v)
        have got := (guard.seq (Within.single (step := next) (.guard v stack old (.allowed true)))).seq read
        let w := previous p v
        let ins := extendOnce (nodeEq id) (nodeRead t id) u v w.1
        have extend := Within.lift (outer := next) (State.extend stack old)
          (fun s => by cases s <;> first | exact Or.inl rfl | exact Or.inr rfl)
          (OperationalCenterExtend.extend_steps t u v w.1)
        have updated := (got.seq (Within.single (step := next) (.fetch v stack old (.done w.1)))).seq extend
        cases hi : ins.1 with
        | error e =>
          change (extendOnce _ _ u v w.1).1=_ at hi; rw [hi] at updated
          have out := updated.seq (Within.single (step := next) (.extend stack old (.done (.error e))))
          simp only [runRow,scanRow,show (scanRow _ _ _ _ u vs).1 = _ from hr,hg,if_true,hi]
          exact out.mono (by dsimp only [w,runRow]; omega)
        | ok fresh =>
          change (extendOnce _ _ u v w.1).1=_ at hi; rw [hi] at updated
          have compare := Within.lift (outer := next) (State.choose stack fresh old)
            (fun s => by cases s <;> first | exact Or.inl rfl | exact Or.inr rfl)
            (OperationalCenterPathPrice.cheaper_steps t u fresh old)
          have out := ((updated.seq (Within.single (step := next) (.extend stack old (.done (.ok fresh))))).seq compare).seq
            (Within.single (step := next) (.choose stack fresh old (.done (cheaper (nodeRead t id) u fresh old).1)))
          simp only [runRow,scanRow,show (scanRow _ _ _ _ u vs).1 = _ from hr,hg,if_true,hi]
          exact out.mono (by dsimp only [w,runRow]; omega)

theorem row_steps (t : Cells) (p : Paths) (u : Vertex) (vs : List Vertex) :
    Within (step t p u) (start vs) (.done (runRow t p u vs).1) (6*(runRow t p u vs).2+1) :=
  (rowTrace t p u vs []).seq (Within.single _)
end OperationalCenterScanRow
#print axioms OperationalCenterScanRow.row_steps
