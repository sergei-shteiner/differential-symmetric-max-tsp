import OperationalCenterScanRow

/-! Materialized layers of the negative-cycle detector on binary city
names. A successful layer stores its walks in plain association lists;
an error stores the same cycle witness as the production lookup closures. -/
namespace OperationalCenterCycleScan
open OperationalTrace (Within)
open CenterBitReaders (Cells nodeEq nodeRead nodeArc)
open CenterBitScan (Batch buildTable iterateScan)
open OperationalCenterPathPrice (Vertex)
open OperationalCenterScanRow (Paths previous runRow)

abbrev Witness := Vertex × List Vertex
abbrev Table := Except Witness Paths
private def asBatch : Table → Batch Vertex
  | .error e => .error e
  | .ok p => .ok (previous p)

private def rowsRef (t : Cells) (p : Paths) (ns : List Vertex) : List Vertex → Table × Nat
  | [] => (.ok [],1)
  | u::us =>
    let h := runRow t p u ns
    match h.1 with
    | .error e => (.error e,h.2+1)
    | .ok v =>
      let a := rowsRef t p ns us
      match a.1 with
      | .error e => (.error e,h.2+a.2+2)
      | .ok q => (.ok ((u,v)::q),h.2+a.2+3)

private theorem rows_eq (t : Cells) (p : Paths) (ns us : List Vertex) :
    (asBatch (rowsRef t p ns us).1,(rowsRef t p ns us).2) =
      buildTable (nodeEq id) (fun u => runRow t p u ns) us := by
  induction us with
  | nil => rfl
  | cons u us ih =>
    rw [buildTable,←ih,rowsRef]
    cases h : (runRow t p u ns).1 with
    | error e => rfl
    | ok path =>
      cases r : (rowsRef t p ns us).1 <;> simp [r,asBatch,previous]

inductive Build where
  | scan (us : List Vertex) (rev : Paths)
  | compute (u : Vertex) (us : List Vertex) (rev : Paths) (sub : OperationalCenterScanRow.State)
  | emit (rev out : Paths)
  | done (result : Table)

def buildStep (t : Cells) (p : Paths) (ns : List Vertex) : Build → Build
  | .scan [] rev => .emit rev []
  | .scan (u::us) rev => .compute u us rev (OperationalCenterScanRow.start ns)
  | .compute _ _ _ (.done (.error e)) => .done (.error e)
  | .compute u us rev (.done (.ok path)) => .scan us ((u,path)::rev)
  | .compute u us rev sub => .compute u us rev (OperationalCenterScanRow.step t p u sub)
  | .emit [] out => .done (.ok out)
  | .emit (e::es) out => .emit es (e::out)
  | .done result => .done result

private theorem emitTrace (t : Cells) (p : Paths) (ns : List Vertex) (rev out : Paths) :
    Within (buildStep t p ns) (.emit rev out) (.done (.ok (rev.reverse++out))) (rev.length+1) := by
  induction rev generalizing out with
  | nil => exact Within.single _
  | cons e es ih =>
    have a := (Within.single (step := buildStep t p ns) (.emit (e::es) out)).seq (ih (e::out))
    simpa [List.append_assoc,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using a

private def prepend (rev : Paths) : Table → Table
  | .error e => .error e
  | .ok p => .ok (rev.reverse++p)

private theorem buildTrace (t : Cells) (p : Paths) (ns us : List Vertex) (rev : Paths) :
    let a := rowsRef t p ns us
    Within (buildStep t p ns) (.scan us rev) (.done (prepend rev a.1)) (7*a.2+rev.length) := by
  let next := buildStep t p ns
  induction us generalizing rev with
  | nil =>
    have a := (Within.single (step := next) (.scan [] rev)).seq (emitTrace t p ns rev [])
    exact a.mono (by simp only [rowsRef]; omega)
  | cons u us ih =>
    have call := Within.lift (outer := next) (Build.compute u us rev)
      (fun s => by cases s <;> first | exact Or.inl rfl | exact Or.inr rfl)
      (OperationalCenterScanRow.row_steps t p u ns)
    have evaluated := (Within.single (step := next) (.scan (u::us) rev)).seq call
    cases h : (runRow t p u ns).1 with
    | error e =>
      rw [h] at evaluated
      have a := evaluated.seq (Within.single (step := next) (.compute u us rev (.done (.error e))))
      simp only [rowsRef,h]
      exact a.mono (by omega)
    | ok path =>
      rw [h] at evaluated
      have a := (evaluated.seq (Within.single (step := next) (.compute u us rev (.done (.ok path))))).seq
        (ih ((u,path)::rev))
      cases r : (rowsRef t p ns us).1 <;>
        simp only [rowsRef,h,r,prepend,List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons] at a ⊢ <;>
        exact a.mono (by omega)

private theorem build_steps (t : Cells) (p : Paths) (ns : List Vertex) :
    Within (buildStep t p ns) (.scan ns []) (.done (rowsRef t p ns ns).1) (7*(rowsRef t p ns ns).2) := by
  have a := buildTrace t p ns ns []
  cases h : (rowsRef t p ns ns).1 <;> simpa [h,prepend] using a

private def iterRef (t : Cells) (ns : List Vertex) : Nat → Table × Nat
  | 0 => (.ok [],1)
  | k+1 =>
    let h := iterRef t ns k
    match h.1 with
    | .error e => (.error e,h.2+1)
    | .ok p =>
      let o := rowsRef t p ns ns
      (o.1,h.2+o.2+2)

private theorem iter_eq (t : Cells) (ns : List Vertex) (k : Nat) :
    (asBatch (iterRef t ns k).1,(iterRef t ns k).2) =
      iterateScan (nodeEq id) (nodeRead t id) (nodeArc t id) ns k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [iterateScan,←ih,iterRef]
    cases h : (iterRef t ns k).1 with
    | error e => rfl
    | ok p => simp only [asBatch,←rows_eq]

inductive State where
  | descend (remaining pending : Nat)
  | layers (pending : Nat) (hist : Table)
  | build (remaining : Nat) (old : Paths) (sub : Build)
  | done (witness : Option Witness)

def step (t : Cells) (ns : List Vertex) : State → State
  | .descend 0 p => .layers p (.ok [])
  | .descend (k+1) p => .descend k (p+1)
  | .layers 0 (.error e) => .done (some e)
  | .layers 0 (.ok _) => .done none
  | .layers (k+1) (.error e) => .layers k (.error e)
  | .layers (k+1) (.ok p) => .build k p (.scan ns [])
  | .build k _ (.done result) => .layers k result
  | .build k p sub => .build k p (buildStep t p ns sub)
  | .done result => .done result

private theorem iterTrace (t : Cells) (ns : List Vertex) (k p : Nat) :
    Within (step t ns) (.descend k p) (.layers p (iterRef t ns k).1) (8*(iterRef t ns k).2) := by
  induction k generalizing p with
  | zero => exact (Within.single _).mono (by simp [iterRef])
  | succ k ih =>
    let next := step t ns
    have inner := (Within.single (step := next) (.descend (k+1) p)).seq (ih (p+1))
    cases h : (iterRef t ns k).1 with
    | error e =>
      rw [h] at inner
      have a := inner.seq (Within.single (step := next) (.layers (p+1) (.error e)))
      simp only [iterRef,h]; exact a.mono (by omega)
    | ok old =>
      rw [h] at inner
      have run := Within.lift (outer := next) (State.build p old)
        (fun s => by cases s <;> first | exact Or.inl rfl | exact Or.inr rfl) (build_steps t old ns)
      have a := ((inner.seq (Within.single (step := next) (.layers (p+1) (.ok old)))).seq run).seq
        (Within.single (step := next) (.build p old (.done (rowsRef t old ns ns).1)))
      simp only [iterRef,h]; exact a.mono (by omega)

/-- Every layer of the production cycle detector, including early exit
with a particular ordered witness. The list supplies the binary names
of the two copies of the input cities. -/
theorem scan_steps (t : Cells) (ns : List Vertex) (k : Nat) :
    let r := iterateScan (nodeEq id) (nodeRead t id) (nodeArc t id) ns k
    Within (step t ns) (.descend k 0) (.done (CenterBitScan.detected r.1)) (8*r.2+1) := by
  rw [←iter_eq]
  have a := (iterTrace t ns k 0).seq (Within.single (step := step t ns) (.layers 0 (iterRef t ns k).1))
  cases h : (iterRef t ns k).1 <;> simpa only [h,step,asBatch,CenterBitScan.detected] using a
end OperationalCenterCycleScan
#print axioms OperationalCenterCycleScan.scan_steps
