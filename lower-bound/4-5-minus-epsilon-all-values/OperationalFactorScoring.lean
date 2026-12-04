import OperationalFactorMoves

/-! Score the selected edges of a factor candidate and compare its total with
the old score. Each price lookup executes the table machine, one transition
at a time. Adding a cached price peels one unit from it per transition. -/
namespace OperationalFactorScoring
open OperationalTrace (Within)
open OrdinaryInitialOptimization (EdgeId)
open OrdinaryRoundedTableWork (Table getUnary)

inductive State (n : Nat) where
  | scan (ts : Table n) (es : List (EdgeId n)) (acc : Nat)
  | reading (ts : Table n) (tail : List (EdgeId n)) (acc : Nat) (s : OperationalFactorMoves.State n)
  | addPrice (ts : Table n) (tail : List (EdgeId n)) (acc remaining : Nat)
  | lt (old new : Nat)
  | number (v : Nat)
  | flag (b : Bool)

def start {n : Nat} (ts : Table n) (es : List (EdgeId n)) : State n := .scan ts es 0

def step {n : Nat} : State n → State n
  | .scan _ [] acc => .number acc
  | .scan ts (e::es) acc => .reading ts es acc (.lookup ts e,[])
  | .reading ts es acc (.value v,[]) => .addPrice ts es acc v
  | .reading ts es acc s => .reading ts es acc (OperationalFactorMoves.step s)
  | .addPrice ts es acc 0 => .scan ts es acc
  | .addPrice ts es acc (v+1) => .addPrice ts es (acc+1) v
  | .lt _ 0 => .flag false
  | .lt 0 (_+1) => .flag true
  | .lt (a+1) (b+1) => .lt a b
  | .number v => .number v
  | .flag b => .flag b

variable {n : Nat}
private abbrev single (s : State n) := Within.single (step := step) s

private theorem read_steps (ts : Table n) (es : List (EdgeId n)) (acc : Nat) (e : EdgeId n) :
    Within step (.reading ts es acc (.lookup ts e,[]))
      (.reading ts es acc (.value (getUnary ts e).1,[])) (getUnary ts e).2 := by
  apply Within.lift (fun s => State.reading ts es acc s) _ (OperationalFactorMoves.lookup_steps ts e [])
  intro s
  obtain ⟨ctr,k⟩ := s
  cases ctr <;> cases k <;> first | exact Or.inl rfl | exact Or.inr rfl

private theorem add_steps (ts : Table n) (es : List (EdgeId n)) (acc price : Nat) :
    Within step (.addPrice ts es acc price) (.scan ts es (acc+price)) (price+1) := by
  induction price generalizing acc with
  | zero => exact single _
  | succ v ih =>
    have t := (single (.addPrice ts es acc (v+1))).seq (ih (acc+1))
    simpa only [Nat.succ_add, Nat.add_succ, Nat.one_add,Nat.zero_add,Nat.add_zero] using t

private theorem scan_steps (ts : Table n) (W : Nat) (bounded : ∀ e,(getUnary ts e).1 ≤ W)
    (es : List (EdgeId n)) (acc : Nat) :
    Within step (.scan ts es acc) (.number (acc+(es.map (fun e => (getUnary ts e).1)).sum))
      (es.length*(ts.length*(8*n+11)+W+12)+5) := by
  induction es generalizing acc with
  | nil => exact (single _).mono (by simp)
  | cons e es ih =>
    let v := (getUnary ts e).1
    have read := (single (.scan ts (e::es) acc)).seq (read_steps ts es acc e)
    have ready := read.seq (single (.reading ts es acc (.value v,[])))
    have more := (ready.seq (add_steps ts es acc v)).seq (ih (acc+v))
    simp only [List.map_cons,List.sum_cons,←Nat.add_assoc]
    apply more.mono
    have fee := (OrdinaryRoundedTableWork.getUnary_spec ts e).2
    have valFee : v ≤ W := bounded e
    rw [List.length_cons,Nat.succ_mul es.length _]
    omega

/-- Return the sum of the actual cached prices in the selected rows. -/
theorem score_steps (ts : Table n) (es : List (EdgeId n)) (W : Nat)
    (bounded : ∀ e,(getUnary ts e).1 ≤ W) :
    Within step (start ts es) (.number ((es.map (fun e => (getUnary ts e).1)).sum))
      (es.length*(ts.length*(8*n+11)+W+12)+5) := by
  simpa only [start,Nat.zero_add] using scan_steps ts W bounded es 0

/-- The comparison scans only until the new score or the old score runs
out. The budget permits any size for the old score. -/
theorem lt_steps (old new : Nat) :
    Within (step (n:=n)) (.lt old new) (.flag (decide (old<new))) (new+2) := by
  induction new generalizing old with
  | zero =>
    rw [decide_eq_false (Nat.not_lt_zero _)]
    cases old <;> exact (single _).mono (by decide : 1 ≤ 2)
  | succ b ih =>
    cases old with
    | zero =>
      rw [decide_eq_true (Nat.zero_lt_succ _)]
      exact (single (n:=n) (.lt 0 (b+1))).mono (by omega)
    | succ a =>
      have t := (single (n:=n) (.lt (a+1) (b+1))).seq (ih a)
      simpa only [Nat.succ_lt_succ_iff,Nat.one_add,Nat.add_succ,Nat.zero_add,Nat.add_zero] using t

end OperationalFactorScoring

#print axioms OperationalFactorScoring.score_steps
#print axioms OperationalFactorScoring.lt_steps
