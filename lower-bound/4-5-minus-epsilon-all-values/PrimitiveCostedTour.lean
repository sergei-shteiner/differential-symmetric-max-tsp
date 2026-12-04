import PrimitiveRunPrint
import PrimitivePrintCodec

/-! Running time measured by constructors, projections, nil tests and
environment reads in a closed instruction language. The stopping rule
reads the output of the guard; the program receives no running-time
witness. A finite, fixed corpus of expressions is shared across inputs. -/
namespace PrimitiveCostedTour
open PrimitivePointerCost (Executes bound)
open PrimitiveSource (encode)
open PrimitiveTree (Tree Expr)
open PrimitiveInput (Token packet)
open OrdinaryRationalExactWork (Input Represents payload)
open RationalInput (Instance score shortest longest)
open OperationalTrace (Within)
open private firstStop from PrimitiveInputDriver

structure Code where
  start : Expr
  advance : Expr
  guard : Expr

/-- Each constructor accounts for the guard and one nil test. The stop
case also reads the output field. All subcomputations must be justified
by the elementary instruction relation. -/
inductive Halts (code : Code) : Tree → Tree → Nat → Prop where
  | stop {s output tail a} : Executes [s] code.guard (.pair output tail) a →
      Halts code s output (a+2)
  | again {s y output a b c} : Executes [s] code.guard .nil a →
      Executes [s] code.advance y b → Halts code y output c →
      Halts code s output (a+b+c+1)

inductive Runs (code : Code) (wire out : Tree) : Nat → Prop where
  | start {s a b} : Executes [wire] code.start s a → Halts code s out b → Runs code wire out (a+b)

private def per (c : Code) := bound c.guard+bound c.advance+2

private theorem untilOutput {S : Type} (c : Code) (f : S → S) (enc : S → Tree)
    (tick : ∀ s,c.advance.eval [enc s]=enc (f s)) (k : Nat) (s : S) (output tail : Tree)
    (early : ∀ i<k,c.guard.eval [enc (f^[i] s)]=.nil)
    (endState : c.guard.eval [enc (f^[k] s)]=.pair output tail) :
    ∃ t ≤ (k+1)*per c, Halts c (enc s) output t := by
  induction k generalizing s with
  | zero =>
    obtain ⟨a,la,guard⟩ := PrimitivePointerCost.executes c.guard [enc s]
    change c.guard.eval [enc s]=_ at endState
    rw [endState] at guard
    exact ⟨a+2,by simp [per]; omega,.stop guard⟩
  | succ k ih =>
    obtain ⟨a,la,guard⟩ := PrimitivePointerCost.executes c.guard [enc s]
    have nil := early 0 (Nat.zero_lt_succ k)
    rw [show c.guard.eval [enc s]=.nil from nil] at guard
    obtain ⟨b,lb,mv⟩ := PrimitivePointerCost.executes c.advance [enc s]
    rw [tick] at mv
    have e : ∀ i<k,c.guard.eval [enc (f^[i] (f s))]=.nil :=
      fun i hi => by simpa only [Function.iterate_succ_apply] using early (i+1) (by omega)
    rw [Function.iterate_succ_apply] at endState
    obtain ⟨t,lt,run⟩ := ih (f s) e endState
    refine ⟨a+b+t+1,?_,.again guard mv run⟩
    rw [Nat.succ_mul]; unfold per at *; omega

/-- The output tape is a uniquely decodable binary representation of the
city permutation. The input is a word over the four input symbols. -/
abbrev Statement :=
    ∃ code : Code, ∃ K d : Nat, ∀ {n : Nat} (data : Input n) (w : Instance n),
      Represents data w → (∀ i j,w i j = w j i) →
      let wire := (packet data).wire []
      let T := (Differential751Verified.run data).1
      T.Perm (List.range n) ∧ score w (shortest w).val +
        (751/1000 : ℚ)*(score w (longest w).val-score w (shortest w).val) ≤ score w T ∧
        ∃ cost ≤ K*(wire.length+1)^d, Runs code (encode wire) (encode (PrimitiveOutput.tags (encode T))) cost

private def total (A e : Nat) (c : Code) (L : Nat) :=
  let t := A*(L+1)^e
  let n := L+1
  bound c.start + (t+1+(((2*n+2)*n+1)*(3*t+5)+2)+1)*per c

private theorem total_poly (A e) (c : Code) : ∃ K d : Nat, ∀ L, total A e c L ≤ K*(L+1)^d := by
  have b : Differential751Polynomial.Bounded (fun _ L=>total A e c L) := by
    dsimp only [total]
    checked_poly
  obtain ⟨K,d,h⟩ := b
  exact ⟨K,d,fun L => by simpa using h 0 L⟩

theorem of_linked (linked : PrimitiveInput751.Linked) : Statement := by
  obtain ⟨prog,A,e,verify⟩ := linked
  obtain ⟨boot,Boot⟩ := PrimitiveRunPrint.start_code
  obtain ⟨state,State⟩ := PrimitiveRunPrint.step_code
  obtain ⟨guard,Guard⟩ := PrimitiveRunPrint.observe_code
  let compiled := state.substArgs [.literal (encode prog),.var 0]
  have ok : ∀ s,compiled.eval [encode s]=encode (PrimitiveRunPrint.step prog s) := by
    intro s
    simpa [compiled,Expr.evalSubst,Expr.evalLiteral,Expr.eval,List.getD] using State prog s
  let c : Code := ⟨boot,compiled,guard⟩
  obtain ⟨K,d,poly⟩ := total_poly A e c
  refine ⟨c,K,d,?_⟩
  intro n data w valid sym
  obtain ⟨tour,quality,h,p,ref,tr⟩ := verify data w valid sym
  refine ⟨tour,quality,?_⟩
  let T := (Differential751Verified.run data).1
  let result := PrimitiveOutput.tags (encode T)
  let wire := (packet data).wire []
  let t := A*(payload data+1)^e
  have run := PrimitiveRunPrint.printRun tr ref tour
  let st := PrimitiveRunPrint.start wire
  let f := PrimitiveRunPrint.step prog
  let obs := fun (s : PrimitiveRunPrint.State) => encode (PrimitiveRunPrint.observe s)
  have fixed (s) (present : obs s ≠ .nil) : f s=s := by
    cases s with
    | compute => exact False.elim (present rfl)
    | print h n printing =>
      cases printing <;> first | exact False.elim (present rfl) | rfl
  obtain ⟨k,lk,before,after⟩ := firstStop f obs st (.print h h.length (.halt result)) (encode result) .nil fixed rfl _ run
  have view (s) : c.guard.eval [encode s]=obs s := Guard s
  obtain ⟨time,lt,halts⟩ := untilOutput c f encode ok k st _ .nil
    (fun i hi => (view _).trans (before i hi)) ((view _).trans after)
  obtain ⟨startCost,lstart,bootRun⟩ := PrimitivePointerCost.executes c.start [encode wire]
  rw [show c.start.eval [encode wire]=encode st from Boot wire] at bootRun
  refine ⟨startCost+time,?_,.start bootRun halts⟩
  have city := Differential751Polynomial.city_count data w valid
  have size := PrimitiveInput.wire_payload data
  calc
    startCost+time ≤ bound c.start + ((t+1+(((2*n+2)*n+1)*(3*t+5)+2))+1)*per c :=
      Nat.add_le_add lstart (lt.trans (Nat.mul_le_mul_right _ (Nat.succ_le_succ lk)))
    _ ≤ total A e c (payload data) := by
      dsimp only [total,t]
      gcongr
    _ ≤ K*(payload data+1)^d := poly _
    _ ≤ K*(wire.length+1)^d := by gcongr
end PrimitiveCostedTour
#print axioms PrimitiveCostedTour.of_linked
