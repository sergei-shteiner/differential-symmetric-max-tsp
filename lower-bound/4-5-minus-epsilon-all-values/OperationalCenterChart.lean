import OperationalBitsPrepare
import OperationalCityNames
import CenterRationalChart

/-! Materialize the first input to the large-branch centering algorithm.
The machine first prepares a doubled dense integer matrix, constructs all
binary city labels once, and walks the matrix and labels together. The
signed-word result, including the representation of zero, is physically
equal to the production rational chart. -/
namespace OperationalCenterChart
open OperationalTrace (Within)
open RationalBitPreparation (Word SignedWord clearRows)
open OrdinaryTourBitWork (Matrix)
open OrdinaryRationalExactWork (Input Represents payload prepareBudget)
open RationalInput (Instance)
open CenterBitDistances (Number)
open FourFifthsSolver (vertices vertex_values)
open private half raw from CenterRationalChart
open private matrix matrix_spec dense fetch cleared_width split_spec from OrdinaryRationalExactWork

abbrev Row := List (Word × SignedWord)
abbrev Chart := CenterBitTranslation.Input

structure Pending where
  names : List Word
  name : Word
  remaining : List Word
  matrix : Matrix
  previous : Chart

inductive State (n : Nat) where
  | prepare (sub : OperationalBitsPrepare.State n)
  | labels (m : Matrix) (sub : OperationalCityNames.State)
  | rows (names remaining : List Word) (m : Matrix) (rev : Chart)
  | columns (p : Pending) (names : List Word) (values : List Number) (rev : Row)
  | rowOutput (p : Pending) (rev out : Row)
  | chartOutput (rev out : Chart)
  | done (chart : Chart)

def start {n} (data : Input n) : State n := .prepare (OperationalBitsPrepare.start data)

def step {n : Nat} : State n → State n
  | .prepare (.done m) => .labels m (OperationalCityNames.start n)
  | .prepare sub => .prepare (OperationalBitsPrepare.step sub)
  | .labels m (.done names) => .rows names names m []
  | .labels m sub => .labels m (OperationalCityNames.step sub)
  | .rows names (i::is) (r::rs) rev => .columns ⟨names,i,is,rs,rev⟩ names r []
  | .rows _ _ _ rev => .chartOutput rev []
  | .columns p (j::js) (v::vs) rev => .columns p js vs ((j,half v)::rev)
  | .columns p _ _ rev => .rowOutput p rev []
  | .rowOutput p [] out => .rows p.names p.remaining p.matrix ((p.name,out)::p.previous)
  | .rowOutput p (c::cs) out => .rowOutput p cs (c::out)
  | .chartOutput [] out => .done out
  | .chartOutput (r::rs) out => .chartOutput rs (r::out)
  | .done out => .done out

private def row (names : List Word) (values : List Number) : Row :=
  List.zipWith (fun k v => (k,half v)) names values
private def chart (names remaining : List Word) (m : Matrix) : Chart :=
  List.zipWith (fun k r => (k,row names r)) remaining m

private theorem rowOutputTrace (n : Nat) (p : Pending) (rev out : Row) :
    Within (step (n:=n)) (.rowOutput p rev out)
      (.rows p.names p.remaining p.matrix ((p.name,rev.reverse++out)::p.previous)) (rev.length+1) := by
  induction rev generalizing out with
  | nil => exact Within.single _
  | cons c cs ih =>
    have t := (Within.single (step := step (n:=n)) (.rowOutput p (c::cs) out)).seq (ih (c::out))
    simpa [List.append_assoc,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using t

private theorem columnsTrace (n : Nat) (p : Pending) (ns : List Word) (vs : List Number) (rev : Row) :
    Within (step (n:=n)) (.columns p ns vs rev)
      (.rows p.names p.remaining p.matrix ((p.name,rev.reverse++row ns vs)::p.previous))
      (2*ns.length+rev.length+2) := by
  induction ns generalizing vs rev with
  | nil =>
    have t := (Within.single (step := step (n:=n)) (.columns p [] vs rev)).seq (rowOutputTrace n p rev [])
    exact t.mono (by simp; omega)
  | cons j js ih =>
    cases vs with
    | nil =>
      have t := (Within.single (step := step (n:=n)) (.columns p (j::js) [] rev)).seq (rowOutputTrace n p rev [])
      exact t.mono (by simp; omega)
    | cons v vs =>
      have t := (Within.single (step := step (n:=n)) (.columns p (j::js) (v::vs) rev)).seq (ih vs ((j,half v)::rev))
      simp [row,List.zipWith,List.append_assoc] at t ⊢
      exact t.mono (by omega)

private theorem chartOutputTrace (n : Nat) (rev out : Chart) :
    Within (step (n:=n)) (.chartOutput rev out) (.done (rev.reverse++out)) (rev.length+1) := by
  induction rev generalizing out with
  | nil => exact Within.single _
  | cons r rs ih =>
    have t := (Within.single (step := step (n:=n)) (.chartOutput (r::rs) out)).seq (ih (r::out))
    simpa [List.append_assoc,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using t

private theorem rowsTrace (n : Nat) (names remaining : List Word) (m : Matrix) (rev : Chart) :
    Within (step (n:=n)) (.rows names remaining m rev) (.done (rev.reverse++chart names remaining m))
      (remaining.length*(2*names.length+5)+rev.length+2) := by
  induction remaining generalizing m rev with
  | nil =>
    have t := (Within.single (step := step (n:=n)) (.rows names [] m rev)).seq (chartOutputTrace n rev [])
    exact t.mono (by simp; omega)
  | cons i is ih =>
    cases m with
    | nil =>
      have t := (Within.single (step := step (n:=n)) (.rows names (i::is) [] rev)).seq (chartOutputTrace n rev [])
      exact t.mono (by omega)
    | cons r rs =>
      let p : Pending := ⟨names,i,is,rs,rev⟩
      have cols := columnsTrace n p names r []
      have tail := ih rs ((i,row names r)::rev)
      have t := ((Within.single (step := step (n:=n)) (.rows names (i::is) (r::rs) rev)).seq cols).seq tail
      simp only [chart,List.zipWith,List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons,
        List.length_nil,Nat.succ_mul] at t ⊢
      exact t.mono (by omega)

private theorem zipMap {α β γ δ : Type} (f : β → γ → δ) (g : α → β) (h : α → γ) (l : List α) :
    List.zipWith f (l.map g) (l.map h) = l.map (fun x => f (g x) (h x)) := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp [List.zipWith,ih]

private theorem shape {n : Nat} (data : Input n) :
    let ns := (List.range n).map Nat.bits
    chart ns ns (OrdinaryRationalExactWork.prepare data).1 =
      CenterBitTranslation.chart (vertices n) CenterBitSeed.key (CenterRationalChart.source data) := by
  dsimp only
  let ks := data.map Prod.fst
  let fs := data.map Prod.snd
  let vs := (clearRows [] fs).1
  have size := cleared_width [] fs (payload data) (by simp [RationalBitPreparation.volume,payload,fs])
  have mat := (matrix_spec ks vs (payload data) size).1
  change (matrix ks vs).1=dense n (fun i j => (fetch i j ks vs).1) at mat
  have eq : (OrdinaryRationalExactWork.prepare data).1 = (matrix ks vs).1 := by
    simp [OrdinaryRationalExactWork.prepare,split_spec,ks,vs,fs]
  rw [eq,mat]
  simp only [dense,←vertex_values n,List.map_map,Function.comp_def,chart,zipMap,row,
    CenterBitTranslation.chart,CenterRationalChart.source,raw,CenterBitSeed.key,ks,vs,fs]

def budget (n U : Nat) := 5*prepareBudget U + OperationalCityNames.budget n + n*(2*n+5)+4

/-- First phase of CenterRationalProgram.run, with a bound on actual
machine transitions, uniform over the serialized input order and signs. -/
theorem prepare_charge {n : Nat} (data : Input n) (w : Instance n) (valid : Represents data w) :
    Within step (start data) (.done (CenterRationalChart.prepare data).1)
      (5*(OrdinaryRationalExactWork.prepare data).2 + OperationalCityNames.budget n + n*(2*n+5)+4) := by
  let m := (OrdinaryRationalExactWork.prepare data).1
  let ns := (List.range n).map Nat.bits
  have mat := Within.lift (outer := step) (State.prepare (n:=n))
    (fun s => by cases s <;> first | exact Or.inl rfl | exact Or.inr rfl)
    (OperationalBitsPrepare.prepare_steps data)
  have names := Within.lift (outer := step) (State.labels (n:=n) m)
    (fun s => by cases s <;> first | exact Or.inl rfl | exact Or.inr rfl)
    (OperationalCityNames.names_steps n)
  have rows := rowsTrace n ns ns m []
  have out := ((((mat.seq (Within.single (step := step) (.prepare (.done m)))).seq names).seq
    (Within.single (step := step) (.labels m (.done ns)))).seq rows)
  have eq : chart ns ns m = (CenterRationalChart.prepare data).1 :=
    (shape data).trans (CenterRationalChart.prepare_spec data w valid).1.symm
  simp only [List.reverse_nil,List.nil_append,eq,List.length_nil,Nat.add_zero] at out
  apply out.mono
  simp [ns]
  omega

theorem prepare_steps {n : Nat} (data : Input n) (w : Instance n) (valid : Represents data w) :
    Within step (start data) (.done (CenterRationalChart.prepare data).1) (budget n (payload data)) := by
  apply (prepare_charge data w valid).mono
  have h := (OrdinaryRationalExactWork.prepare_spec data w valid).2.2
  unfold budget
  omega

end OperationalCenterChart
#print axioms OperationalCenterChart.prepare_steps
