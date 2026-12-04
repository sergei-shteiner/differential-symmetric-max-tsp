import OperationalShortRoute
import OperationalTwoCuts
import OperationalInputCutoff

/-! Follow both row-size branches and concatenate the internal candidate. -/
namespace OperationalInternalTour
open OperationalTrace (Within)
open OrdinaryTourBitWork (Matrix)
open OrdinaryInternalRouteWork (Patterns oneRow internalTour shortRoute)
open private allRows from OrdinaryInternalRouteWork
open private appendCount from OrdinaryParityBitWork
open private below below_spec from Differential751Program
open private counting from OperationalAssignmentLists
abbrev Cities := List Nat
abbrev Rows := List Cities
abbrev Lib := List Patterns

inductive Frame where
  | more (rs : Rows)
  | append (xs : Cities)
inductive Control (m : Matrix) where
  | internal (rs : Rows)
  | rows (rs : Rows)
  | len (xs : Cities) (s : OperationalAssignmentLists.State Nat)
  | branch (xs : Cities) (s : OperationalInputCutoff.State)
  | short (s : OperationalShortRoute.State m)
  | long (s : OperationalTwoCuts.State m)
  | joining (s : OperationalPathData.State)
  | value (xs : Cities)
  | invalid
abbrev State (m : Matrix) := Control m × List Frame

def step (K : Nat) (lib : Lib) (m : Matrix) : State m → State m
  | (.internal [r],k) => (.value r,k)
  | (.internal rs,k) => (.rows rs,k)
  | (.rows [],k) => (.value [],k)
  | (.rows (r::rs),k) => (.len r (.length r 0),.more rs :: k)
  | (.len xs (.size n),k) => (.branch xs (.inspectLimit n K),k)
  | (.len xs s,k) => (.len xs (OperationalAssignmentLists.step s),k)
  | (.branch xs (.done true),k) => (.short (.size xs (.length xs 0)),k)
  | (.branch xs (.done false),k) => (.long (OperationalTwoCuts.start m .route xs),k)
  | (.branch xs s,k) => (.branch xs (OperationalInputCutoff.step s),k)
  | (.short (.done xs),k) => (.value xs,k)
  | (.short s,k) => (.short (OperationalShortRoute.step lib m s),k)
  | (.long (.cities xs),k) => (.value xs,k)
  | (.long s,k) => (.long (OperationalTwoCuts.step m s),k)
  | (.value xs,.more rs :: k) => (.rows rs,.append xs :: k)
  | (.value ys,.append xs :: k) => (.joining (.append xs ys,[]),k)
  | (.joining (.cities xs,[]),k) => (.value xs,k)
  | (.joining s,k) => (.joining (OperationalPathData.step s),k)
  | s => s

variable (K : Nat) (lib : Lib) (m : Matrix)

private theorem row (xs : Cities) (k : List Frame) :
    Within (step K lib m) (.len xs (.length xs 0),k) (.value (oneRow K lib m xs).1,k)
      (14*(oneRow K lib m xs).2) := by
  have a := Within.lift (outer:=step K lib m) (fun s => (Control.len xs s,k))
    (fun s => by cases s <;> first | exact Or.inr rfl | exact Or.inl rfl) (counting xs 0)
  simp only [Nat.zero_add] at a
  have b := Within.lift (outer:=step K lib m) (fun s => (Control.branch xs s,k))
    (fun s => by cases s <;> first | exact Or.inr rfl | exact Or.inl rfl)
    (OperationalInputCutoff.within_production xs.length K)
  have f := (a.seq (Within.single (step:=step K lib m) (.len xs (.size xs.length),k))).seq b
  obtain ⟨eq,lim⟩ := below_spec xs.length K
  rw [eq] at f
  by_cases small : xs.length<K
  · have s := Within.lift (outer:=step K lib m) (fun x => (Control.short x,k))
      (fun x => by cases x <;> first | exact Or.inr rfl | exact Or.inl rfl)
      (OperationalShortRoute.short_steps lib m xs)
    simp only [decide_eq_true small] at f
    have t := ((f.seq (Within.single (step:=step K lib m) (.branch xs (.done true),k))).seq s).seq
      (Within.single (step:=step K lib m) (.short (.done (shortRoute lib m xs).1),k))
    simp only [oneRow,if_pos small]
    exact t.mono (by omega)
  · have s := Within.lift (outer:=step K lib m) (fun x => (Control.long x,k))
      (fun x => by cases x <;> first | exact Or.inr rfl | exact Or.inl rfl)
      (OperationalTwoCuts.route_steps m xs)
    simp only [decide_eq_false small] at f
    have t := ((f.seq (Within.single (step:=step K lib m) (.branch xs (.done false),k))).seq s).seq
      (Within.single (step:=step K lib m) (.long (.cities (OrdinaryCycleCutBitWork.route m xs).1),k))
    simp only [oneRow,if_neg small]
    exact t.mono (by omega)

private theorem rows (rs : Rows) (k : List Frame) :
    Within (step K lib m) (.rows rs,k) (.value (allRows K lib m rs).1,k) (14*(allRows K lib m rs).2) := by
  induction rs generalizing k with
  | nil => exact (Within.single _).mono (by change 1≤14; decide)
  | cons r rs ih =>
    let head := (oneRow K lib m r).1
    let tail := (allRows K lib m rs).1
    have a := (Within.single (step:=step K lib m) (.rows (r::rs),k)).seq (row K lib m r (.more rs :: k))
    have b := (a.seq (Within.single (step:=step K lib m) (.value head,.more rs :: k))).seq (ih (.append head :: k))
    have c := Within.lift (outer:=step K lib m) (fun x => (Control.joining x,k))
      (fun ⟨s,l⟩ => by cases s <;> try exact Or.inl rfl
                       cases l <;> first | exact Or.inl rfl | exact Or.inr rfl)
      (OperationalPathData.append_steps head tail [])
    have t := ((b.seq (Within.single (step:=step K lib m) (.value tail,.append head :: k))).seq c).seq
      (Within.single (step:=step K lib m) (.joining (.cities (appendCount head tail).1,[]),k))
    apply t.mono; simp only [allRows,head,tail]; omega

theorem internal_steps (rs : Rows) :
    Within (step K lib m) (.internal rs,[]) (.value (internalTour K lib m rs).1,[])
      (14*(internalTour K lib m rs).2) := by
  cases rs with
  | nil =>
    apply ((Within.single (step:=step K lib m) (.internal [],[])).seq (rows K lib m [] [])).mono
    change 1+14*1≤14*4
    decide
  | cons r rs =>
    cases rs with
    | nil => exact (Within.single _).mono (by change 1≤14*3; decide)
    | cons s rs =>
      apply ((Within.single (step:=step K lib m) (.internal (r::s::rs),[])).seq (rows K lib m (r::s::rs) [])).mono
      change _ ≤ 14*((allRows K lib m (r::s::rs)).2+3)
      omega
end OperationalInternalTour
#print axioms OperationalInternalTour.internal_steps
