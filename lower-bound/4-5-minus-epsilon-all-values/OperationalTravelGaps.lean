import OperationalAssignmentLists
import OrdinaryTravelResidualBitWork

/-! Materialize every possible cut of a cycle in order. A gap stores its
first vertex, middle segment and last vertex, as in the residual splitter. -/
namespace OperationalTravelGaps
open OperationalTrace (Within)
open OrdinaryGlobalForests (Gap)
open private scan gaps from OrdinaryTravelResidualBitWork
open private appendCount from OrdinaryParityBitWork
abbrev Cities := List Nat

inductive Frame where
  | mid (z a b : Nat) (pre bs : Cities)
  | prefix (z a b : Nat) (mid bs : Cities)
  | keep (g : Gap)
inductive Control where
  | gaps (xs : Cities)
  | scan (z a : Nat) (pre xs : Cities)
  | app (s : OperationalAssignmentLists.State Nat)
  | cities (xs : Cities)
  | result (gs : List Gap)
  | invalid
abbrev State := Control × List Frame

def step : State → State
  | (.gaps [],k) | (.gaps [_],k) => (.result [],k)
  | (.gaps (z::a::xs),k) => (.scan z a [] xs,.keep ⟨a,xs,z⟩::k)
  | (.scan z a pre [],k) => (.result [⟨z,pre,a⟩],k)
  | (.scan z a pre (b::bs),k) => (.app (.app bs (z::pre) []),.mid z a b pre bs::k)
  | (.app (.list xs),k) => (.cities xs,k)
  | (.app s,k) => (.app (OperationalAssignmentLists.step s),k)
  | (.cities mid,.mid z a b pre bs::k) => (.app (.app pre [a] []),.prefix z a b mid bs::k)
  | (.cities pre,.prefix z a b mid bs::k) => (.scan z b pre bs,.keep ⟨b,mid,a⟩::k)
  | (.result gs,.keep g::k) => (.result (g::gs),k)
  | (.result gs,[]) => (.result gs,[])
  | _ => (.invalid,[])

private abbrev one (s : State) := Within.single (step:=step) s
private abbrev Run (a b : Control) (k : List Frame) (u : Nat) := Within step (a,k) (b,k) u

private theorem app (xs ys : Cities) (k : List Frame) :
    Run (.app (.app xs ys [])) (.cities (appendCount xs ys).1) k ((appendCount xs ys).2+2) := by
  have t := Within.lift (outer:=step) (fun s => (Control.app s,k))
    (by intro s; cases s <;> first | exact Or.inl rfl | exact Or.inr rfl)
    (OperationalAssignmentLists.append_steps xs ys)
  exact t.seq (one _)

private theorem scanner (z a : Nat) (pre xs : Cities) (k : List Frame) :
    Run (.scan z a pre xs) (.result (scan z a pre xs).1) k (2*(scan z a pre xs).2) := by
  induction xs generalizing a pre k with
  | nil => exact (one _).mono (by decide : 1 ≤ 2*3)
  | cons b bs ih =>
    let m := (appendCount bs (z::pre)).1
    let s := (appendCount pre [a]).1
    have x := (one (.scan z a pre (b::bs),k)).seq (app bs (z::pre) (.mid z a b pre bs::k))
    have y := (one (.cities m,.mid z a b pre bs::k)).seq (app pre [a] (.prefix z a b m bs::k))
    have t := (one (.cities s,.prefix z a b m bs::k)).seq (ih b s (.keep ⟨b,m,a⟩::k))
    apply (((x.seq y).seq t).seq (one _)).mono
    simp only [scan,s]; omega

theorem run (xs : Cities) (k : List Frame) :
    Run (.gaps xs) (.result (gaps xs).1) k (2*(gaps xs).2) := by
  cases xs with
  | nil => exact (one _).mono (by decide : 1 ≤ 2*2)
  | cons z xs => cases xs with
    | nil => exact (one _).mono (by decide : 1 ≤ 2*2)
    | cons a xs =>
      apply (((one (.gaps (z::a::xs),k)).seq (scanner z a [] xs (.keep ⟨a,xs,z⟩::k))).seq (one _)).mono
      simp only [gaps]; omega

end OperationalTravelGaps
#print axioms OperationalTravelGaps.run
