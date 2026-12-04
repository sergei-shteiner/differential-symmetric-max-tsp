import OperationalTravelGaps
import OperationalMatchingPredicates

/-! Select the first marked gap and cut the residual path wherever an
unoriented edge is marked. Both orientations peel endpoint indices. -/
namespace OperationalTravelResidual
open OperationalTrace (Within)
open OrdinaryGlobalForests (Gap)
open OrdinaryColors (Edge Forest)
open OrdinaryTravelResidualBitWork (residualBits)
open private pairTest marked pick gaps splitBits openGap from OrdinaryTravelResidualBitWork
open private cityEq from OrdinaryTourBitWork
open private appendCount from OrdinaryParityBitWork
abbrev P := PathSplice.Path Nat
private def test (a b : Nat) (e : Edge) : OperationalMatchingPredicates.Expr :=
  .combine .either (.combine .both (.eq a e.1) (.eq b e.2))
    (.combine .both (.eq a e.2) (.eq b e.1))

inductive Frame where
  | more (a b : Nat) (es : List Edge)
  | select (g : Gap) (gs : List Gap)
  | assemble (a b : Nat)
  | edge (a : Nat) (p : P) (tail : Forest)
  | find
  | opening
  | path (a : Nat)
  | finish
inductive Control where
  | start (r : List Nat)
  | gaps (s : OperationalTravelGaps.State)
  | gs (out : List Gap)
  | pick (gs : List Gap)
  | mark (a b : Nat) (todo : List Edge)
  | pair (s : OperationalMatchingPredicates.State)
  | flag (b : Bool)
  | got (g : Option Gap)
  | openGap (g : Gap)
  | app (s : OperationalAssignmentLists.State Nat)
  | cities (xs : List Nat)
  | split (a : Nat) (xs : List Nat)
  | parts (p : P) (tail : Forest)
  | done (f : Forest)
  | invalid
abbrev State := Control × List Frame

def step (es : List Edge) : State → State
  | (.start r,k) => (.gaps (.gaps r,[]),.find::k)
  | (.gaps (.result gs,[]),k) => (.gs gs,k)
  | (.gaps s,k) => (.gaps (OperationalTravelGaps.step s),k)
  | (.gs gs,.find::k) => (.pick gs,.opening::k)
  | (.pick [],k) => (.got none,k)
  | (.pick (g::gs),k) => (.mark g.stop g.start es,.select g gs::k)
  | (.mark _ _ [],k) => (.flag false,k)
  | (.mark a b (e::rest),k) => (.pair (.expr (test a b e),[]),.more a b rest::k)
  | (.pair (.flag u,[]),k) => (.flag u,k)
  | (.pair s,k) => (.pair (OperationalMatchingPredicates.step s),k)
  | (.flag u,.more a b rest::k) => if u then (.flag true,k) else (.mark a b rest,k)
  | (.flag u,.select g gs::k) => if u then (.got (some g),k) else (.pick gs,k)
  | (.got none,.opening::k) => (.done [],k)
  | (.got (some g),.opening::k) => (.openGap g,k)
  | (.openGap g,k) => (.app (.app g.middle [g.stop] []),.path g.start::k)
  | (.app (.list xs),k) => (.cities xs,k)
  | (.app s,k) => (.app (OperationalAssignmentLists.step s),k)
  | (.cities xs,.path a::k) => (.split a xs,.finish::k)
  | (.split a [],k) => (.parts (.single a) [],k)
  | (.split a (b::bs),k) => (.split b bs,.assemble a b::k)
  | (.parts p fs,.assemble a b::k) => (.mark a b es,.edge a p fs::k)
  | (.flag u,.edge a p fs::k) =>
    if u then (.parts (.single a) (p::fs),k) else (.parts (CappedShortLayers.join (.single a) p) fs,k)
  | (.parts p fs,.finish::k) => (.done (p::fs),k)
  | (.done f,[]) => (.done f,[])
  | _ => (.invalid,[])

section
variable (es : List Edge)
local notation "next" => step es
private abbrev Run (a b : Control) (k : List Frame) (u : Nat) := Within next (a,k) (b,k) u

private theorem pair (a b : Nat) (e : Edge) (k : List Frame) :
    Run es (.pair (.expr (test a b e),[])) (.flag (pairTest a b e).1) k (2*(pairTest a b e).2) := by
  have t := Within.lift (outer:=next) (fun s => (Control.pair s,k))
    (by intro ⟨x,l⟩; cases x <;> cases l <;> first | exact Or.inl rfl | exact Or.inr rfl)
    (OperationalMatchingPredicates.run (test a b e) [])
  apply (t.seq (Within.single _)).mono
  simp only [test,OperationalMatchingPredicates.eval,pairTest]; omega

private theorem mark (a b : Nat) (rest : List Edge) (k : List Frame) :
    Run es (.mark a b rest) (.flag (marked a b rest).1) k (2*(marked a b rest).2) := by
  induction rest with
  | nil => exact (Within.single _).mono (by decide : 1 ≤ 2*1)
  | cons e rest ih =>
    have t := (Within.single (step:=next) (.mark a b (e::rest),k)).seq (pair es a b e (.more a b rest::k))
    cases z : (pairTest a b e).1 with
    | true => rw [z] at t; simp only [marked,z,if_true]; exact (t.seq (Within.single _)).mono (by omega)
    | false =>
      rw [z] at t; simp only [marked,z,Bool.false_eq_true,if_false]
      exact ((t.seq (Within.single _)).seq ih).mono (by omega)

private theorem selecting (gs : List Gap) (k : List Frame) :
    Run es (.pick gs) (.got (pick es gs).1) k (2*(pick es gs).2) := by
  induction gs with
  | nil => exact (Within.single _).mono (by decide : 1 ≤ 2*1)
  | cons g gs ih =>
    have t := (Within.single (step:=next) (.pick (g::gs),k)).seq (mark es g.stop g.start es (.select g gs::k))
    cases z : (marked g.stop g.start es).1 with
    | true => rw [z] at t; simp only [pick,z,if_true]; exact (t.seq (Within.single _)).mono (by omega)
    | false =>
      rw [z] at t; simp only [pick,z,Bool.false_eq_true,if_false]
      exact ((t.seq (Within.single _)).seq ih).mono (by omega)

private theorem splitting (a : Nat) (xs : List Nat) (k : List Frame) :
    Run es (.split a xs) (.parts (splitBits es a xs).1.1 (splitBits es a xs).1.2) k
      (3*(splitBits es a xs).2) := by
  induction xs generalizing a k with
  | nil => exact (Within.single _).mono (by decide : 1 ≤ 3*3)
  | cons b bs ih =>
    let t := (splitBits es b bs).1
    have d := (Within.single (step:=next) (.split a (b::bs),k)).seq (ih b (.assemble a b::k))
    have m := (d.seq (Within.single _)).seq (mark es a b es (.edge a t.1 t.2::k))
    cases z : (marked a b es).1 with
    | true => rw [z] at m; simp only [splitBits,z,if_true]; exact (m.seq (Within.single _)).mono (by omega)
    | false =>
      rw [z] at m; simp only [splitBits,z,Bool.false_eq_true,if_false]
      exact (m.seq (Within.single _)).mono (by omega)

private theorem opened (g : Gap) (k : List Frame) :
    Run es (.openGap g) (.done (openGap es g).1) k (3*(openGap es g).2) := by
  let xs := (appendCount g.middle [g.stop]).1
  have v := Within.lift (outer:=next) (fun s => (Control.app s,.path g.start::k))
    (by intro s; cases s <;> first | exact Or.inl rfl | exact Or.inr rfl)
    (OperationalAssignmentLists.append_steps g.middle [g.stop])
  have t := (((Within.single (step:=next) (.openGap g,k)).seq v).seq (Within.single _)).seq (Within.single _)
  apply ((t.seq (splitting es g.start xs (.finish::k))).seq (Within.single _)).mono
  simp only [openGap,xs]; omega

theorem run (r : List Nat) (k : List Frame) :
    Run es (.start r) (.done (residualBits r es).1) k (3*(residualBits r es).2) := by
  have g := Within.lift (outer:=next) (fun s => (Control.gaps s,.find::k))
    (by intro ⟨c,l⟩; cases c <;> cases l <;> first | exact Or.inl rfl | exact Or.inr rfl)
    (OperationalTravelGaps.run r [])
  have f := (((Within.single (step:=next) (.start r,k)).seq g).seq (Within.single _)).seq (Within.single _)
  have t := f.seq (selecting es (gaps r).1 (.opening::k))
  cases z : (pick es (gaps r).1).1 with
  | none => rw [z] at t; simp only [residualBits,z]; exact (t.seq (Within.single _)).mono (by omega)
  | some g =>
    rw [z] at t; simp only [residualBits,z]
    exact ((t.seq (Within.single _)).seq (opened es g k)).mono (by omega)
end

end OperationalTravelResidual
#print axioms OperationalTravelResidual.run
