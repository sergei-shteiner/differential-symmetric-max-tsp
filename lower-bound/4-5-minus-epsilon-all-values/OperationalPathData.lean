import OperationalTrace
import OrdinaryCycleCutBitWork

/-! List traversals shared by two-factor completion and cycle opening. -/
namespace OperationalPathData
open OperationalTrace (Within)
open PathSplice (Path)
open OrdinaryColors (Forest)
open private scanCuts allCuts from OrdinaryCycleCutBitWork
open private appendCount from OrdinaryParityBitWork
open private visit path from OrdinaryForestFinishWork
abbrev Cities := List Nat
abbrev P := Path Nat

inductive Frame where
  | cons (x : Nat)
  | visitTail (ps : Forest)
  | joinVisit (first : Cities)
  | mid (z a b : Nat) (pre bs : Cities)
  | prefix (z a b : Nat) (mid bs : Cities)
  | keep (p : P)
inductive Control where
  | append (xs ys : Cities)
  | path (p : P)
  | visit (ps : Forest)
  | cuts (xs : Cities)
  | scan (z a : Nat) (pre xs : Cities)
  | cities (xs : Cities)
  | paths (ps : List P)
  | invalid
abbrev State := Control × List Frame

def step : State → State
  | (.append [] ys,k) => (.cities ys,k)
  | (.append (x::xs) ys,k) => (.append xs ys,.cons x :: k)
  | (.cities xs,.cons x :: k) => (.cities (x::xs),k)
  | (.path (.single a),k) => (.cities [a],k)
  | (.path (.chain a xs b),k) => (.append xs [b],.cons a :: k)
  | (.visit [],k) => (.cities [],k)
  | (.visit (p::ps),k) => (.path p,.visitTail ps :: k)
  | (.cities first,.visitTail ps :: k) => (.visit ps,.joinVisit first :: k)
  | (.cities rest,.joinVisit first :: k) => (.append first rest,k)
  | (.cuts [],k) => (.paths [],k)
  | (.cuts [a],k) => (.paths [.single a],k)
  | (.cuts (z::a::xs),k) => (.scan z a [] xs,.keep (.chain a xs z) :: k)
  | (.scan z a pre [],k) => (.paths [.chain z pre a],k)
  | (.scan z a pre (b::bs),k) => (.append bs (z::pre),.mid z a b pre bs :: k)
  | (.cities mid,.mid z a b pre bs :: k) => (.append pre [a],.prefix z a b mid bs :: k)
  | (.cities pre,.prefix z a b mid bs :: k) => (.scan z b pre bs,.keep (.chain b mid a) :: k)
  | (.paths tail,.keep p :: k) => (.paths (p::tail),k)
  | (.cities xs,[]) => (.cities xs,[])
  | (.paths ps,[]) => (.paths ps,[])
  | _ => (.invalid,[])

private abbrev Run (a b : Control) (k : List Frame) (u : Nat) := Within step (a,k) (b,k) u
private abbrev next (s : State) := Within.single (step:=step) s
private theorem push (s : State) {b : State} {u : Nat} (h : Within step (step s) b u) :
    Within step s b (u+1) := Within.enter h

theorem append_steps (xs ys : Cities) (k : List Frame) :
    Run (.append xs ys) (.cities (appendCount xs ys).1) k (appendCount xs ys).2 := by
  induction xs generalizing k with
  | nil => exact next _
  | cons x xs ih =>
    apply ((push (.append (x::xs) ys,k) (ih (.cons x :: k))).seq (next _)).mono
    simp only [appendCount]; omega

theorem path_steps (p : P) (k : List Frame) : Run (.path p) (.cities (path p).1) k (path p).2 := by
  cases p with
  | single a => exact (next _).mono (by change 1≤2; decide)
  | chain a xs b =>
    apply ((push (.path (.chain a xs b),k) (append_steps xs [b] (.cons a :: k))).seq (next _)).mono
    simp only [path]; omega

theorem visit_steps (ps : Forest) (k : List Frame) :
    Run (.visit ps) (.cities (visit ps).1) k (2*(visit ps).2) := by
  induction ps generalizing k with
  | nil => exact (next _).mono (by change 1≤2; decide)
  | cons p ps ih =>
    let first := (path p).1
    let tail := (visit ps).1
    have a := push (.visit (p::ps),k) (path_steps p (.visitTail ps :: k))
    have b := push (.cities first,.visitTail ps :: k) (ih (.joinVisit first :: k))
    have c := push (.cities tail,.joinVisit first :: k) (append_steps first tail k)
    apply ((a.seq b).seq c).mono
    simp only [visit,first,tail]; omega

private theorem scan (z a : Nat) (pre xs : Cities) (k : List Frame) :
    Run (.scan z a pre xs) (.paths (scanCuts z a pre xs).1) k (scanCuts z a pre xs).2 := by
  induction xs generalizing a pre k with
  | nil => exact (next _).mono (by change 1≤3; decide)
  | cons b bs ih =>
    let mid := (appendCount bs (z::pre)).1
    let pref := (appendCount pre [a]).1
    have h := push (.scan z a pre (b::bs),k) (append_steps bs (z::pre) (.mid z a b pre bs :: k))
    have f := push (.cities mid,.mid z a b pre bs :: k) (append_steps pre [a] (.prefix z a b mid bs :: k))
    have t := push (.cities pref,.prefix z a b mid bs :: k) (ih b pref (.keep (.chain b mid a) :: k))
    apply (((h.seq f).seq t).seq (next _)).mono
    simp only [scanCuts,pref,mid]; omega

theorem cuts_steps (xs : Cities) (k : List Frame) :
    Run (.cuts xs) (.paths (allCuts xs).1) k (allCuts xs).2 := by
  cases xs with
  | nil => exact next _
  | cons z xs =>
    cases xs with
    | nil => exact (next _).mono (by change 1≤3; decide)
    | cons a xs =>
      apply ((push (.cuts (z::a::xs),k) (scan z a [] xs (.keep (.chain a xs z) :: k))).seq (next _)).mono
      simp only [allCuts]; omega

end OperationalPathData
#print axioms OperationalPathData.visit_steps
#print axioms OperationalPathData.cuts_steps
