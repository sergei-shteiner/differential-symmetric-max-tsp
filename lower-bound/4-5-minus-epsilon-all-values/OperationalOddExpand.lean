import OperationalPathData
import OperationalMatchingPredicates
import OperationalTourWinner
import OrdinaryParityBitWork

/-! Lift a contracted tour in both orientations. Locate the pivot using
unary equality, rotate its two list fragments, and score the two explicit
alternatives on the original signed matrix. -/
namespace OperationalOddExpand
open OperationalTrace (Within)
open OrdinaryTourBitWork (Matrix cycleBits bestBits)
open OrdinaryParityBitWork (expand)
open private locateCount rotate appendCount from OrdinaryParityBitWork
open private cityEq from OrdinaryTourBitWork
abbrev Cities := List Nat
inductive Frame where
  | test (h a : Nat) (as : Cities) | put (a : Nat) | rotate | choose (m : Matrix) (n h : Nat)
inductive Control where
  | locate (h : Nat) (xs : Cities) | compare (s : OperationalMatchingPredicates.State)
  | located (out : Option (Cities×Cities)) | app (s : OperationalPathData.State) | cities (xs : Cities)
  | winner (s : OperationalTourWinner.State) | result (xs : Cities) | invalid
abbrev State := Control × List Frame
def start (m : Matrix) (n h : Nat) (xs : Cities) : State := (.locate h xs,[.rotate,.choose m n h])
def step : State → State
  | (.locate _ [],k) => (.located none,k)
  | (.locate h (a::as),k) => (.compare (.expr (.eq h a),[]),.test h a as::k)
  | (.compare (.flag true,[]),.test _ _ as::k) => (.located (some ([],as)),k)
  | (.compare (.flag false,[]),.test h a as::k) => (.locate h as,.put a::k)
  | (.compare s,k) => (.compare (OperationalMatchingPredicates.step s),k)
  | (.located z,.put a::k) => (.located (z.map (fun (l,r) => (a::l,r))),k)
  | (.located none,.rotate::k) => (.cities [],k)
  | (.located (some (l,r)),.rotate::k) => (.app (.append r l,[]),k)
  | (.app (.cities xs,[]),k) => (.cities xs,k)
  | (.app s,k) => (.app (OperationalPathData.step s),k)
  | (.cities xs,.choose m n h::k) => (.winner (.best m (h::n::xs) [n::h::xs],[]),k)
  | (.winner (.won v _,[]),k) => (.result v,k)
  | (.winner s,k) => (.winner (OperationalTourWinner.step s),k)
  | (.result xs,[]) => (.result xs,[])
  | _ => (.invalid,[])
private abbrev Run (a b : Control) (k : List Frame) (u : Nat) := Within step (a,k) (b,k) u
private abbrev one (s : State) := Within.single (step:=step) s

private theorem locate (h : Nat) (xs : Cities) (k : List Frame) :
    Run (.locate h xs) (.located (locateCount h xs).1) k (2*(locateCount h xs).2) := by
  induction xs generalizing k with
  | nil => exact (one _).mono (by decide : 1≤2)
  | cons a as ih =>
    have c := Within.lift (outer:=step) (fun s => (Control.compare s,.test h a as::k)) (by
      rintro ⟨ctl,fs⟩; cases ctl with
      | expr _ => exact Or.inl rfl
      | flag b => cases fs <;> cases b <;> first | exact Or.inl rfl | exact Or.inr rfl)
      (OperationalMatchingPredicates.run (.eq h a) [])
    have t := (one (.locate h (a::as),k)).seq c
    change Within step (.locate h (a::as),k) (.compare (.flag (cityEq h a).1,[]),.test h a as::k) (1+(cityEq h a).2) at t
    cases eq : (cityEq h a).1 <;> rw [eq] at t
    · simp only [locateCount,eq,Bool.false_eq_true,if_false]
      have z := (t.seq (one _)).seq (ih (.put a::k))
      cases out : (locateCount h as).1 <;> rw [out] at z <;> apply (z.seq (one _)).mono <;> omega
    · simp only [locateCount,eq,if_true]
      apply (t.seq (one _)).mono; omega

private theorem rotation (h : Nat) (xs : Cities) (k : List Frame) :
    Within step (.locate h xs,.rotate::k) (.cities (rotate h xs).1,k) (3*(rotate h xs).2) := by
  have t := locate h xs (.rotate::k)
  cases eq : (locateCount h xs).1 with
  | none =>
    rw [eq] at t; simp only [rotate,eq]
    apply (t.seq (one _)).mono; omega
  | some lr =>
    obtain ⟨l,r⟩ := lr
    rw [eq] at t
    have a := Within.lift (outer:=step) (fun s => (Control.app s,k)) (by
      rintro ⟨c,fs⟩; cases c <;> cases fs <;> first | exact Or.inl rfl | exact Or.inr rfl)
      (OperationalPathData.append_steps r l [])
    simp only [rotate,eq]
    apply (((t.seq (one _)).seq a).seq (one _)).mono; omega

theorem run (m : Matrix) (n h : Nat) (xs : Cities) :
    Within step (start m n h xs) (.result (expand m n h xs).1,[]) (8*(expand m n h xs).2) := by
  let rest := (rotate h xs).1
  have t := rotation h xs [.choose m n h]
  have w := Within.lift (outer:=step) (fun s => (Control.winner s,[])) (by
    rintro ⟨c,k⟩; cases c <;> cases k <;> first | exact Or.inl rfl | exact Or.inr rfl)
    (OperationalTourWinner.winner_steps m (h::n::rest) [n::h::rest] [])
  apply (((t.seq (one _)).seq w).seq (one _)).mono
  dsimp only [expand,rest]; omega
end OperationalOddExpand
#print axioms OperationalOddExpand.run
