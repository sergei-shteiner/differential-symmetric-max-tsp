import OperationalAssignmentMultiplier
import OperationalTourWinner
import Operational751Dispatch

/-! Conditional-expectation score of one fixed candidate choice. The
machine reads both endpoint multipliers and the binary matrix, scales by
repeated signed addition and sums edge contributions in the source order. -/
namespace OperationalAssignmentScore
open OperationalTrace (Within)
open OrdinaryTourBitWork (Matrix read)
open CenterBitDistances (Number zero plus)
open OrdinaryRoundedTableWork (scale)
open private mult scoreBits from OrdinaryAssignmentBitWork
open OperationalAssignmentMultiplier (Rows Choices)
open Operational751Dispatch (Leaf)
abbrev Edges := List (Nat×Nat)

inductive Frame where
  | second (e : Nat×Nat) (es : Edges)
  | read (e : Nat×Nat) (es : Edges) (a : Nat)
  | scaleLeft (a b : Nat) (es : Edges)
  | scaleRight (b : Nat) (es : Edges)
  | term (es : Edges)
  | tail (u : Number)
  | times (u : Number)
inductive Control where
  | score (es : Edges)
  | mult (v : Nat) (s : OperationalAssignmentMultiplier.State)
  | coeff (a : Nat)
  | bits (s : OperationalTourWinner.State)
  | scale (u : Number) (q : Nat)
  | value (u : Number)
  | invalid
abbrev State := Control × List Frame

def step (m : Matrix) (rs : Rows) (xs : Choices) (j : Nat) (i : Fin 5) : State → State
  | (.score [],k) => (.value zero,k)
  | (.score (e::es),k) => (.mult e.1 .start,.second e es::k)
  | (.mult _ (.done a),k) => (.coeff a,k)
  | (.mult v s,k) => (.mult v (OperationalAssignmentMultiplier.step rs xs j i v s),k)
  | (.coeff a,.second e es::k) => (.mult e.2 .start,.read e es a::k)
  | (.coeff b,.read e es a::k) => (.bits (.row m e.1 e.2,[]),.scaleLeft a b es::k)
  | (.bits (.num u,[]),k) => (.value u,k)
  | (.bits s,k) => (.bits (OperationalTourWinner.step s),k)
  | (.value u,.scaleLeft a b es::k) => (.scale u a,.scaleRight b es::k)
  | (.value u,.scaleRight b es::k) => (.scale u b,.term es::k)
  | (.value u,.term es::k) => (.score es,.tail u::k)
  | (.value t,.tail u::k) => (.bits (.sum u t,[]),k)
  | (.scale _ 0,k) => (.value zero,k)
  | (.scale u (q+1),k) => (.scale u q,.times u::k)
  | (.value t,.times u::k) => (.bits (.sum t u,[]),k)
  | (.value u,[]) => (.value u,[])
  | _ => (.invalid,[])

section
variable (m : Matrix) (rs : Rows) (xs : Choices) (j : Nat) (i : Fin 5)
local notation "next" => step m rs xs j i
private abbrev Run (a b : Control) (k : List Frame) (u : Nat) := Within next (a,k) (b,k) u

private theorem from_bits (s : OperationalTourWinner.State) (u : Number) (bound : Nat)
    (t : Within OperationalTourWinner.step s (.num u,[]) bound) (k : List Frame) :
    Run m rs xs j i (.bits s) (.value u) k (bound+1) := by
  have v := Within.lift (outer:=next) (fun s => (Control.bits s,k))
    (by intro ⟨c,l⟩; cases c <;> cases l <;> first | exact Or.inl rfl | exact Or.inr rfl) t
  exact v.seq (Within.single _)

private theorem scaling (u : Number) (q : Nat) (k : List Frame) :
    Run m rs xs j i (.scale u q) (.value (scale u q).1) k (4*(scale u q).2) := by
  induction q generalizing k with
  | zero => exact (Within.single _).mono (by decide : 1 ≤ 4*1)
  | succ q ih =>
    let t := (scale u q).1
    have d := from_bits m rs xs j i _ _ _ (OperationalTourWinner.sum_steps t u []) k
    have f := (Within.single (step:=next) (.scale u (q+1),k)).seq (ih (.times u::k))
    apply ((f.seq (Within.single _)).seq d).mono
    change _ ≤ 4*((scale u q).2 + (plus t u).2+4)
    omega

private theorem multiplier (v : Nat) (k : List Frame) :
    Run m rs xs j i (.mult v .start) (.coeff (mult rs xs j i v).1) k (6*(mult rs xs j i v).2+1) := by
  have t := Within.lift (outer:=next) (fun s => (Control.mult v s,k))
    (by intro s; cases s <;> first | exact Or.inl rfl | exact Or.inr rfl)
    (OperationalAssignmentMultiplier.run rs xs j i v)
  exact t.seq (Within.single _)

theorem run (es : Edges) (k : List Frame) :
    Run m rs xs j i (.score es) (.value (scoreBits m rs xs j i es).1) k
      (8*(scoreBits m rs xs j i es).2) := by
  induction es generalizing k with
  | nil => exact (Within.single _).mono (by decide : 1 ≤ 8*1)
  | cons e es ih =>
    let a := (mult rs xs j i e.1).1
    let b := (mult rs xs j i e.2).1
    let v := (read m e.1 e.2).1
    let x := (scale v a).1
    let y := (scale x b).1
    let t := (scoreBits m rs xs j i es).1
    have one := Within.single (step:=next)
    have l := (one (.score (e::es),k)).seq (multiplier m rs xs j i e.1 (.second e es::k))
    have r := (one (.coeff a,.second e es::k)).seq (multiplier m rs xs j i e.2 (.read e es a::k))
    have val := (one (.coeff b,.read e es a::k)).seq
      (from_bits m rs xs j i _ _ _ (OperationalTourWinner.read_steps m e.1 e.2 []) (.scaleLeft a b es::k))
    have sx := (one (.value v,.scaleLeft a b es::k)).seq (scaling m rs xs j i v a (.scaleRight b es::k))
    have sy := (one (.value x,.scaleRight b es::k)).seq (scaling m rs xs j i x b (.term es::k))
    have tail := (one (.value y,.term es::k)).seq (ih (.tail y::k))
    have total := (one (.value t,.tail y::k)).seq
      (from_bits m rs xs j i _ _ _ (OperationalTourWinner.sum_steps y t []) k)
    apply ((((((l.seq r).seq val).seq sx).seq sy).seq tail).seq total).mono
    simp only [scoreBits,a,b,v,x,y,t]
    omega
end

def leaf (m : Matrix) (rs : Rows) (xs : Choices) (j : Nat) (es : Edges) : Leaf (Fin 5) Number where
  Memory := Fin 5 × State
  instruction
    | .inl i => .inl (i,.score es,[])
    | .inr (_, .value v,[]) => .inr v
    | .inr (i,s) => .inl (i,step m rs xs j i s)

theorem call (m : Matrix) (rs : Rows) (xs : Choices) (j : Nat) (es : Edges) (i : Fin 5) :
    (leaf m rs xs j es).Call i (scoreBits m rs xs j i es).1 (10*(scoreBits m rs xs j i es).2) := by
  let p := leaf m rs xs j es
  have t := Within.lift (outer:=p.step) (fun s => Operational751Dispatch.Port.work (i,s))
    (by intro ⟨c,k⟩; cases c <;> cases k <;> first | exact Or.inl rfl | exact Or.inr rfl)
    (run m rs xs j i es [])
  have h := ((Within.single (step:=p.step) (.start i)).seq t).seq (Within.single _)
  have pos : 0 < (scoreBits m rs xs j i es).2 := by cases es <;> simp only [scoreBits] <;> omega
  exact h.mono (by omega)

end OperationalAssignmentScore
#print axioms OperationalAssignmentScore.call
