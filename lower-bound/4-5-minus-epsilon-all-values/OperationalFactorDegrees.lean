import OperationalTrace
import OrdinaryFactorLocalWork

/-! Independently count the endpoints incident to each city, and compare the
degree to the capacity. Input edge endpoints have unary labels in [0,n). -/
namespace OperationalFactorDegrees
open OperationalTrace (Within)
open OrdinaryInitialOptimization (EdgeId complete)
open OrdinaryDual (degreeAt)
open OrdinaryFactorLocalWork (checkDegrees vertices tally)

abbrev Edges (n : Nat) := List (EdgeId n)
inductive Frame (n : Nat) where
  | rightEnd (v other acc : Nat) (tail : Edges n)
  | counted (v acc : Nat) (tail : Edges n)
  | limit (cap : Nat) (es : Edges n) (remaining : Nat)
  | nextVertex (cap : Nat) (es : Edges n) (remaining : Nat)

inductive Control (n : Nat) where
  | equal (a b : Nat)
  | le (a b : Nat)
  | degree (v : Nat) (es : Edges n) (acc : Nat)
  | vertices (cap : Nat) (es : Edges n) (count : Nat)
  | number (v : Nat)
  | flag (b : Bool)
  | invalid
abbrev State (n : Nat) := Control n × List (Frame n)

private def inc (a : Nat) (b : Bool) := if b then a+1 else a
def step {n : Nat} : State n → State n
  | (.equal 0 0,k) => (.flag true,k)
  | (.equal (_+1) 0,k) | (.equal 0 (_+1),k) => (.flag false,k)
  | (.equal (a+1) (b+1),k) => (.equal a b,k)
  | (.le 0 _,k) => (.flag true,k)
  | (.le (_+1) 0,k) => (.flag false,k)
  | (.le (a+1) (b+1),k) => (.le a b,k)
  | (.degree _ [] acc,k) => (.number acc,k)
  | (.degree v (e::es) acc,k) => (.equal v ((complete n).left e).val,
      .rightEnd v ((complete n).right e).val acc es :: k)
  | (.flag b,.rightEnd v other acc es :: k) => (.equal v other,.counted v (inc acc b) es :: k)
  | (.flag b,.counted v acc es :: k) => (.degree v es (inc acc b),k)
  | (.vertices _ _ 0,k) => (.flag true,k)
  | (.vertices cap es (q+1),k) => (.degree q es 0,.limit cap es q :: k)
  | (.number d,.limit cap es q :: k) => (.le d cap,.nextVertex cap es q :: k)
  | (.flag ok,.nextVertex cap es q :: k) => if ok then (.vertices cap es q,k) else (.flag false,k)
  | (.flag b,[]) => (.flag b,[])
  | (.number x,[]) => (.number x,[])
  | _ => (.invalid,[])

private abbrev Run {n : Nat} (a b : Control n) (k : List (Frame n)) (u : Nat) :=
  Within step (a,k) (b,k) u
private abbrev next {n : Nat} (s : State n) := Within.single (step:=step) s
private theorem push {n : Nat} (s : State n) {b : State n} {u : Nat} (h : Within step (step s) b u) :
    Within step s b (u+1) := Within.enter h

private theorem eq_steps {n : Nat} (a b : Nat) (k : List (Frame n)) :
    Run (.equal a b) (.flag (decide (a=b))) k (a+1) := by
  induction a generalizing b with
  | zero => cases b <;> exact next _
  | succ a ih =>
    cases b with
    | zero => exact (next _).mono (by omega)
    | succ b => simpa only [Nat.succ.injEq] using push (.equal (a+1) (b+1),k) (ih b)

private theorem le_steps {n : Nat} (a b : Nat) (k : List (Frame n)) :
    Run (.le a b) (.flag (decide (a≤b))) k (a+1) := by
  induction a generalizing b with
  | zero => rw [decide_eq_true (Nat.zero_le b)]; exact next _
  | succ a ih =>
    cases b with
    | zero => exact (next _).mono (by omega)
    | succ b => simpa only [Nat.succ_le_succ_iff] using push (.le (a+1) (b+1),k) (ih b)

private abbrev deg {n : Nat} (v : Fin n) (es : Edges n) := (tally (degreeAt (complete n) v) 12 es).1

private theorem degree_size {n : Nat} (v : Fin n) (es : Edges n) : deg v es ≤ 2*es.length := by
  induction es with
  | nil => exact Nat.le_refl _
  | cons e es ih =>
    have two : degreeAt (complete n) v e ≤ 2 := by unfold degreeAt; split <;> split <;> decide
    change degreeAt (complete n) v e + deg v es ≤ _
    simp only [List.length_cons]; omega

private theorem inc_eq {n : Nat} (v : Fin n) (e : EdgeId n) (acc : Nat) :
    inc (inc acc (decide (v.val=((complete n).left e).val))) (decide (v.val=((complete n).right e).val)) =
      acc + degreeAt (complete n) v e := by
  simp only [inc,degreeAt,decide_eq_true_eq,Fin.val_inj]
  split <;> split <;> omega

private theorem degree_steps {n : Nat} (v : Fin n) (es : Edges n) (acc : Nat) (k : List (Frame n)) :
    Run (.degree v.val es acc) (.number (acc+deg v es)) k ((2*n+8)*es.length+1) := by
  induction es generalizing acc k with
  | nil => exact next _
  | cons e es ih =>
    let l := ((complete n).left e).val
    let r := ((complete n).right e).val
    let lhit := decide (v.val=l)
    let rhit := decide (v.val=r)
    have a := push (.degree v.val (e::es) acc,k)
      (eq_steps v.val l (.rightEnd v.val r acc es :: k))
    have b := push (.flag lhit,.rightEnd v.val r acc es :: k)
      (eq_steps v.val r (.counted v.val (inc acc lhit) es :: k))
    have c := push (.flag rhit,.counted v.val (inc acc lhit) es :: k)
      (ih (inc (inc acc lhit) rhit) k)
    have z := (a.seq b).seq c
    change Run _ (.number ((inc (inc acc lhit) rhit)+deg v es)) _ _ at z
    rw [show inc (inc acc lhit) rhit = acc + degreeAt (complete n) v e from inc_eq v e acc] at z
    change Run _ (.number (acc + (degreeAt (complete n) v e + deg v es))) _ _
    rw [←Nat.add_assoc]
    apply z.mono
    simp only [List.length_cons,Nat.mul_succ]
    have := v.isLt; omega

def perVertex (n m : Nat) := (2*n+8)*m+2*m+12

theorem vertices_steps {n : Nat} (cap : Nat) (es : Edges n) (l : Nat) (valid : l ≤ n)
    (k : List (Frame n)) :
    Run (.vertices cap es l) (.flag (checkDegrees cap es (vertices n l valid).1).1) k
      (l*perVertex n es.length+1) := by
  induction l with
  | zero => simpa only [Nat.zero_mul] using next (Control.vertices cap es 0,k)
  | succ l ih =>
    let v : Fin n := ⟨l,valid⟩
    let d := deg v es
    have a := push (.vertices cap es (l+1),k)
      (degree_steps v es 0 (.limit cap es l :: k))
    simp only [Nat.zero_add] at a
    have b := a.seq (push (.number d,.limit cap es l :: k)
      (le_steps d cap (.nextVertex cap es l :: k)))
    have sz : d ≤ 2*es.length := degree_size v es
    cases dec : decide (d≤cap) with
    | false =>
      rw [dec] at b
      change Run _ (.flag (decide (d≤cap) && _)) _ _
      rw [dec,Bool.false_and]
      apply (b.seq (next _)).mono
      simp only [Nat.succ_mul,perVertex]; omega
    | true =>
      rw [dec] at b
      change Run _ (.flag (decide (d≤cap) && _)) _ _
      rw [dec,Bool.true_and]
      apply (b.seq (push (.flag true,.nextVertex cap es l :: k) (ih (by omega)))).mono
      simp only [Nat.succ_mul,perVertex]; omega

end OperationalFactorDegrees
#print axioms OperationalFactorDegrees.vertices_steps
