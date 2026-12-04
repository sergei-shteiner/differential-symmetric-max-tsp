import OrdinaryFactorLocalComplexity
import OperationalTrace

/-! Build the actual dense edge alphabet and its optional choices. The
strict vertex-order test peels unary labels. The evidence stored in a
test control, an edge subtype or a bounded city is erased by Lean. -/
namespace OperationalFactorAlphabet
open OperationalTrace (Within)
open OrdinaryInitialOptimization (EdgeId)
open OrdinaryFactorLocalWork (vertices)
open OrdinaryFactorLocalInput (cell row make join alphabet)
open OrdinaryFactorLocalComplexity (wrap)

inductive Frame (n : Nat) where
  | consVertex (a : Fin n)
  | startRows
  | rowAfter (a : Fin n) (bs : List (Fin n))
  | consEdge (e : EdgeId n)
  | moreRows (right rest : List (Fin n))
  | joinRows (front : List (EdgeId n))
  | setupOptions
  | finish (ids : List (EdgeId n))
  | someEdge (e : EdgeId n)

inductive Control (n : Nat) where
  | start
  | vertices (left : Nat) (bounded : left≤n)
  | nodes (vs : List (Fin n))
  | compare (a b : Fin n) (i j : Nat) (agree : a<b ↔ i<j)
  | tested (o : Option (EdgeId n))
  | row (a : Fin n) (bs : List (Fin n))
  | rows (right left : List (Fin n))
  | join (front tail : List (EdgeId n))
  | edges (out : List (EdgeId n))
  | wrap (ids : List (EdgeId n))
  | opts (out : List (Option (EdgeId n)))
  | done (ids : List (EdgeId n)) (choices : List (Option (EdgeId n)))
  | invalid
abbrev State (n : Nat) := Control n × List (Frame n)

private def afterEdges {n : Nat} (es : List (EdgeId n)) : List (Frame n) → State n
  | .consEdge e::k => (.edges (e::es),k)
  | .moreRows r l::k => (.rows r l,.joinRows es::k)
  | .joinRows r::k => (.join r es,k)
  | .setupOptions::k => (.wrap es,.finish es::k)
  | _ => (.invalid,[])

def step {n : Nat} : State n → State n
  | (.start,k) => (.vertices n le_rfl,.startRows::.setupOptions::k)
  | (.vertices 0 _,k) => (.nodes [],k)
  | (.vertices (l+1) h,k) => (.vertices l (by omega),.consVertex ⟨l,h⟩::k)
  | (.nodes vs,.consVertex a::k) => (.nodes (a::vs),k)
  | (.nodes vs,.startRows::k) => (.rows vs vs,k)
  | (.compare _ _ _ 0 _,k) => (.tested none,k)
  | (.compare a b 0 (_+1) h,k) => (.tested (some ⟨toLex (a,b),h.mpr (by omega)⟩),k)
  | (.compare a b (i+1) (j+1) h,k) => (.compare a b i j (h.trans Nat.succ_lt_succ_iff),k)
  | (.row _ [],k) => (.edges [],k)
  | (.row a (b::bs),k) => (.compare a b a.val b.val Iff.rfl,.rowAfter a bs::k)
  | (.tested none,.rowAfter a bs::k) => (.row a bs,k)
  | (.tested (some e),.rowAfter a bs::k) => (.row a bs,.consEdge e::k)
  | (.rows _ [],k) => (.edges [],k)
  | (.rows right (a::as),k) => (.row a right,.moreRows right as::k)
  | (.join [] ys,k) => (.edges ys,k)
  | (.join (e::es) ys,k) => (.join es ys,.consEdge e::k)
  | (.edges es,k) => afterEdges es k
  | (.wrap [],k) => (.opts [],k)
  | (.wrap (e::es),k) => (.wrap es,.someEdge e::k)
  | (.opts os,.someEdge e::k) => (.opts (some e::os),k)
  | (.opts os,.finish es::k) => (.done es (none::os),k)
  | (.done es os,k) => (.done es os,k)
  | _ => (.invalid,[])

private abbrev Run {n : Nat} (a b : Control n) (k : List (Frame n)) (u : Nat) :=
  Within step (a,k) (b,k) u
private theorem one {n : Nat} (s : State n) : Within step s (step s) 1 := Within.single _

private theorem nodes {n : Nat} (v : Nat) (h : v≤n) (k : List (Frame n)) :
    Run (.vertices v h) (.nodes (vertices n v h).1) k (vertices n v h).2 := by
  induction v generalizing k with
  | zero => exact one _
  | succ v ih =>
    have t := (one (.vertices (v+1) h,k)).seq (ih (by omega) (.consVertex ⟨v,h⟩::k))
    apply (t.seq (Within.single _)).mono
    simp only [vertices]; omega

private theorem compare {n : Nat} (a b : Fin n) (i j : Nat) (agree : a<b ↔ i<j) (k : List (Frame n)) :
    Run (.compare a b i j agree) (.tested (cell a b)) k (i+1) := by
  induction i generalizing j with
  | zero =>
    cases j with
    | zero => simpa only [cell,dif_neg (fun h => (Nat.not_lt_zero _) (agree.mp h))] using one (Control.compare a b 0 0 agree,k)
    | succ j => simpa only [cell,dif_pos (agree.mpr (Nat.zero_lt_succ _))] using one (Control.compare a b 0 (j+1) agree,k)
  | succ i ih =>
    cases j with
    | zero =>
      simp only [cell,dif_neg (fun h => (Nat.not_lt_zero _) (agree.mp h))]
      exact (one _).mono (by omega)
    | succ j =>
      apply ((one (.compare a b (i+1) (j+1) agree,k)).seq (ih j (agree.trans Nat.succ_lt_succ_iff))).mono
      omega

private theorem row_run {n : Nat} (a : Fin n) (bs : List (Fin n)) (k : List (Frame n)) :
    Run (.row a bs) (.edges (row a bs).1) k ((n+3)*(row a bs).2) := by
  induction bs generalizing k with
  | nil => exact (one _).mono (by simp [row])
  | cons b bs ih =>
    have h := (one (.row a (b::bs),k)).seq (compare a b a.val b.val Iff.rfl (.rowAfter a bs::k))
    cases e : cell a b with
    | none =>
      rw [e] at h
      simp only [row,e,Option.elim_none]
      apply ((h.seq (Within.single _)).seq (ih k)).mono
      have := a.isLt
      simp only [Nat.mul_add]; omega
    | some edge =>
      rw [e] at h
      simp only [row,e,Option.elim_some]
      have r := (h.seq (Within.single _)).seq (ih (.consEdge edge::k))
      apply (r.seq (Within.single _)).mono
      have := a.isLt
      simp only [Nat.mul_add]; omega

private theorem join_run {n : Nat} (es ys : List (EdgeId n)) (k : List (Frame n)) :
    Run (.join es ys) (.edges (join es ys).1) k (join es ys).2 := by
  induction es generalizing k with
  | nil => exact one _
  | cons e es ih =>
    have t := (one (.join (e::es) ys,k)).seq (ih (.consEdge e::k))
    apply (t.seq (Within.single _)).mono
    simp only [join]; omega

private theorem rows {n : Nat} (r l : List (Fin n)) (k : List (Frame n)) :
    Run (.rows r l) (.edges (make r l).1) k ((n+3)*(make r l).2) := by
  induction l generalizing k with
  | nil => exact (one _).mono (by simp [make])
  | cons a xs ih =>
    have u := (one (.rows r (a::xs),k)).seq (row_run a r (.moreRows r xs::k))
    have v := (u.seq (Within.single _)).seq (ih (.joinRows (row a r).1::k))
    apply ((v.seq (Within.single _)).seq (join_run _ _ k)).mono
    have := Nat.le_mul_of_pos_left (join (row a r).1 (make r xs).1).2 (by omega : 0<n+3)
    simp only [make,Nat.mul_add]; omega

private theorem options {n : Nat} (xs : List (EdgeId n)) (k : List (Frame n)) :
    Run (.wrap xs) (.opts (wrap xs).1) k (wrap xs).2 := by
  induction xs generalizing k with
  | nil => exact one _
  | cons e es ih =>
    have t := (one (.wrap (e::es),k)).seq (ih (.someEdge e::k))
    apply (t.seq (Within.single _)).mono
    simp only [wrap]; omega

theorem setup (n : Nat) :
    Run (.start : Control n) (.done (alphabet n).1 (none::(wrap (alphabet n).1).1)) []
      ((n+3)*((alphabet n).2+(wrap (alphabet n).1).2+2)) := by
  let vs := (vertices n n le_rfl).1
  let ids := (make vs vs).1
  have v := (one (Control.start (n:=n),[])).seq (nodes n le_rfl [.startRows,.setupOptions])
  have e := (v.seq (Within.single _)).seq (rows vs vs [.setupOptions])
  have o := (e.seq (Within.single _)).seq (options ids [.finish ids])
  apply (o.seq (Within.single _)).mono
  have := Nat.le_mul_of_pos_left (vertices n n le_rfl).2 (by omega : 0<n+3)
  have := Nat.le_mul_of_pos_left (wrap ids).2 (by omega : 0<n+3)
  simp only [alphabet,Nat.mul_add]; dsimp only [vs,ids] at *; omega

end OperationalFactorAlphabet
#print axioms OperationalFactorAlphabet.setup
