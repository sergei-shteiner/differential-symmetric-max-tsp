import OperationalTrace
import OrdinaryTourBitWork

/-! A closed first-order machine for the tour catalog used by the exact
branch. Lists are immutable cons cells, naturals are unary, and registers
hold references. A transition performs bounded constructor reads and
allocations. No transition calls a production function, recursively scans
a list, compares arbitrary city labels, or reads a reported charge. -/
namespace OperationalTourCatalog
open OperationalTrace
open private prependAll appendLists extendWords words cityEq eraseOne permTest keepTours
  from OrdinaryTourBitWork

abbrev Tour := List Nat
abbrev Tours := List Tour

inductive Frame where
  | prepend (a : Nat) (u : Tour)
  | append (u : Tour)
  | extend (alphabet : Tour)
  | prefixed (ts : Tours) (remaining : Tour)
  | extended (front : Tours)
  | wordFilter (vs : Tour)
  | tryErase (a x : Nat) (xs : Tour)
  | restore (x : Nat)
  | nextCity (xs : Tour)
  | testTail (vs t : Tour) (ts : Tours)
  | keepHead (t : Tour) (ok : Bool)

inductive Control where
  | prep (a : Nat) (ts : Tours)
  | app (xs ys : Tours)
  | ext (ts : Tours) (alphabet : Tour)
  | gen (alphabet : Tour) (n : Nat)
  | same (a b : Nat)
  | erase (a : Nat) (xs : Tour)
  | perm (xs ys : Tour)
  | keep (vs : Tour) (ts : Tours)
  | table (ts : Tours)
  | flag (b : Bool)
  | erased (xs : Option Tour)
  | range (n : Nat) (acc : Tour)
  | size (vs todo : Tour) (acc : Nat)
  | halt (ts : Tours)
  | invalid

abbrev State := Control × List Frame

def step : State → State
  | (.prep _ [], k) => (.table [], k)
  | (.prep a (u::us), k) => (.prep a us, .prepend a u :: k)
  | (.app [] ys, k) => (.table ys, k)
  | (.app (u::us) ys, k) => (.app us ys, .append u :: k)
  | (.ext _ [], k) => (.table [], k)
  | (.ext ts (a::as), k) => (.prep a ts, .prefixed ts as :: k)
  | (.gen _ 0, k) => (.table [[]], k)
  | (.gen al (i+1), k) => (.gen al i, .extend al :: k)
  | (.same 0 0, k) => (.flag true, k)
  | (.same 0 (_+1), k) | (.same (_+1) 0, k) => (.flag false, k)
  | (.same (a+1) (b+1), k) => (.same a b, k)
  | (.erase _ [], k) => (.erased none, k)
  | (.erase a (x::xs), k) => (.same a x, .tryErase a x xs :: k)
  | (.perm [] [], k) => (.flag true, k)
  | (.perm [] (_::_), k) => (.flag false, k)
  | (.perm (a::as) ys, k) => (.erase a ys, .nextCity as :: k)
  | (.keep _ [], k) => (.table [], k)
  | (.keep vs (t::ts), k) => (.perm t vs, .testTail vs t ts :: k)
  | (.flag true, .tryErase _ _ xs :: k) => (.erased (some xs), k)
  | (.flag false, .tryErase a x xs :: k) => (.erase a xs, .restore x :: k)
  | (.erased none, .restore _ :: k) => (.erased none, k)
  | (.erased (some xs), .restore x :: k) => (.erased (some (x::xs)), k)
  | (.erased none, .nextCity _ :: k) => (.flag false, k)
  | (.erased (some ys), .nextCity xs :: k) => (.perm xs ys, k)
  | (.flag b, .testTail vs t ts :: k) => (.keep vs ts, .keepHead t b :: k)
  | (.table out, .keepHead t true :: k) => (.table (t::out), k)
  | (.table out, .keepHead _ false :: k) => (.table out, k)
  | (.table out, .prepend a u :: k) => (.table ((a::u)::out), k)
  | (.table out, .append u :: k) => (.table (u::out), k)
  | (.table out, .extend al :: k) => (.ext out al, k)
  | (.table out, .prefixed ts rest :: k) => (.ext ts rest, .extended out :: k)
  | (.table out, .extended front :: k) => (.app front out, k)
  | (.table out, .wordFilter vs :: k) => (.keep vs out, k)
  | (.table out, []) => (.halt out, [])
  | (.range (n+1) xs, k) => (.range n (n::xs), k)
  | (.range 0 xs, k) => (.size xs xs 0, k)
  | (.size vs [] len, k) => (.gen vs len, .wordFilter vs :: k)
  | (.size vs (_::xs) len, k) => (.size vs xs (len+1), k)
  | (.halt out, _) => (.halt out, [])
  | _ => (.invalid, [])

abbrev Run (a b : Control) (k l : List Frame) (bound : Nat) :=
  Within step (a,k) (b,l) bound

private theorem hop {a b : State} (h : step a = b) : Within step a b 1 := Within.one h

private theorem push (s : State) {t : State} {b : Nat} (h : Within step (step s) t b) :
    Within step s t (1+b) := (Within.single s).seq h

private theorem next (s : State) : Within step s (step s) 1 := Within.single s

private theorem prep (a : Nat) (ts : Tours) (k : List Frame) :
    Run (.prep a ts) (.table (prependAll a ts).1) k k (3*(prependAll a ts).2) := by
  induction ts generalizing k with
  | nil => exact (next _).mono (by change 1 ≤ 3; decide)
  | cons u us ih =>
    have h := push (.prep a (u::us),k) (ih (.prepend a u :: k))
    apply (h.seq (next _)).mono
    simp only [prependAll]; omega

private theorem app (xs ys : Tours) (k : List Frame) :
    Run (.app xs ys) (.table (appendLists xs ys).1) k k (3*(appendLists xs ys).2) := by
  induction xs generalizing k with
  | nil => exact (next _).mono (by change 1 ≤ 3; decide)
  | cons u us ih =>
    have h := push (.app (u::us) ys,k) (ih (.append u :: k))
    apply (h.seq (next _)).mono
    simp only [appendLists]; omega

private theorem ext (ts : Tours) (al : Tour) (k : List Frame) :
    Run (.ext ts al) (.table (extendWords ts al).1) k k (3*(extendWords ts al).2) := by
  induction al generalizing k with
  | nil => exact (next _).mono (by change 1 ≤ 3; decide)
  | cons a as ih =>
    let front := prependAll a ts
    let tail := extendWords ts as
    have h := push (.ext ts (a::as),k) (prep a ts (.prefixed ts as :: k))
    have g := push (.table front.1,.prefixed ts as :: k) (ih (.extended front.1 :: k))
    have j := push (.table tail.1,.extended front.1 :: k) (app front.1 tail.1 k)
    apply ((h.seq g).seq j).mono
    simp only [extendWords, front, tail]; omega

private theorem gen (al : Tour) (n : Nat) (k : List Frame) :
    Run (.gen al n) (.table (words al n).1) k k (3*(words al n).2) := by
  induction n generalizing k with
  | zero => exact (next _).mono (by change 1 ≤ 6; decide)
  | succ n ih =>
    have h := push (.gen al (n+1),k) (ih (.extend al :: k))
    have g := push (.table (words al n).1,.extend al :: k) (ext (words al n).1 al k)
    apply (h.seq g).mono
    simp only [words]; omega

private theorem same (a b : Nat) (k : List Frame) :
    Run (.same a b) (.flag (cityEq a b).1) k k (3*(cityEq a b).2) := by
  induction a generalizing b with
  | zero => cases b <;> exact (next _).mono (by change 1 ≤ 6; decide)
  | succ a ih =>
    cases b with
    | zero => exact (next _).mono (by change 1 ≤ 6; decide)
    | succ b =>
      apply (push (.same (a+1) (b+1),k) (ih b)).mono
      simp only [cityEq]; omega

private theorem erase (a : Nat) (xs : Tour) (k : List Frame) :
    Run (.erase a xs) (.erased (eraseOne a xs).1) k k (3*(eraseOne a xs).2) := by
  induction xs generalizing k with
  | nil => exact (next _).mono (by change 1 ≤ 3; decide)
  | cons x xs ih =>
    have h := push (.erase a (x::xs),k) (same a x (.tryErase a x xs :: k))
    cases eq : (cityEq a x).1 with
    | true =>
      rw [eq] at h
      simp only [eraseOne,eq,if_true]
      exact (h.seq (next _)).mono (by omega)
    | false =>
      rw [eq] at h
      have g := push (.flag false,.tryErase a x xs :: k) (ih (.restore x :: k))
      cases out : (eraseOne a xs).1 with
      | none =>
        rw [out] at g
        simp only [eraseOne,eq,Bool.false_eq_true,if_false,out,Option.map_none]
        exact ((h.seq g).seq (next _)).mono (by omega)
      | some zs =>
        rw [out] at g
        simp only [eraseOne,eq,Bool.false_eq_true,if_false,out,Option.map_some]
        exact ((h.seq g).seq (next _)).mono (by omega)

private theorem perm (xs ys : Tour) (k : List Frame) :
    Run (.perm xs ys) (.flag (permTest xs ys).1) k k (3*(permTest xs ys).2) := by
  induction xs generalizing ys k with
  | nil => cases ys <;> exact (next _).mono (by change 1 ≤ 6; decide)
  | cons a xs ih =>
    have h := push (.perm (a::xs) ys,k) (erase a ys (.nextCity xs :: k))
    cases eq : (eraseOne a ys).1 with
    | none =>
      rw [eq] at h
      simp only [permTest,eq]
      exact (h.seq (next _)).mono (by omega)
    | some zs =>
      rw [eq] at h
      have g := push (.erased (some zs),.nextCity xs :: k) (ih zs k)
      simp only [permTest,eq]
      exact (h.seq g).mono (by omega)

private theorem keep (vs : Tour) (ts : Tours) (k : List Frame) :
    Run (.keep vs ts) (.table (keepTours vs ts).1) k k (3*(keepTours vs ts).2) := by
  induction ts generalizing k with
  | nil => exact (next _).mono (by change 1 ≤ 3; decide)
  | cons t ts ih =>
    have h := push (.keep vs (t::ts),k) (perm t vs (.testTail vs t ts :: k))
    cases eq : (permTest t vs).1 with
    | false =>
      have g := push (.flag false,.testTail vs t ts :: k) (ih (.keepHead t false :: k))
      rw [eq] at h
      simp only [keepTours,eq,Bool.false_eq_true,if_false]
      exact ((h.seq g).seq (next _)).mono (by omega)
    | true =>
      have g := push (.flag true,.testTail vs t ts :: k) (ih (.keepHead t true :: k))
      rw [eq] at h
      simp only [keepTours,eq,if_true]
      exact ((h.seq g).seq (next _)).mono (by omega)

private theorem size (vs todo : Tour) (acc : Nat) (k : List Frame) :
    Run (.size vs todo acc) (.gen vs (acc+todo.length)) k (.wordFilter vs :: k)
      (todo.length+1) := by
  induction todo generalizing acc with
  | nil => simpa only [List.length_nil,Nat.add_zero] using next (.size vs [] acc,k)
  | cons x xs ih =>
    simpa only [List.length_cons,Nat.add_assoc,Nat.add_comm 1,Nat.add_left_comm]
      using push (.size vs (x::xs) acc,k) (ih (acc+1))

private theorem range (n : Nat) (xs : Tour) (k : List Frame) :
    let vs := List.range n ++ xs
    Run (.range n xs) (.size vs vs 0) k k (n+1) := by
  induction n generalizing xs with
  | zero => exact next _
  | succ n ih =>
    have h := push (.range (n+1) xs,k) (ih (n::xs))
    simpa [List.range_succ,List.append_assoc,Nat.add_comm 1] using h

/-- Starting with the city count alone, enumerate exactly the same ordered
catalog of tours as the production exact solver. This includes constructing
the range, visiting the full word tree, and testing every word. -/
theorem catalog_steps (n : Nat) :
    let vs := List.range n
    Within step (.range n [],[]) (.halt (OrdinaryTourBitWork.catalog vs).1,[])
      (3*(OrdinaryTourBitWork.catalog vs).2 + 3*(n+1)) := by
  let vs := List.range n
  let ws := words vs vs.length
  have h : Run (.range n []) (.size vs vs 0) [] [] (n+1) := by simpa [vs] using range n [] []
  have g : Run (.size vs vs 0) (.gen vs vs.length) [] [.wordFilter vs] (n+1) := by
    simpa [vs] using size vs vs 0 []
  have j := gen vs vs.length [.wordFilter vs]
  have z := push (.table ws.1,[.wordFilter vs]) (keep vs ws.1 [])
  apply ((((h.seq g).seq j).seq z).seq (next _)) |>.mono
  simp only [OrdinaryTourBitWork.catalog,vs,ws]
  omega

end OperationalTourCatalog
#print axioms OperationalTourCatalog.catalog_steps
