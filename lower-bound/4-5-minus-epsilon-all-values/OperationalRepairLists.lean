import OperationalRepairMachine

namespace OperationalRepairMachine
open OperationalTrace (Within)
open OrdinaryTourBitWork (Matrix read)
open CenterBitDistances (Number lessEq zero)
open OrdinaryRepairBitWork (sign)
open private negClip reverseTo peel edges rangeFrom lengthBits from OrdinaryRepairBitWork
open private cityEq eraseOne permTest from OrdinaryTourBitWork
open OrdinaryFactorLocalInput (join)

def one (a : Control) (k : List Frame) : Within step (a,k) (step (a,k)) 1 := Within.single _

theorem sign_run (m : Matrix) (i j : Nat) (k : List Frame) :
    Run (.sign m i j) (.flag (sign m i j).1) k (4*(sign m i j).2) := by
  let v := (read m i j).1
  have r := (one (.sign m i j) k).seq (read_run m i j (.checkSign::k))
  apply ((r.seq (Within.single _)).seq (less_run zero v k)).mono
  simp only [sign,v,Nat.mul_add]; omega

theorem clip_run (m : Matrix) (e : Edge) (k : List Frame) :
    Run (.negPrice m e) (.prices (negClip m e).1) k (4*(negClip m e).2) := by
  rcases e with ⟨i,j⟩
  let v := (read m i j).1
  have r := (one (.negPrice m (i,j)) k).seq (read_run m i j (.checkClip::k))
  have s := (r.seq (Within.single _)).seq (less_run zero v (.clipValue v::k))
  have z := s.seq (Within.single _)
  simp only [negClip]
  apply z.mono
  simp only [v,Nat.mul_add]; omega

theorem eq_run (a b : Nat) (k : List Frame) :
    Run (.eqCity a b) (.flag (cityEq a b).1) k (cityEq a b).2 := by
  induction a generalizing b with
  | zero => cases b <;> exact (one _ _).mono (by change 1≤2; decide)
  | succ a ih =>
    cases b with
    | zero => exact (one _ _).mono (by change 1≤2; decide)
    | succ b =>
      apply ((one (.eqCity (a+1) (b+1)) k).seq (ih b)).mono
      simp only [cityEq]; omega

theorem unary_run (a b : Nat) (k : List Frame) :
    Run (.eqCity a b) (.flag (OrdinaryRoundedTableWork.unaryEq a b).1) k
      (OrdinaryRoundedTableWork.unaryEq a b).2 := by
  induction a generalizing b with
  | zero => cases b <;> exact (one _ _).mono (by change 1≤2; decide)
  | succ a ih =>
    cases b with
    | zero => exact (one _ _).mono (by change 1≤2; decide)
    | succ b =>
      apply ((one (.eqCity (a+1) (b+1)) k).seq (ih b)).mono
      simp only [OrdinaryRoundedTableWork.unaryEq]; omega

theorem join_run (xs ys : Cities) (k : List Frame) :
    Run (.join xs ys) (.cities (join xs ys).1) k (join xs ys).2 := by
  induction xs generalizing k with
  | nil => exact one _ _
  | cons a xs ih =>
    have t := (one (.join (a::xs) ys) k).seq (ih (.consCity a::k))
    apply (t.seq (Within.single _)).mono
    simp only [join]; omega

theorem reverse_run (xs acc : Cities) (k : List Frame) :
    Run (.reverse xs acc) (.cities (reverseTo xs acc).1) k (reverseTo xs acc).2 := by
  induction xs generalizing acc with
  | nil => exact one _ _
  | cons a xs ih =>
    apply ((one (.reverse (a::xs) acc) k).seq (ih (a::acc))).mono
    simp only [reverseTo]; omega

theorem peel_run (xs : Cities) (k : List Frame) :
    Run (.peel xs) (.peeled (peel xs).1) k (peel xs).2 := by
  induction xs generalizing k with
  | nil => exact one _ _
  | cons a xs ih =>
    cases xs with
    | nil => exact (one _ _).mono (by change 1≤3; decide)
    | cons b ys =>
      have t := (one (.peel (a::b::ys)) k).seq (ih (.peelCons a::k))
      have z := t.seq (Within.single _)
      simp only [peel]
      apply z.mono
      omega

theorem edges_run (xs : Cities) (k : List Frame) :
    Run (.edges xs) (.edgeList (edges xs).1) k (edges xs).2 := by
  induction xs generalizing k with
  | nil => exact (one _ _).mono (by change 1≤2; decide)
  | cons a xs ih =>
    cases xs with
    | nil => exact (one _ _).mono (by change 1≤2; decide)
    | cons b ys =>
      have t := (one (.edges (a::b::ys)) k).seq (ih (.edgeCons (a,b)::k))
      have z := t.seq (Within.single _)
      simp only [edges]
      apply z.mono
      omega

theorem range_run (s n : Nat) (k : List Frame) :
    Run (.range s n) (.cities (rangeFrom s n).1) k (rangeFrom s n).2 := by
  induction n generalizing s k with
  | zero => exact one _ _
  | succ n ih =>
    have t := (one (.range s (n+1)) k).seq (ih (s+1) (.consCity s::k))
    apply (t.seq (Within.single _)).mono
    simp only [rangeFrom]; omega

theorem length_run (xs : Cities) (acc : Nat) (k : List Frame) :
    Run (.len xs acc) (.count (acc+(lengthBits xs).1)) k (lengthBits xs).2 := by
  induction xs generalizing acc with
  | nil => exact one _ _
  | cons x xs ih =>
    have q := (one (.len (x::xs) acc) k).seq (ih (acc+1))
    have same : acc+1+(lengthBits xs).1=acc+((lengthBits xs).1+1) := by omega
    rw [same] at q
    apply q.mono
    simp only [lengthBits]; omega

theorem erase_run (a : Nat) (xs : Cities) (k : List Frame) :
    Run (.erase a xs) (.optCities (eraseOne a xs).1) k (eraseOne a xs).2 := by
  induction xs generalizing k with
  | nil => exact one _ _
  | cons x xs ih =>
    have t := (one (.erase a (x::xs)) k).seq (eq_run a x (.eraseTest a x xs::k))
    cases h : (cityEq a x).1 with
    | true =>
      rw [h] at t
      simp only [eraseOne,h,if_true]
      exact (t.seq (Within.single _)).mono (by omega)
    | false =>
      rw [h] at t
      simp only [eraseOne,h,Bool.false_eq_true,if_false]
      have r := (t.seq (Within.single _)).seq (ih (.eraseCons x::k))
      have z := r.seq (Within.single _)
      apply z.mono
      omega

theorem permutation_run (xs ys : Cities) (k : List Frame) :
    Run (.perm xs ys) (.flag (permTest xs ys).1) k (permTest xs ys).2 := by
  induction xs generalizing ys with
  | nil => exact (one _ _).mono (by change 1≤2; decide)
  | cons a xs ih =>
    have t := (one (.perm (a::xs) ys) k).seq (erase_run a ys (.permRest xs::k))
    cases h : (eraseOne a ys).1 with
    | none =>
      rw [h] at t
      simp only [permTest,h]
      exact (t.seq (Within.single _)).mono (by omega)
    | some zs =>
      rw [h] at t
      simp only [permTest,h]
      exact ((t.seq (Within.single _)).seq (ih zs)).mono (by omega)

end OperationalRepairMachine
#print axioms OperationalRepairMachine.permutation_run
