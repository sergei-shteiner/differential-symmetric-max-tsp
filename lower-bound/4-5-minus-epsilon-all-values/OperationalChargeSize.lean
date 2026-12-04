import Operational751Dispatch

/-! On every matrix with at least two serialized cells, the source
denominator-clearing charge dominates the encoded payload up to a constant.
The two-cell condition matters: a lone denominator need never be read. -/
namespace OperationalChargeSize
open RationalBitPreparation (Word Fraction multiply product clearRows inputVolume)
open OrdinaryRationalExactWork (Input Represents payload prepare)
open RationalInput (Instance)
open private splitInput split_spec matrix from OrdinaryRationalExactWork
open private below from Differential751Program
open Differential751Program (parameter)
open TourAlgorithm (cutoff)

private def digits (f : Fraction → Word) : List Fraction → Nat
  | [] => 0
  | x::xs => (f x).length + digits f xs

private theorem mul_low (w v : Word) : w.length ≤ (multiply w v).2 := by
  induction w with
  | nil => exact Nat.zero_le _
  | cons b xs ih => cases b <;> simp [multiply] <;> omega

private theorem head_low (w : Word) (xs : List Word) : w.length ≤ (product (w::xs)).2 := by
  have := mul_low w (product xs).1
  simp only [product]; omega

private theorem den_low (xs : List Fraction) :
    digits Fraction.den xs ≤ (product (xs.map Fraction.den)).2 := by
  induction xs with
  | nil => exact Nat.zero_le _
  | cons x xs ih =>
    have := mul_low x.den (product (xs.map Fraction.den)).1
    simp only [digits,List.map_cons,product]; omega

private theorem numerators (pre : List Word) (xs : List Fraction) :
    digits Fraction.num xs ≤ (clearRows pre xs).2 := by
  induction xs generalizing pre with
  | nil => exact Nat.zero_le _
  | cons x xs ih =>
    have head := head_low x.num (pre++xs.map Fraction.den)
    have tail := ih (x.den::pre)
    simp only [digits,clearRows]; omega

private theorem cellcount (pre : List Word) (xs : List Fraction) : xs.length ≤ (clearRows pre xs).2 := by
  induction xs generalizing pre with
  | nil => exact Nat.zero_le _
  | cons x xs ih =>
    have t := ih (x.den::pre); simp only [List.length_cons,clearRows]; omega

private theorem den_first (a b : Fraction) (xs : List Fraction) :
    a.den.length ≤ (clearRows [a.den] (b::xs)).2 := by
  have h := head_low a.den (xs.map Fraction.den)
  change _ ≤ (product (a.den::xs.map Fraction.den)).2 + _ + 1 + _ + _
  omega

private theorem denominators (a b : Fraction) (xs : List Fraction) :
    digits Fraction.den (a::b::xs) ≤ (clearRows [] (a::b::xs)).2 := by
  have tail := den_low (b::xs)
  have first := den_first a b xs
  change a.den.length+digits Fraction.den (b::xs) ≤
    (product ((b::xs).map Fraction.den)).2+_+1+(clearRows [a.den] (b::xs)).2+_
  omega

private theorem volume (xs : List Fraction) :
    inputVolume xs = digits Fraction.num xs + digits Fraction.den xs + 2*xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [inputVolume,digits,List.length_cons,ih]; omega

theorem clear_size (xs : List Fraction) (two : 2≤xs.length) : inputVolume xs ≤ 4*(clearRows [] xs).2 := by
  cases xs with
  | nil => simp at two
  | cons a xs =>
    cases xs with
    | nil => simp at two
    | cons b xs =>
      rw [volume]
      have h := denominators a b xs
      have n := numerators [] (a::b::xs)
      have c := cellcount [] (a::b::xs)
      omega

theorem prepare_size {n : Nat} (data : Input n) (w : Instance n) (valid : Represents data w) (two : 2≤n) :
    payload data≤4*(prepare data).2 := by
  have num : (data.map Prod.fst).length=n*n := by
    rw [←List.toFinset_card_of_nodup valid.1,valid.2.1]; simp
  have len : 2≤(data.map Prod.snd).length := by
    simp only [List.length_map] at num ⊢
    rw [num]; exact (by nlinarith : 2≤n*n)
  have f := clear_size (data.map Prod.snd) len
  simp only [prepare,split_spec,payload]
  omega

theorem public_size {n : Nat} (data : Input n) (w : Instance n) (valid : Represents data w) (two : 2≤n) :
    payload data≤4*(Differential751Verified.run data).2 := by
  have h := prepare_size data w valid two
  simp only [Differential751Verified.run,Differential751Program.program,Differential751Program.runAt]
  split
  · simp only [OrdinaryRationalExactWork.exact]; omega
  · simp only [CenterResidualGrids.program,CenterResidualGrids.source]; omega

end OperationalChargeSize
#print axioms OperationalChargeSize.public_size
