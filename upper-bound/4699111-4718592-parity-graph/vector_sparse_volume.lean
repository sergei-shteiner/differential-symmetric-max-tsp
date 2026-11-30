import Std

namespace SimplexVolume

/-- Counts of words of each Hamming weight, by appending one bit. -/
def weightCounts : Nat → List Nat
  | 0 => [1]
  | n+1 =>
    let a := weightCounts n
    List.zipWith Nat.add (0::a) (a++[0])

/-- Sum of the certified counts of words outside every Hamming ball of a
given radius. The sole code parameter used in this lower bound is its size. -/
def totalDistanceLower (k codeSize : Nat) : Nat :=
  let words := 2^k
  ((weightCounts k).foldl (fun (volume,acc) count =>
    let newVolume := volume + count
    (newVolume, acc + (words - codeSize*newVolume))) (0,0)).2

theorem k255 : 10385*2^255 < 100*totalDistanceLower 255 256 := by native_decide
theorem k1023 : 2288*2^1023 < 5*totalDistanceLower 1023 1024 := by native_decide
theorem k2047 : 94299*2^2047 < 100*totalDistanceLower 2047 2048 := by native_decide

end SimplexVolume
