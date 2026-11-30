import WheelEntropy

/-! Integer certificates for the density-32/5 wheel. The common denominator
D converts each rational transfer matrix to a matrix of natural numbers.
The matching regime is split at 1/64 of all checker vertices. -/

namespace Wheel64

open WheelEntropy (M times reduce smallProduct scale spectralScale)

inductive Regime where | plain | low | high deriving DecidableEq

structure Row where
  left : Nat × Nat
  right : Nat × Nat
  regime : Regime
  k : Nat
  t : Nat
  y : Nat
  z : Nat
  tilt : Nat
  vector : Nat
  bound : Nat

def rows : List Row := [
  ⟨(1,10000),(1,1000),.plain,4,117110,17623,167505,1000000,1467592,1001377790⟩,
  ⟨(1,1000),(1,100),.plain,4,183086,55834,241680,1000000,1794914,1012622196⟩,
  ⟨(1,100),(1,10),.plain,4,278701,177801,341197,1000000,2366523,1117899163⟩,
  ⟨(1,10),(1,4),.plain,4,381996,452258,448885,1000000,3121158,1886026463⟩,
  ⟨(1,4),(39,100),.plain,3,459691,674276,617043,1000000,2170761,3426351066⟩,
  ⟨(39,100),(43,100),.low,2,512856,828622,758053,474600,1623778,6152891223⟩,
  ⟨(39,100),(43,100),.high,2,492170,824713,750464,1000000,1660867,4533673354⟩,
  ⟨(43,100),(9,20),.low,1,528441,882928,870931,416886,1221850,6862515260⟩,
  ⟨(43,100),(9,20),.high,1,504023,879518,866925,1000000,1237245,4683849702⟩,
  ⟨(9,20),(1,2),.low,0,537568,949655,991673,386789,955172,7810519942⟩,
  ⟨(9,20),(37,80),.high,1,504676,910808,870921,1000000,1274115,4979107993⟩,
  ⟨(37,80),(19,40),.high,0,511067,935332,991917,1000000,943343,4899250434⟩,
  ⟨(19,40),(1,2),.high,0,510832,973640,996772,1000000,976974,5202272055⟩]

def gaps : List Nat := [6,5,6,5,5]

/-- u=(t/scale)^4 and h=k/4. In the high regime the two
off-diagonal entries for ordinary gaps gain a factor 961/1024. -/
def spectral (r : Row) : Bool :=
  let s := scale
  let t := r.t
  let z := r.z
  let k := r.k
  let g := if r.regime = .high then 961 else 1024
  let D := 1024*s^5*t^4
  let A : M := ⟨D, z*t^8*g, s*t^8*g, 1024*s^4*z*t^4⟩
  let B : M := ⟨D, 1024*z*t^(8-k)*s^k, 1024*t^(8-k)*s^(k+1),
    1024*z*s^(4+k)*t^(4-k)⟩
  let matrices := gaps.flatMap (fun n => B :: List.replicate (n-1) A)
  let P := matrices.foldl times ⟨1,0,0,1⟩
  decide (0 < r.vector ∧ 0 < r.bound ∧ 0 < t ∧ t < s ∧
    0 < z ∧ 0 < r.y ∧ k ≤ 4 ∧ 0 < r.tilt ∧ r.tilt ≤ s ∧
    (r.regime = .low ∨ r.tilt = s) ∧
    spectralScale*(P.a*s + P.b*r.vector) ≤ r.bound*D^27*s ∧
    spectralScale*(P.c*s + P.d*r.vector) ≤ r.bound*D^27*r.vector)

/-- Exponentiate F(x) after clearing the denominators 54, 64 (if used)
and b. Compare the resulting product to one by exact integer arithmetic. -/
def endpoint (r : Row) (x : Nat × Nat) : Bool :=
  let (a,b) := x
  let s := scale
  let common := if r.regime = .low then 1728 else 54
  let w := common*b/(common.gcd b)
  let matchNum := s^6 + 2*r.t^4*r.tilt*r.y + s^4*r.y^2
  decide (0 < a ∧ a < b ∧ 0 < w ∧ w%54 = 0 ∧ w%b = 0 ∧
    (r.regime ≠ .low ∨ w%64 = 0)) &&
    smallProduct [
      (reduce r.bound spectralScale,w/27),
      (reduce s r.t,(4-r.k)*5*(w/54)),
      (reduce matchNum (s^6),w/2),
      (reduce (a*s^2) (b*r.z*r.y),a*(w/b)),
      (reduce (b-a) b,(b-a)*(w/b)),
      (reduce s r.tilt,if r.regime = .low then w/64 else 0)]

def coverFrom (pos : Nat × Nat) : List Row → Bool
  | [] => decide (pos = (1,2))
  | r :: rest => decide (r.left = pos ∧ r.left.1*r.right.2 < r.right.1*r.left.2) &&
      coverFrom r.right rest

theorem both_regimes_cover :
    coverFrom (1,10000) (rows.filter (fun r => r.regime != .high)) = true ∧
    coverFrom (1,10000) (rows.filter (fun r => r.regime != .low)) = true := by decide

theorem spectral_certificate : rows.all spectral = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem entropy_certificate :
    rows.all (fun r => endpoint r r.left && endpoint r r.right) = true := by decide

end Wheel64
