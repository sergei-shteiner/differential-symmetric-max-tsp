import WheelEntropy

/-! Exact finite certificates for the three-gap period (5,5,6). The transfer
tracks consecutive checker colours. Only a pair of ordinary steps can yield
a forbidden isolated middle checker. All calculations use kernel reduction. -/
namespace Wheel19
open WheelEntropy (M scale spectralScale reduce smallProduct)
inductive Regime where | plain | low | high deriving DecidableEq
structure Row where
  left : Nat × Nat
  right : Nat × Nat
  regime : Regime
  j : Nat
  t : Nat
  y : Nat
  z : Nat
  tilt : Nat
  v1 : Nat
  v2 : Nat
  v3 : Nat
  bound : Nat

def rows : List Row := [
  ⟨(1,10000),(1,1000),.plain,8,344506,17669,165530,1000000,2520054,1000000,2520054,1000853561⟩,
  ⟨(1,1000),(1,100),.plain,8,429291,55745,238371,1000000,2969212,1000000,2969212,1007549484⟩,
  ⟨(1,100),(1,10),.plain,8,529249,177756,337842,1000000,3662152,1000000,3662152,1069097992⟩,
  ⟨(1,10),(1,4),.plain,8,620404,452001,446750,1000000,4350909,1000000,4350909,1465186710⟩,
  ⟨(1,4),(8,25),.plain,8,653900,621378,496322,1000000,4551520,1000000,4551520,1995864441⟩,
  ⟨(8,25),(39,100),.plain,7,679507,731734,577039,1000000,3552200,1000000,3552200,2422878592⟩,
  ⟨(39,100),(43,100),.low,3,723959,827178,809569,562315,1483685,1000000,1483685,2875190287⟩,
  ⟨(39,100),(43,100),.high,3,711508,823656,805669,1000000,1522247,1000000,1522247,2430707299⟩,
  ⟨(43,100),(9,20),.low,2,730678,881914,871418,517053,1288123,1000000,1288123,3124548722⟩,
  ⟨(43,100),(9,20),.high,2,716110,879026,868138,1000000,1314124,1000000,1314124,2544277554⟩,
  ⟨(9,20),(1,2),.low,0,737998,949202,991272,474194,955743,1000000,955743,3382579864⟩,
  ⟨(9,20),(19,40),.high,1,719196,922632,930653,1000000,1127999,1000000,1127999,2616393642⟩,
  ⟨(19,40),(1,2),.high,0,721173,973522,996590,1000000,977221,1000000,977221,2704162643⟩]

structure Four where
  v00 : Nat
  v01 : Nat
  v10 : Nat
  v11 : Nat

/-- One backwards multiplication of a column by an overlap matrix. -/
def applyStep (step : M × Bool) (v : Four) : Four :=
  let (e, gate) := step
  let startZero := e.a*v.v00+e.b*v.v01
  let startOne := e.c*v.v10+e.d*v.v11
  ⟨startZero, if gate then e.d*v.v11 else startOne,
    if gate then e.a*v.v00 else startZero, startOne⟩

def spectral (r : Row) : Bool :=
  let s := scale
  let t := r.t
  let z := r.z
  let j := r.j
  let g := if r.regime = .high then 576 else 625
  let D := 625*s^9*t^8
  let A : M := ⟨D,z*t^16*g,s*t^16*g,625*z*s^8*t^8⟩
  let B : M := ⟨D,625*z*t^(16-j)*s^j,625*t^(16-j)*s^(1+j),625*z*s^(8+j)*t^(8-j)⟩
  let word := [5,5,6].flatMap (fun n => [(B,false),(A,false)] ++ List.replicate (n-2) (A,true))
  let out := word.foldr applyStep ⟨s,r.v1,r.v2,r.v3⟩
  let cap := r.bound*D^16
  decide (0 < r.v1 ∧ 0 < r.v2 ∧ 0 < r.v3 ∧ 0 < r.bound ∧ 0 < t ∧ t < s ∧
    0 < z ∧ 0 < r.y ∧ j ≤ 8 ∧ 0 < r.tilt ∧ r.tilt ≤ s ∧ (r.regime=.low ∨ r.tilt=s) ∧
    spectralScale*out.v00 ≤ cap*s ∧ spectralScale*out.v01 ≤ cap*r.v1 ∧
    spectralScale*out.v10 ≤ cap*r.v2 ∧ spectralScale*out.v11 ≤ cap*r.v3)

def endpoint (r : Row) (x : Nat × Nat) : Bool :=
  let (a,b) := x
  let s := scale
  let common := if r.regime = .low then 800 else 32
  let w := common*b/(common.gcd b)
  let matchNum := s^10+2*r.t^8*r.tilt*r.y+s^8*r.y^2
  decide (0 < a ∧ a < b ∧ 0 < w ∧ w%32=0 ∧ w%b=0 ∧ (r.regime≠.low ∨ w%50=0)) &&
    smallProduct [
      (reduce r.bound spectralScale,w/16),
      (reduce s r.t,(8-r.j)*3*(w/32)),
      (reduce matchNum (s^10),w/2),
      (reduce (a*s^2) (b*r.z*r.y),a*(w/b)),
      (reduce (b-a) b,(b-a)*(w/b)),
      (reduce s r.tilt,if r.regime = .low then w/50 else 0)]

def coverFrom (pos : Nat × Nat) : List Row → Bool
  | [] => decide (pos = (1,2))
  | r :: rest => decide (r.left=pos ∧ r.left.1*r.right.2<r.right.1*r.left.2) && coverFrom r.right rest

theorem covering : coverFrom (1,10000) (rows.filter (fun r => r.regime != .high)) = true ∧
    coverFrom (1,10000) (rows.filter (fun r => r.regime != .low)) = true := by decide

theorem matrix_witnesses : rows.all spectral = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem endpoints : rows.all (fun r => endpoint r r.left && endpoint r r.right) = true := by decide

end Wheel19
