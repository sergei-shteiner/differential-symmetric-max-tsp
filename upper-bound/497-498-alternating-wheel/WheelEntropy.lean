import Std

/-!
Exact finite certificate for the eight entropy intervals of the 6.5 wheel.
Instead of approximating logarithms, exponentiate the entropy inequality after
clearing its rational coefficients. Every resulting comparison is between two
natural numbers. Inputs are the fixed rational values from the paper, with a
separate positive vector for each spectral-radius bound.
-/

namespace WheelEntropy

def scale : Nat := 1000000
def spectralScale : Nat := 1000000000

structure M where
  a : Nat
  b : Nat
  c : Nat
  d : Nat

def times (m n : M) : M :=
  ⟨m.a*n.a+m.b*n.c, m.a*n.b+m.b*n.d, m.c*n.a+m.d*n.c, m.c*n.b+m.d*n.d⟩

/-- a/b denotes an endpoint x; the values t,y,z are scaled by one million.
k is 2h, and l/spectralScale is an upper bound on the period eigenvalue. -/
structure Row where
  left : Nat × Nat
  right : Nat × Nat
  k : Nat
  t : Nat
  y : Nat
  z : Nat
  v : Nat
  l : Nat

def rows : List Row := [
  ⟨(1,10000),(1,1000),2,8275,9966,143492,1484352,1000180671⟩,
  ⟨(1,1000),(1,100),2,21063,31418,207490,1762105,1001661090⟩,
  ⟨(1,100),(1,10),2,68535,151692,331579,2470976,1033520557⟩,
  ⟨(1,10),(1,4),2,144297,452915,454012,3347955,1288711978⟩,
  ⟨(1,4),(39,100),2,206497,791938,545393,3906736,2035438362⟩,
  ⟨(39,100),(43,100),1,237716,861642,755717,1782559,1910508829⟩,
  ⟨(43,100),(9,20),1,239917,899316,761167,1840665,1985639682⟩,
  ⟨(9,20),(1,2),0,254506,914579,989183,924579,1883384506⟩]

/-- Multiply both rational checker matrices by D = scale³t², where t here
is the stored integer. Verify P v ≤ L v for the positive vector (scale,r.v).
The matrices occur in the order B A⁵ B A⁴. -/
def spectral (r : Row) : Bool :=
  let s := scale
  let t := r.t
  let z := r.z
  let k := r.k
  let D := s^3*t^2
  let A : M := ⟨D, z*t^4, s*t^4, s^2*z*t^2⟩
  let B : M := ⟨D, z*t^(4-k)*s^k, t^(4-k)*s^(1+k), z*s^(k+2)*t^(2-k)⟩
  let P := ([B] ++ List.replicate 5 A ++ [B] ++ List.replicate 4 A).foldl times ⟨1,0,0,1⟩
  decide (0 < r.v ∧ 0 < r.l ∧ 0 < t ∧ t < s ∧ 0 < z ∧ 0 < r.y ∧ k ≤ 2 ∧
    spectralScale*(P.a*s + P.b*r.v) ≤ r.l*D^11*s ∧
    spectralScale*(P.c*s + P.d*r.v) ≤ r.l*D^11*r.v)

def power : Nat → Nat → Nat → Nat
  | 0, _, _ => 1
  | fuel + 1, base, n =>
    if n = 0 then 1 else (if n % 2 = 1 then base else 1) * power fuel (base*base) (n/2)

/-- Repeated squaring computes ordinary exponentiation on its stated domain. -/
theorem power_correct (fuel base n : Nat) (h : n < 2^fuel) :
    power fuel base n = base^n := by
  induction fuel generalizing base n with
  | zero =>
    have hn : n = 0 := by simpa using h
    simp [power, hn]
  | succ fuel ih =>
    rw [Nat.pow_succ] at h
    by_cases hn : n = 0
    · simp [power, hn]
    · rw [power, if_neg hn, ih (base*base) (n/2) (by omega)]
      have hs : (base*base)^(n/2) = base^(2*(n/2)) := by
        rw [Nat.pow_mul, Nat.pow_succ, Nat.pow_one]
      rw [hs]
      by_cases odd : n%2 = 1
      · rw [if_pos odd]
        calc
          base * base^(2*(n/2)) = base^(2*(n/2)+1) := by rw [Nat.pow_succ, Nat.mul_comm]
          _ = base^n := by congr 1; omega
      · rw [if_neg odd, Nat.one_mul]
        congr 1
        omega

def reduce (a b : Nat) : Nat × Nat := (a / a.gcd b, b / a.gcd b)

/-- Form a product of positive rational powers, comparing the numerator and
denominator only at the end. The domain check gives power_correct at each call. -/
def smallProduct (terms : List ((Nat × Nat) × Nat)) : Bool :=
  let good := terms.all (fun ((a,b),e) => decide (0 < a ∧ 0 < b ∧ e < 2^20))
  let (num,den) := terms.foldl (fun (n,d) ((a,b),e) => (n*power 20 a e, d*power 20 b e))
    (1,1)
  good && decide (num < den)

/-- Let w=lcm(22,b) for x=a/b. The five bases below group the factors of
exp(w * F(x)) as L, 1/u, 1+2uy+y², x/(zy), and 1-x. The positive
checker term and the negative tilt term have equal coefficient x. -/
def endpoint (r : Row) (x : Nat × Nat) : Bool :=
  let (a,b) := x
  let s := scale
  let w := 22*b/(22:Nat).gcd b
  let matching := s^3 + 2*r.t^2*r.y + s*r.y^2
  decide (0 < a ∧ a < b ∧ 0 < w ∧ w%22 = 0 ∧ w%b = 0) &&
    smallProduct [
      (reduce r.l spectralScale, w/11),
      (reduce (s^2) (r.t^2), (2-r.k)*(w/22)),
      (reduce matching (s^3), w/2),
      (reduce (a*s^2) (b*r.z*r.y), a*(w/b)),
      (reduce (b-a) b, (b-a)*(w/b))]

theorem spectral_certificate : rows.all spectral = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem entropy_certificate :
    rows.all (fun r => endpoint r r.left && endpoint r r.right) = true := by decide

end WheelEntropy
