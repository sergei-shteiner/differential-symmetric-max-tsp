import GapTransfer

/-!
Finite arithmetic certificates for the wheel with 6,5 checker spacings.
The analytic and probabilistic estimates and the external hardness theorem
are given in the research note.
-/

namespace WheelArithmetic

/-- At wheel density 13/2, there are 111E/4 two-variable equations and E
three-variable equations. The Karpinski--Schmied count has leading term 249E. -/
theorem size {E binary circles vertices : Int}
    (equations : 4 * binary = 111 * E)
    (construction : vertices = 8 * binary + 27 * E + 3 * circles + 1) :
    vertices = 249 * E + 3 * circles + 1 := by omega

/-- A uniform differential ratio above 497/498 would improve on the ordinary
threshold 499/498 by a fixed positive rational, independent of the instance. -/
theorem uniform_saving_497_498 {p q : Int} (hq : 0 < q) (hpq : p ≤ q)
    (ratio : 497 * q < 498 * p) :
    ∃ gain : Int, 0 < gain ∧ 0 < 498 * q ∧
      ∀ m M out : Int, M ≤ 2 * m → p * (M - m) ≤ q * (M - out) →
        (498 * q) * out ≤ (499 * q - gain) * m :=
  GapTransfer.any_uniform_saving (by decide) hq hpq (by omega)

def bit : Bool → Int
  | true => 1
  | false => 0

def crossing (a b : Bool) : Int := if a = b then 0 else 1

/-- k is twice the contact parameter h. The adversarial contact can choose
either colour. Before multiplying by z, the doubled exponents for 00, 01/10,
and 11 are exactly 0, 2-k, and -k, respectively. -/
theorem contact_elimination :
    ∀ (k : Fin 3) (a b : Bool),
      let score := fun j => 2 * (crossing a j + crossing j b) - (k.val : Int) * bit j
      min (score false) (score true) =
        (if a = b then (if a then -(k.val : Int) else 0) else 2 - (k.val : Int)) := by
  decide

/-- Deterministic cut-score relaxation used in the large-cardinality bound,
cleared of denominators. It holds for each of the three certified parameters. -/
theorem contact_relaxation (k : Fin 3) (c d : Int) :
    4 * min c (d - c) ≤ 2 * (k.val : Int) * c + (2 - (k.val : Int)) * d := by
  have hc : ∀ t : Fin 3, t = 0 ∨ t = 1 ∨ t = 2 := by decide
  have h₁ := Int.min_le_left c (d - c)
  have h₂ := Int.min_le_right c (d - c)
  rcases hc k with hk | hk | hk <;> subst k
  · change 4 * min c (d - c) ≤ 0 * c + 2 * d
    omega
  · change 4 * min c (d - c) ≤ 2 * c + 1 * d
    omega
  · change 4 * min c (d - c) ≤ 4 * c + 0 * d
    omega

/-- Polynomial coefficients in ascending order, all nonnegative. -/
abbrev Poly := List Nat

def plus : Poly → Poly → Poly
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys => (x + y) :: plus xs ys

def shift (d : Nat) (p : Poly) := List.replicate d 0 ++ p

structure Matrix (X : Type) where
  a : X
  b : X
  c : X
  d : X

/-- Multiply a polynomial matrix on the right by a matrix of monomials, whose
entries are stored as exponents. -/
def mul (p : Matrix Poly) (e : Matrix Nat) : Matrix Poly :=
  ⟨plus (shift e.a p.a) (shift e.c p.b), plus (shift e.b p.a) (shift e.d p.b),
   plus (shift e.a p.c) (shift e.c p.d), plus (shift e.b p.c) (shift e.d p.d)⟩

def A : Matrix Nat := ⟨0, 5, 5, 2⟩
def scaledB : Matrix Nat := ⟨2, 3, 3, 0⟩
def identity : Matrix Poly := ⟨[1], [], [], [1]⟩

/-- scaledB = t²B. The polynomial is t⁴ times the trace of A⁵BA⁴B. -/
def scaledTrace : Poly :=
  let steps := List.replicate 5 A ++ [scaledB] ++ List.replicate 4 A ++ [scaledB]
  let p := steps.foldl mul identity
  plus p.a p.d

/-- Exact Horner evaluation at 11/50; the pair represents a numerator and a
positive denominator without cancellation. -/
def evalCap : Poly → Nat × Nat
  | [] => (0, 1)
  | a :: rest =>
    let (n, d) := evalCap rest
    (50 * a * d + 11 * n, 50 * d)

/-- Before degree ten the scaled trace is exactly t⁴. Thus the unscaled
trace is 1 plus t⁶ times a polynomial of nonnegative coefficients. -/
theorem leading_terms : scaledTrace.take 10 = [0, 0, 0, 0, 1, 0, 0, 0, 0, 0] := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
/-- For the remaining polynomial R = (trace(P)-1)/t⁶, R(11/50)/11 < 2/5.
Nonnegativity of coefficients extends this bound to all smaller positive t. -/
theorem trace_slope :
    let value := evalCap (scaledTrace.drop 10)
    5 * value.1 < 22 * value.2 := by decide

end WheelArithmetic
