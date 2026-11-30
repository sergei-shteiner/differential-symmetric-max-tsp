import Std

/-! The circle sum over all actual labelled checker bit strings, for a
period of arbitrary length and an arbitrary number of repetitions.
Natural-number matrix entries suffice after clearing denominators in a
fixed row of the rational certificate. Rows/columns are indexed by bits. -/
namespace WheelProofTransfer

abbrev Mat := Bool → Bool → Nat
abbrev Vec := Bool → Nat

def dot (f g : Vec) := f false * g false + f true * g true
def mul (A B : Mat) : Mat := fun i j => dot (A i) (fun k => B k j)
def ident : Mat := fun i j => if i = j then 1 else 0
def applyVec (A : Mat) (v : Vec) (i : Bool) := dot (A i) v
def trace (A : Mat) := A false false + A true true

theorem mul_assoc (A B C : Mat) : mul (mul A B) C = mul A (mul B C) := by
  funext i j
  simp only [mul, dot, Nat.add_mul, Nat.mul_add, Nat.mul_assoc]
  omega

theorem ident_mul (A : Mat) : mul ident A = A := by
  funext i j; cases i <;> simp [mul, dot, ident]

def product : List Mat → Mat
  | [] => ident
  | A :: tail => mul A (product tail)

theorem product_append (xs ys : List Mat) :
    product (xs ++ ys) = mul (product xs) (product ys) := by
  induction xs with
  | nil => exact (ident_mul _).symm
  | cons A xs ih =>
    change mul A (product (xs ++ ys)) = mul (mul A (product xs)) (product ys)
    rw [ih, mul_assoc]

def bits : Nat → List (List Bool)
  | 0 => [[]]
  | n+1 => ((bits n).map (false :: ·)) ++ ((bits n).map (true :: ·))

theorem bits_complete {xs : List Bool} : xs ∈ bits xs.length := by
  induction xs with
  | nil => decide
  | cons b xs ih =>
    cases b
    · exact List.mem_append_left _ (List.mem_map_of_mem (f := (false :: ·)) ih)
    · exact List.mem_append_right _ (List.mem_map_of_mem (f := (true :: ·)) ih)

def weightSum (f : X → Nat) : List X → Nat
  | [] => 0
  | x :: xs => f x + weightSum f xs

theorem sum_append (f : X → Nat) (xs ys : List X) :
    weightSum f (xs ++ ys) = weightSum f xs + weightSum f ys := by
  induction xs with
  | nil => simp [weightSum]
  | cons x xs ih => simp [weightSum, ih, Nat.add_assoc]

theorem sum_map (f : Y → Nat) (g : X → Y) (xs : List X) :
    weightSum f (xs.map g) = weightSum (fun x => f (g x)) xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [weightSum, ih]

theorem sum_scale (n : Nat) (f : X → Nat) (xs : List X) :
    weightSum (fun x => n * f x) xs = n * weightSum f xs := by
  induction xs with
  | nil => simp [weightSum]
  | cons x xs ih => simp [weightSum, ih, Nat.mul_add]

/-- Sum over all next checker colours and condition on the final colour.
The final indicator contributes once exactly when the walk closes. -/
def walk (i j : Bool) : List Mat → List Bool → Nat
  | [], [] => ident i j
  | A::rest, b::xs => A i b * walk b j rest xs
  | _, _ => 0

theorem checker_transfer (i j : Bool) (steps : List Mat) :
    weightSum (walk i j steps) (bits steps.length) = product steps i j := by
  induction steps generalizing i j with
  | nil => simp [product, bits, weightSum, walk]
  | cons A rest ih =>
    simp only [List.length_cons, bits, sum_append, sum_map, walk, product, mul, dot]
    rw [sum_scale, sum_scale, ih, ih]

def rep (xs : List X) : Nat → List X
  | 0 => []
  | n+1 => xs ++ rep xs n

def pow (A : Mat) : Nat → Mat
  | 0 => ident
  | n+1 => mul A (pow A n)

theorem repeated_product (steps : List Mat) (n : Nat) :
    product (rep steps n) = pow (product steps) n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [rep, pow, product_append, ih]

theorem circle_trace (period : List Mat) (r : Nat) :
    let ss := rep period r
    weightSum (walk false false ss) (bits ss.length) +
      weightSum (walk true true ss) (bits ss.length) = trace (pow (product period) r) := by
  dsimp only
  rw [checker_transfer, checker_transfer, repeated_product]
  rfl

theorem product_apply (A B : Mat) (v : Vec) (i : Bool) :
    applyVec (mul A B) v i = applyVec A (applyVec B v) i := by
  simp only [applyVec, mul, dot, Nat.add_mul, Nat.mul_add, Nat.mul_assoc]
  omega

theorem apply_mono (A : Mat) {v w : Vec} (h : ∀ i, v i ≤ w i) (i : Bool) :
    applyVec A v i ≤ applyVec A w i :=
  Nat.add_le_add (Nat.mul_le_mul_left _ (h false)) (Nat.mul_le_mul_left _ (h true))

theorem apply_scale (A : Mat) (n : Nat) (v : Vec) (i : Bool) :
    applyVec A (fun j => n * v j) i = n * applyVec A v i := by
  simp only [applyVec, dot, Nat.mul_add]
  rw [Nat.mul_left_comm (A i false) n, Nat.mul_left_comm (A i true) n]

theorem ident_apply (v : Vec) (i : Bool) : applyVec ident v i = v i := by
  cases i <;> simp [applyVec, ident, dot]

/-- Integer Perron witness with a possible denominator. When D*A*v ≤ L*v,
raising to r preserves the bound with factors D^r and L^r. -/
theorem perron_power (A : Mat) (v : Vec) (D L : Nat)
    (h : ∀ i, D * applyVec A v i ≤ L * v i) (r : Nat) (i : Bool) :
    D^r * applyVec (pow A r) v i ≤ L^r * v i := by
  induction r generalizing i with
  | zero => simp [pow, ident_apply]
  | succ r ih =>
    have hm := apply_mono A (v := fun j => D^r * applyVec (pow A r) v j)
      (w := fun j => L^r * v j) ih i
    rw [apply_scale, apply_scale] at hm
    have hm' := Nat.mul_le_mul_left D hm
    have h' := Nat.mul_le_mul_left (L^r) (h i)
    rw [pow, product_apply, Nat.pow_succ, Nat.pow_succ]
    calc
      D^r * D * applyVec A (applyVec (pow A r) v) i =
          D * (D^r * applyVec A (applyVec (pow A r) v) i) := by
            rw [Nat.mul_comm (D^r) D, Nat.mul_assoc]
      _ ≤ D * (L^r * applyVec A v i) := hm'
      _ = L^r * (D * applyVec A v i) := Nat.mul_left_comm _ _ _
      _ ≤ L^r * (L * v i) := h'
      _ = L^r * L * v i := (Nat.mul_assoc _ _ _).symm

private theorem diagonal_le (A : Mat) (v : Vec) (i : Bool) :
    A i i * v i ≤ applyVec A v i := by
  cases i <;> simp only [applyVec, dot] <;> omega

theorem perron_trace (A : Mat) (v : Vec) (D L : Nat) (vp : ∀ i, 0 < v i)
    (h : ∀ i, D * applyVec A v i ≤ L * v i) (r : Nat) :
    D^r * trace (pow A r) ≤ 2 * L^r := by
  have diag (i : Bool) : D^r * pow A r i i ≤ L^r := by
    have hz := Nat.mul_le_mul_left (D^r) (diagonal_le (pow A r) v i)
    have hh := Nat.le_trans hz (perron_power A v D L h r i)
    rw [← Nat.mul_assoc] at hh
    rw [Nat.mul_comm _ (v i), Nat.mul_comm (L^r) (v i)] at hh
    exact Nat.le_of_mul_le_mul_left hh (vp i)
  have h₀ := diag false
  have h₁ := diag true
  simp only [trace, Nat.mul_add]
  omega

end WheelProofTransfer
