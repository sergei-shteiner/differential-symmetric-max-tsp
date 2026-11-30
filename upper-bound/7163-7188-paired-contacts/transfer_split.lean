import Std

namespace RailSplit

def bit (x : Bool) : Int := if x then 1 else 0

/-- One unit is 2h integer ticks, with the unconstrained half-price h. -/
def directed (h t : Int) (a b : Bool) : Int :=
  if a then (if b then 0 else h+t) else (if b then h-t else 0)

def oldCharge (h : Int) (a b : Bool) : Int := if a = b then 0 else h

def missing (unit θ : Int) (p s : Bool) : Int :=
  if p then (if s then 0 else θ) else (if s then unit-θ else 0)

theorem port_normal_form (unit θ β : Int) (p s : Bool) :
    β * bit s + missing unit θ p s =
    θ * bit p + unit * bit s * (1-bit p) + (β-θ)*bit s := by
  cases p <;> cases s <;> simp [bit, missing] <;> omega

/-- For a directed disagreement its observed use s determines which end
pays. If the predictions agree the two error terms remain nonnegative. -/
theorem direction_cover (h t : Int) (bounded : -h ≤ t ∧ t ≤ h)
    (a b s : Bool) :
    directed h t a b ≤ missing (2*h) (h+t) a s + missing (2*h) (h-t) b s := by
  cases a <;> cases b <;> cases s <;> simp [directed, missing] <;> omega

abbrev Site := Int × Bool

def potential (a : Site) := a.1 * bit a.2

def corrected (h : Int) (a b : Site) : Int :=
  directed h a.1 a.2 b.2 - oldCharge h a.2 b.2 - (b.1-a.1)*bit b.2

theorem by_edge (h : Int) (a b : Site) :
    corrected h a b = potential a - potential b := by
  obtain ⟨t,a⟩ := a
  obtain ⟨u,b⟩ := b
  cases a <;> cases b <;> simp [corrected, directed, oldCharge, bit, potential] <;> omega

def walk (f : Site → Site → Int) (start : Site) (via : List Site) (finish : Site) : Int :=
  match via with
  | [] => f start finish
  | x::xs => f start x + walk f x xs finish

theorem corrected_walk (h : Int) (start finish : Site) (via : List Site) :
    walk (corrected h) start via finish = potential start - potential finish := by
  induction via generalizing start with
  | nil => exact by_edge _ _ _
  | cons x xs ih =>
    simp only [walk, by_edge, ih]
    omega

theorem corrected_cycle (h : Int) (start : Site) (rest : List Site) :
    walk (corrected h) start rest start = 0 := by
  rw [corrected_walk]
  omega

/-- In an honest rail observation the outside minimum is zero even after
one of its two legs is removed. The internal forest is unchanged. -/
theorem removing_used_leg (w unit bound r₁ r₂ : Int)
    (tight : w + unit + r₁ + r₂ = bound)
    (admissible₁ : w + unit + r₂ ≤ bound)
    (admissible₂ : w + unit + r₁ ≤ bound) : 0 ≤ r₁ ∧ 0 ≤ r₂ := by omega

theorem zero_on_edge (r r' : Int) (a : 0 ≤ r) (b : 0 ≤ r') (sum : r+r'=0) :
    r = 0 ∧ r' = 0 := by omega

end RailSplit
