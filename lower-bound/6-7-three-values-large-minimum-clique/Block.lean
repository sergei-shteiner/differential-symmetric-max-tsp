import algorithm_lifting

/-! Edges have a common positive unit after clearing denominators. A Boolean
    records the colour of an endpoint, with true for the clique. -/
namespace LargeMinimumClique

inductive Shape where
  | cc | xx | xc
  deriving DecidableEq, BEq

@[simp] private theorem beq_eq (s t : Shape) : (s == t) = decide (s = t) := by
  cases s <;> cases t <;> rfl

def left : Shape → Bool
  | .cc => true
  | _ => false

def right : Shape → Bool
  | .xx => false
  | _ => true

/-- Starting with the preceding endpoint in C, each joining edge has a C
    endpoint. The walk returns to C, allowing the last join to be the first. -/
def closes (previous : Bool) : List Shape → Prop
  | [] => previous = true
  | shape :: rest => (previous = true ∨ left shape = true) ∧ closes (right shape) rest

/-- Order a pair of XX/CC paths together, then any excess CC paths, then
    all mixed paths oriented from X to C. -/
def arrangement : Nat → Nat → Nat → List Shape
  | p+1, d, b => .xx :: .cc :: arrangement p d b
  | 0, d+1, b => .cc :: arrangement 0 d b
  | 0, 0, b+1 => .xc :: arrangement 0 0 b
  | 0, 0, 0 => []

theorem arrangement_safe (pairs surplus mixed : Nat) :
    closes true (arrangement pairs surplus mixed) := by
  induction pairs with
  | zero =>
    induction surplus with
    | zero =>
      induction mixed with
      | zero => simp [arrangement, closes]
      | succ _ ih => simpa [arrangement, closes, right] using ih
    | succ _ ih => simpa [arrangement, closes, right] using ih
  | succ _ ih => simpa [arrangement, closes, right, left] using ih

theorem arrangement_counts (p d b : Nat) :
    let zs := arrangement p d b
    zs.count .xx = p ∧ zs.count .cc = p+d ∧ zs.count .xc = b := by
  induction p with
  | zero =>
    induction d with
    | zero =>
      induction b with
      | zero => simp [arrangement]
      | succ _ ih =>
        dsimp only at ih ⊢
        obtain ⟨x, y, z⟩ := ih
        simp [arrangement, List.count_cons, x, y, z]
    | succ _ ih =>
      dsimp only at ih ⊢
      obtain ⟨x, y, z⟩ := ih
      simp [arrangement, List.count_cons, x, y, z]
  | succ _ ih =>
    dsimp only at ih ⊢
    obtain ⟨x, y, z⟩ := ih
    simp [arrangement, List.count_cons, x, y, z]
    omega

/-- Each alternating forest edge consumes one C and one X incidence.
    Each isolated vertex supplies two equal free endpoints. -/
theorem forest_surplus (c x cc xx mixed used : Nat)
    (hc : 2*c = used + 2*cc + mixed) (hx : 2*x = used + 2*xx + mixed)
    (majority : x ≤ c) : cc = xx + (c-x) := by omega

/-- Tour incidences determine the number of minority contractions. -/
theorem normalized_internal (c x cc xx cross : Nat)
    (hc : 2*c = 2*cc + cross) (hx : 2*x = 2*xx + cross)
    (done_ : cc = 0 ∨ xx = 0) : xx = x-c ∧ cc = c-x := by omega

open BinaryTourLifting in
/-- Removing CC (u,v) and XX (x,y) in the order u ... x y ... v
    replaces them with cross edges while preserving both path interiors. -/
theorem exchange (w : α → α → Int) (symm : ∀ a b, w a b = w b a)
    (u x y v : α) (first second : List α)
    (cc : w v u = 0) (xx : w x y ≤ 0)
    (cx : 0 ≤ w x v) (xc : 0 ≤ w y u) :
    pathPrice w u first x + w x y + pathPrice w y second v + w v u ≤
      pathPrice w u first x + w x v + pathPrice w v second.reverse y + w y u := by
  rw [pathPrice_reverse w symm]
  omega

/-- BK applied on the contraction of two unit edges. -/
theorem prepayment (H residual restored unit : Int)
    (bk : 6*(H-2*unit) ≤ 7*residual)
    (lift : residual+2*unit ≤ restored) : 6*H+2*unit ≤ 7*restored := by omega

/-- F is the possibly negative signed sum inside the guessed X-paths. -/
theorem transfer (A M m F H restored unit : Int)
    (opt : M ≤ F+H) (short : m ≤ F+2*unit)
    (bk : 6*H+2*unit ≤ 7*restored) (lift : F+restored ≤ A) :
    6*M+m ≤ 7*A := by omega

/-- All quantities are scaled by a common denominator. The mean-path charge
    is the expected penalty of the X portion of a uniformly ordered group. -/
theorem penalty_spread (A M m H : Int) (bonus highSum lowSum meanPath : Int)
    (algorithm : 6*H + bonus - 7*highSum ≤ 7*A)
    (maximum : M ≤ H-lowSum) (minimum : m ≤ bonus-meanPath)
    (spread : 7*highSum ≤ 6*lowSum+meanPath) : 6*M+m ≤ 7*A := by omega

#print axioms penalty_spread
#print axioms arrangement_safe
#print axioms arrangement_counts
#print axioms forest_surplus
#print axioms normalized_internal
#print axioms exchange
#print axioms BinaryTourLifting.exchange_vertices
#print axioms BinaryTourLifting.orient_all
#print axioms prepayment
#print axioms transfer

end LargeMinimumClique
