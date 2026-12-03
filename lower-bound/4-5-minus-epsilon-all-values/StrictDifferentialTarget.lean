import TransferAnyOrdinary

/-! Choose the fixed integer precision of a differential reduction from a
positive rational tolerance. The same choice works on every input size and
weight matrix. Clamping handles tolerances greater than the ordinary ratio
and lets the implementation use a natural numerator in every case. -/
namespace StrictDifferentialTarget
open TourAlgorithm FourFifthsSolver RationalInput
open CenteredQueryConverse (OrdinaryRatio)

def ratio (p q : Nat) (ε : ℚ) : ℚ := max 0 ((p:ℚ)/q-ε)
def numerator (p q : Nat) (ε : ℚ) : Nat := (ratio p q ε).num.toNat
def denominator (p q : Nat) (ε : ℚ) : Nat := (ratio p q ε).den
def parameter (p q : Nat) (ε : ℚ) : Nat := denominator p q ε*q

theorem lower (p q : Nat) (ε : ℚ) : (p:ℚ)/q-ε ≤ ratio p q ε := le_max_right ..

theorem fraction (p q : Nat) (ε : ℚ) :
    (numerator p q ε : ℚ)/denominator p q ε = ratio p q ε := by
  let r := ratio p q ε
  have hr : 0 ≤ r := le_max_left ..
  have hd : (0 : ℚ) < r.den := by exact_mod_cast r.den_pos
  have hn : (r.num:ℚ) = r*(r.den:ℚ) := (div_eq_iff hd.ne').mp (Rat.num_div_den r)
  have hn' : 0 ≤ r.num := by
    exact_mod_cast (show (0:ℚ) ≤ r.num by rw [hn]; exact mul_nonneg hr hd.le)
  have cast : (r.num.toNat:ℚ) = (r.num:ℚ) := by exact_mod_cast Int.toNat_of_nonneg hn'
  change (r.num.toNat:ℚ)/r.den = r
  rw [cast,Rat.num_div_den]

theorem strict (p q : Nat) (ε : ℚ) (hp : 0<p) (hq : 0<q) (hε : 0<ε) :
    numerator p q ε*q < denominator p q ε*p := by
  have hp' : (0:ℚ)<p := by exact_mod_cast hp
  have hq' : (0:ℚ)<q := by exact_mod_cast hq
  have hd : (0:ℚ)<denominator p q ε := by exact_mod_cast (ratio p q ε).den_pos
  have h : ratio p q ε < (p:ℚ)/q := max_lt (div_pos hp' hq') (sub_lt_self _ hε)
  rw [←fraction] at h
  have hh := (div_lt_div_iff₀ hd hq').mp h
  rw [mul_comm (p:ℚ)] at hh
  exact_mod_cast hh

/-- Weakening from the encoded target to the requested signed coefficient
also covers a zero spread between the shortest and longest tours. -/
theorem weaken (p q : Nat) (ε : ℚ) {n : Nat} (w : Instance n) (xs : List Nat)
    (h : score w (shortest w).val+(numerator p q ε:ℚ)/denominator p q ε*
        (score w (longest w).val-score w (shortest w).val) ≤ score w xs) :
    score w (shortest w).val+((p:ℚ)/q-ε)*(score w (longest w).val-score w (shortest w).val) ≤
      score w xs := by
  rw [fraction] at h
  have range := sub_nonneg.mpr (extrema w (longest w)).1
  exact (add_le_add_left (mul_le_mul_of_nonneg_right (lower p q ε) range) _).trans h

/-- Every fixed positive tolerance, with the supplied ordinary algorithm
used on a nonnegative symmetric integer query in the large branch. -/
theorem approximation (p q : Nat) (ε : ℚ) (hp : 0<p) (hq : 0<q) (hpq : p≤q) (hε : 0<ε)
    (ordinary : Ordinary) (ho : OrdinaryRatio p q ordinary) {n : Nat} (w : Instance n)
    (sym : ∀ i j,w i j=w j i) :
    score w (shortest w).val+((p:ℚ)/q-ε)*(score w (longest w).val-score w (shortest w).val) ≤
      score w (DifferentialMaxTSP.solveRational (parameter p q ε) ordinary w).val :=
  weaken p q ε w _ (TransferAnyOrdinary.rational_transfer _ _ p q
    (strict p q ε hp hq hε) hq hpq ordinary ho w sym)

/-- The 2009 ordinary 7/9 guarantee is the explicit approximation premise. -/
theorem seven_ninths (ε : ℚ) (hε : 0<ε) (ordinary : Ordinary) (ho : OrdinaryRatio 7 9 ordinary)
    {n : Nat} (w : Instance n) (sym : ∀ i j,w i j=w j i) :
    score w (shortest w).val+(7/9-ε)*(score w (longest w).val-score w (shortest w).val) ≤
      score w (DifferentialMaxTSP.solveRational (parameter 7 9 ε) ordinary w).val :=
  approximation 7 9 ε (by decide) (by decide) (by decide) hε ordinary ho w sym

end StrictDifferentialTarget
#print axioms StrictDifferentialTarget.approximation
#print axioms StrictDifferentialTarget.seven_ninths
