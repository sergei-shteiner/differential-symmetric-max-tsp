import Wheel19
import CertifiedEntropy

/-! The 26 integer-product certificates for the (5,5,6) wheel imply a common
strictly negative real exponent for every density and both matching regimes.
The six-term layout checks the bases and coefficients against the matching
moment, the transfer bound, and the contact and tilt terms. -/
namespace Wheel19Exponent
open CertifiedEntropy (Term fraction normalized score normalized_negative convex_affine_entropy)
open WheelEntropy (reduce scale spectralScale smallProduct)
open Wheel19 (Row Regime)

def common (r : Row) : ℕ := if r.regime = .low then 800 else 32
def w (r : Row) (q : ℕ × ℕ) := common r*q.2 / (common r).gcd q.2

def terms (r : Row) (x : ℕ × ℕ) : List Term :=
  let (a,b) := x
  let W := w r x
  let s := scale
  let m := s^10 + 2*r.t^8*r.tilt*r.y + s^8*r.y^2
  [(reduce r.bound spectralScale,W/16),(reduce s r.t,(8-r.j)*3*(W/32)),
   (reduce m (s^10),W/2),(reduce (a*s^2) (b*r.z*r.y),a*(W/b)),
   (reduce (b-a) b,(b-a)*(W/b)),(reduce s r.tilt,if r.regime = .low then W/50 else 0)]

def L (r : Row) := fraction (r.bound,spectralScale)
def t (r : Row) := fraction (r.t,scale)
def u (r : Row) := t r ^ 8
def v (r : Row) := fraction (r.tilt,scale)
def y (r : Row) := fraction (r.y,scale)
def z (r : Row) := fraction (r.z,scale)
def coeff (r : Row) : ℚ := (8-(r.j:ℚ))*3/32
def tiltCoeff (r : Row) : ℚ := if r.regime = .low then 1/50 else 0
def mgf (r : Row) : ℚ := 1 + 2*u r*v r*y r + y r*y r

def expected (r : Row) (x : ℚ) : List (ℚ × ℚ) :=
  [(1/16,L r),(coeff r,(t r)⁻¹),(1/2,mgf r),(x,x/(z r*y r)),(1-x,1-x),
   (tiltCoeff r,(v r)⁻¹)]

def layout (r : Row) (q : ℕ × ℕ) : Bool := decide (
  0 < w r q ∧ 0 < fraction q ∧ fraction q < 1 ∧ 0 < z r*y r ∧
  normalized (w r q) (terms r q) = expected r (fraction q))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 18000000 in
set_option allowUnsafeReducibility true in
attribute [local semireducible] Rat.mul Rat.inv Rat.add Rat.sub in
theorem rational_layout : Wheel19.rows.all (fun r => layout r r.left && layout r r.right) = true := by
  decide

noncomputable def constantTerm (r : Row) : ℝ :=
  ((1/16:ℚ):ℝ)*Real.log (L r : ℝ) + (coeff r : ℝ)*Real.log ((t r)⁻¹ : ℚ) +
  ((1/2:ℚ):ℝ)*Real.log (mgf r : ℝ) + (tiltCoeff r : ℝ)*Real.log ((v r)⁻¹ : ℚ)

/-- Large-cut exponent with the low-crossing exponential tilt, or the
high-crossing correction already accounted for in that row's spectral bound. -/
noncomputable def F (r : Row) (x : ℝ) :=
  constantTerm r - x*Real.log ((z r*y r : ℚ) : ℝ) - Real.binEntropy x

theorem expected_score (r : Row) (x : ℚ) (hx : 0 < x) (hzy : 0 < z r*y r) :
    score (expected r x) = F r (x:ℝ) := by
  have xr : (0:ℝ) < x := by exact_mod_cast hx
  have zr : (0:ℝ) < ((z r*y r : ℚ) : ℝ) := by exact_mod_cast hzy
  simp only [score, expected, F, constantTerm, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, Real.binEntropy, Real.log_inv, Rat.cast_sub, Rat.cast_one,
    Rat.cast_div, Real.log_div xr.ne' zr.ne']
  ring

theorem endpoint_sound (r : Row) (q : ℕ × ℕ) (hl : layout r q = true)
    (hc : Wheel19.endpoint r q = true) :
    (0 < fraction q ∧ fraction q < 1) ∧ F r (fraction q : ℝ) < 0 := by
  obtain ⟨a,b⟩ := q
  obtain ⟨hw,ha,hb,hzy,id⟩ := of_decide_eq_true hl
  have hp : smallProduct (terms r (a,b)) = true := (Bool.and_eq_true_iff.mp hc).2
  have h := normalized_negative _ hw _ hp
  rw [id, expected_score r _ ha hzy] at h
  exact ⟨⟨ha,hb⟩,h⟩

theorem cover_semantics (rs : List Row) (start : ℕ × ℕ) (h : Wheel19.coverFrom start rs = true)
    (nontrivial : (fraction start : ℝ) < 1/2) (x : ℝ)
    (hx : x ∈ Set.Icc (fraction start : ℝ) (1/2)) :
    ∃ r ∈ rs, x ∈ Set.Icc (fraction r.left : ℝ) (fraction r.right : ℝ) := by
  induction rs generalizing start with
  | nil =>
    have eq : start = (1,2) := of_decide_eq_true h
    subst start; norm_num [fraction] at nontrivial
  | cons r rs ih =>
    obtain ⟨eq,rest⟩ := Bool.and_eq_true_iff.mp h
    have e : r.left = start := (of_decide_eq_true eq).1
    subst start
    by_cases hxr : x ≤ (fraction r.right : ℝ)
    · exact ⟨r, by simp, hx.1, hxr⟩
    · have after := lt_of_not_ge hxr
      obtain ⟨q, hq, hqx⟩ := ih r.right rest (after.trans_le hx.2) ⟨after.le,hx.2⟩
      exact ⟨q, by simp [hq], hqx⟩

def applicable (high : Bool) (r : Row) := if high then r.regime != .low else r.regime != .high

/-- The six exponents are exactly the ones in the analytical witness bound,
including the unconditional beta term (v = 1 in every non-low row). -/
noncomputable def analytical (r : Row) (x : ℝ) : ℝ :=
  Real.log (L r : ℝ)/16 - 3*(1-(r.j:ℝ)/8)/32*Real.log (u r : ℝ) +
  Real.log (1+2*(u r:ℝ)*(v r:ℝ)*(y r:ℝ)+(y r:ℝ)^2)/2 -
  x*Real.log ((z r:ℝ)*(y r:ℝ)) + x*Real.log x +
  (1-x)*Real.log (1-x) - Real.log (v r:ℝ)/50

set_option allowUnsafeReducibility true in
attribute [local semireducible] Rat.inv Rat.mul in
private theorem unit_tilts :
    Wheel19.rows.all (fun r => decide (r.regime=.low ∨ v r = 1)) = true := by decide

theorem agrees_with_formula (r : Row) (hr : r ∈ Wheel19.rows) (x : ℝ) :
    F r x = analytical r x := by
  have hv := of_decide_eq_true (List.all_eq_true.mp unit_tilts r hr)
  simp only [F, constantTerm, analytical, coeff, mgf, u, Rat.cast_mul, Rat.cast_sub,
    Rat.cast_add, Rat.cast_div, Rat.cast_pow, Rat.cast_inv, Rat.cast_natCast,
    Rat.cast_ofNat, Rat.cast_one, Real.log_inv, Real.log_pow, Real.binEntropy]
  by_cases low : r.regime = .low
  · simp [tiltCoeff, low, pow_two]
    ring
  · have one := hv.resolve_left low
    simp [tiltCoeff, low, one, pow_two]
    ring

/-- Add log(10001/10000) to the cleared endpoint exponent before testing it. -/
def reserve (r : Row) (q : ℕ × ℕ) : Bool :=
  smallProduct (((10001,10000),w r q) :: terms r q)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem reserved_endpoints :
    Wheel19.rows.all (fun r => reserve r r.left && reserve r r.right) = true := by decide

theorem reserved_endpoint (r : Row) (q : ℕ × ℕ) (hl : layout r q = true)
    (hc : reserve r q = true) : F r (fraction q : ℝ) < -(1/25000 : ℝ) := by
  obtain ⟨hw,ha,_,hzy,id⟩ := of_decide_eq_true hl
  have neg := normalized_negative _ hw _ hc
  change ((w r q : ℚ) / w r q : ℚ) * _ + score (normalized (w r q) (terms r q)) < (0:ℝ) at neg
  rw [id, expected_score r _ ha hzy] at neg
  have hwq : (w r q : ℚ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hw
  simp only [div_self hwq, fraction, Rat.cast_one, Rat.cast_div, Rat.cast_natCast, one_mul,
    Prod.fst, Prod.snd] at neg
  have loglb := Real.one_sub_inv_le_log_of_pos (x := (10001:ℝ)/10000) (by norm_num)
  norm_num at loglb neg ⊢
  simp only [fraction, Rat.cast_div, Rat.cast_natCast] at *
  linarith

theorem reserved_interval (r : Row) (hr : r ∈ Wheel19.rows) (x : ℝ)
    (inside : x ∈ Set.Icc (fraction r.left : ℝ) (fraction r.right : ℝ)) :
    F r x < -(1/25000 : ℝ) := by
  obtain ⟨ll,lr⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp rational_layout r hr)
  obtain ⟨el,er⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp reserved_endpoints r hr)
  have left := of_decide_eq_true ll
  have right := of_decide_eq_true lr
  apply lt_of_le_of_lt _ (max_lt (reserved_endpoint _ _ ll el) (reserved_endpoint _ _ lr er))
  apply (convex_affine_entropy (constantTerm r) _).le_max_of_mem_Icc _ _ inside
  · exact ⟨by exact_mod_cast left.2.1.le, by exact_mod_cast left.2.2.1.le⟩
  · exact ⟨by exact_mod_cast right.2.1.le, by exact_mod_cast right.2.2.1.le⟩

/-- Both matching regimes, all real densities, explicitly bounded exponent. -/
theorem uniform_real_exponent : ∀ high : Bool,
    ∀ x ∈ Set.Icc (1/10000 : ℝ) (1/2), ∃ r ∈ Wheel19.rows,
      applicable high r = true ∧ x ∈ Set.Icc (fraction r.left : ℝ) (fraction r.right : ℝ) ∧
        analytical r x < -(1/25000 : ℝ) := by
  intro high x hx
  have table : Wheel19.coverFrom (1,10000) (Wheel19.rows.filter (applicable high)) = true := by
    cases high
    · exact Wheel19.covering.1
    · exact Wheel19.covering.2
  obtain ⟨r,hr,inside⟩ := cover_semantics _ _ table (by norm_num [fraction]) x (by simpa [fraction] using hx)
  obtain ⟨member,regime⟩ := List.mem_filter.mp hr
  exact ⟨r,member,regime,inside,agrees_with_formula r member x ▸ reserved_interval r member x inside⟩

end Wheel19Exponent
