import LayerExponent

/-! The exact 6.4 low- and high-crossing moments have the same entropy
normalization when the number of checker vertices is a multiple of 1728.
The exponential tilt equals one away from the low-crossing rows. -/
namespace LayerExponent64
noncomputable section
open WheelEntropy (scale spectralScale)
open Wheel64 (Row)
open CertifiedEntropy (fraction)
open CertifiedEntropy.W64
open LayerExponent (rate)

abbrev T (r : Row) : ℝ := (t r : ℝ)
abbrev V (r : Row) : ℝ := (v r : ℝ)
abbrev Z (r : Row) : ℝ := (z r : ℝ)
abbrev Y (r : Row) : ℝ := (y r : ℝ)
abbrev E (r : Row) : ℝ := (L r : ℝ)
abbrev M (r : Row) : ℝ := (mgf r : ℝ)

theorem parameters (r : Row) (hr : r ∈ Wheel64.rows) :
    0 < T r ∧ 0 < V r ∧ 0 < Z r ∧ 0 < Y r ∧ 0 < E r ∧ 0 < M r ∧
      r.k ≤ 4 ∧ (r.regime = .low ∨ V r = 1) := by
  have flag := List.all_eq_true.mp Wheel64.spectral_certificate r hr
  unfold Wheel64.spectral at flag
  obtain ⟨_,he,ht,_,hz,hy,hk,hv,_,hreg,_,_⟩ := of_decide_eq_true flag
  have hs : (0:ℝ) < scale := by norm_num [WheelEntropy.scale]
  have hs' : (0:ℝ) < spectralScale := by norm_num [WheelEntropy.spectralScale]
  simp only [T,V,Z,Y,E,M,t,v,z,y,L,mgf,u,fraction,Rat.cast_add,Rat.cast_mul,
    Rat.cast_div,Rat.cast_natCast,Rat.cast_ofNat,Rat.cast_one]
  refine ⟨by positivity,by positivity,by positivity,by positivity,by positivity,by positivity,hk,?_⟩
  exact hreg.imp_right (fun eq => by rw [eq,div_self hs.ne'])

/-- Regime-independent expression for the real logarithm of a normalized
weighted moment. The coefficients 64,864,160,27 count whole periods,
matching pairs, half the number of contacts and the crossing threshold. -/
theorem exponent_identity (r : Row) (hr : r ∈ Wheel64.rows) (p j q : ℕ)
    (hm : j+q = 1728*p) (hp : 0 < p) :
    (j+q:ℝ)*F r (rate j (j+q)) =
      (64*p:ℕ)*Real.log (E r) + (864*p:ℕ)*Real.log (M r) -
      ((4-r.k)*(160*p):ℕ)*Real.log (T r) - (27*p:ℕ)*Real.log (V r) -
      j*(Real.log (Z r)+Real.log (Y r)) - (j+q:ℝ)*Real.binEntropy (rate j (j+q)) := by
  obtain ⟨ht,hv,hz,hy,hE,hM,hk,reg⟩ := parameters r hr
  have mass : (j+q:ℝ) = 1728*p := by exact_mod_cast hm
  have pos : (0:ℝ) < j+q := by rw [mass]; positivity
  have counting : (j+q:ℝ)*rate j (j+q) = j := by
    dsimp [rate]; push_cast; field_simp
  have penalty : (j+q:ℝ)*(tiltCoeff r:ℝ)*Real.log (V r) = 27*p*Real.log (V r) := by
    by_cases mode : r.regime = .low
    · rw [mass]; unfold tiltCoeff; rw [if_pos mode]
      push_cast
      ring
    · simp [reg.resolve_left mode]
  unfold F constantTerm coeff
  simp (disch := positivity) only [Real.log_mul, Nat.cast_mul, Nat.cast_sub hk, Nat.cast_ofNat,
    Rat.cast_mul, Rat.cast_sub, Rat.cast_div, Rat.cast_inv, Rat.cast_one, Rat.cast_ofNat,
    Rat.cast_natCast, Real.log_inv]
  change (j+q:ℝ)*((1/27*Real.log (E r) + (4-r.k)*5/54* -Real.log (T r) +
      1/2*Real.log (M r) + (tiltCoeff r:ℝ)* -Real.log (V r)) -
      rate j (j+q)*(Real.log (Z r)+Real.log (Y r)) - _) = _
  linear_combination (norm := ring_nf)
    (Real.log (E r)/27 + Real.log (M r)/2 - (4-r.k)*5/54*Real.log (T r))*mass -
      (Real.log (Z r)+Real.log (Y r))*counting - penalty

/-- Convert the exact count into the uniform-normalization exponential. -/
theorem from_count (r : Row) (hr : r ∈ Wheel64.rows) (p j q : ℕ)
    (hm : j+q=1728*p) (hp : 0 < p) (hj : 0 < j) (hq : 0 < q)
    (bad population : ℝ) (hP : 0 < population)
    (raw : Z r^j * ((j+q:ℕ).choose j : ℝ) * Y r^j * T r^((4-r.k)*(160*p)) *
      V r^(27*p) * bad ≤ 2*population*M r^(864*p)*E r^(64*p)) :
    bad ≤ 2*population*((j+q:ℝ)+1)*Real.exp ((j+q:ℝ)*F r (rate j (j+q))) := by
  by_cases hb : 0 < bad
  · obtain ⟨ht,hv,hz,hy,hE,hM,_,_⟩ := parameters r hr
    have cc : (0:ℝ) < ((j+q:ℕ).choose j : ℝ) := by exact_mod_cast Nat.choose_pos (Nat.le_add_right j q)
    have logs := Real.log_le_log (by positivity) raw
    have mode := LayerExponent.modal_log j q hj hq
    have exponent := exponent_identity r hr p j q hm hp
    apply (Real.log_le_log_iff hb (by positivity)).mp
    simp (disch := positivity) only [Real.log_mul,Real.log_pow,Real.log_exp] at logs ⊢
    linarith
  · exact (le_of_not_gt hb).trans (by positivity)

end
end LayerExponent64
