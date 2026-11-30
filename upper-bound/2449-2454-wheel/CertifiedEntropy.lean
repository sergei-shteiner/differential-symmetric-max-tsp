import WheelEntropy
import Wheel64
import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Interpreting the integer certificate for the density-13/2 wheel as a
bound for the real entropy exponent on its entire checker-density range. -/
namespace CertifiedEntropy
open WheelEntropy (Row scale spectralScale reduce smallProduct)

abbrev Term := (ℕ × ℕ) × ℕ
def fraction (p : ℕ × ℕ) : ℚ := (p.1 : ℚ) / p.2
def valid (p : Term) : Prop := 0 < p.1.1 ∧ 0 < p.1.2 ∧ p.2 < 2^20

private def step (v : ℕ × ℕ) (p : Term) :=
  (v.1 * WheelEntropy.power 20 p.1.1 p.2, v.2 * WheelEntropy.power 20 p.1.2 p.2)

noncomputable def logRatio (p : ℕ × ℕ) := Real.log (p.1 : ℝ) - Real.log (p.2 : ℝ)
noncomputable def weightedLog (p : Term) := (p.2 : ℝ) * logRatio p.1

private theorem fold_sound (xs : List Term) (h : ∀ p ∈ xs, valid p) (n d : ℕ)
    (hn : 0 < n) (hd : 0 < d) :
    0 < (xs.foldl step (n,d)).1 ∧
    logRatio (xs.foldl step (n,d)) = logRatio (n,d) + (xs.map weightedLog).sum := by
  induction xs generalizing n d with
  | nil => simp [hn]
  | cons p ps ih =>
    obtain ⟨⟨a,b⟩,e⟩ := p
    have good := h ((a,b),e) (by simp)
    change 0 < a ∧ 0 < b ∧ e < 2^20 at good
    obtain ⟨ha,hb,he⟩ := good
    have ht : ∀ q ∈ ps, valid q := fun q hq => h q (by simp [hq])
    have sub := ih ht (n*a^e) (d*b^e) (Nat.mul_pos hn (Nat.pow_pos ha))
      (Nat.mul_pos hd (Nat.pow_pos hb))
    simp only [List.foldl_cons, step, WheelEntropy.power_correct _ _ _ he,
      List.map_cons, List.sum_cons]
    refine ⟨sub.1, ?_⟩
    rw [sub.2]
    unfold weightedLog logRatio
    simp only [Nat.cast_mul, Nat.cast_pow, Prod.fst, Prod.snd]
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_pow]
    ring

/-- The Boolean integer product witnesses strict negativity of the sum of
real logarithms. Repeated squaring is checked by `WheelEntropy.power_correct`. -/
theorem smallProduct_sound (xs : List Term) (h : smallProduct xs = true) :
    (xs.map weightedLog).sum < 0 ∧ ∀ p ∈ xs, valid p := by
  change (_ && decide ((xs.foldl step (1,1)).1 < (xs.foldl step (1,1)).2)) = true at h
  obtain ⟨hg,hlt⟩ := Bool.and_eq_true_iff.mp h
  have good : ∀ p ∈ xs, valid p := by
    intro p hp
    obtain ⟨⟨a,b⟩,e⟩ := p
    change 0 < a ∧ 0 < b ∧ e < 2^20
    exact of_decide_eq_true (List.all_eq_true.mp hg _ hp)
  have q := fold_sound xs good 1 1 (by decide) (by decide)
  have numlt := of_decide_eq_true hlt
  have neg : logRatio (xs.foldl step (1,1)) < 0 := by
    unfold logRatio
    exact sub_neg.mpr (Real.log_lt_log (by exact_mod_cast q.1) (by exact_mod_cast numlt))
  rw [q.2] at neg
  exact ⟨by simpa [logRatio] using neg, good⟩

def normalized (w : ℕ) (xs : List Term) : List (ℚ × ℚ) :=
  xs.map (fun p => ((p.2 : ℚ) / w, fraction p.1))

noncomputable def score (terms : List (ℚ × ℚ)) : ℝ :=
  (terms.map (fun t => (t.1 : ℝ) * Real.log (t.2 : ℝ))).sum

theorem normalized_negative (w : ℕ) (hw : 0 < w) (xs : List Term) (ok : smallProduct xs = true) :
    score (normalized w xs) < 0 := by
  obtain ⟨neg,good⟩ := smallProduct_sound xs ok
  have hw' : (0:ℝ) < w := by exact_mod_cast hw
  suffices score (normalized w xs) * w = (xs.map weightedLog).sum by
    by_contra! hn
    nlinarith [mul_nonneg hn hw'.le]
  clear neg ok
  induction xs with
  | nil => simp [score, normalized]
  | cons q qs ih =>
    obtain ⟨⟨a,b⟩,e⟩ := q
    have head := good ((a,b),e) (by simp)
    change 0 < a ∧ 0 < b ∧ e < 2^20 at head
    obtain ⟨ha,hb,_⟩ := head
    have rec := ih (fun p hp => good p (by simp [hp]))
    change ((_ : ℝ) + score (normalized w qs)) * w = weightedLog ((a,b),e) + _
    rw [add_mul, rec]
    congr 1
    change (((e : ℚ) / w : ℚ) : ℝ) * Real.log ((fraction (a,b) : ℚ) : ℝ) * w = _
    simp only [fraction, weightedLog, logRatio, Rat.cast_div, Rat.cast_natCast, Prod.fst, Prod.snd]
    rw [Real.log_div (by positivity) (by positivity)]
    field_simp [hw'.ne']

def denominator (x : ℕ × ℕ) : ℕ := 22*x.2 / (22:ℕ).gcd x.2

def terms (r : Row) (x : ℕ × ℕ) : List Term :=
  let (a,b) := x
  let w := denominator x
  let s := scale
  let m := s^3 + 2*r.t^2*r.y + s*r.y^2
  [(reduce r.l spectralScale,w/11), (reduce (s^2) (r.t^2),(2-r.k)*(w/22)),
   (reduce m (s^3),w/2), (reduce (a*s^2) (b*r.z*r.y),a*(w/b)),
   (reduce (b-a) b,(b-a)*(w/b))]

def L (r : Row) := fraction (r.l,spectralScale)
def u (r : Row) := fraction (r.t,scale) * fraction (r.t,scale)
def y (r : Row) := fraction (r.y,scale)
def z (r : Row) := fraction (r.z,scale)
def coeff (r : Row) : ℚ := (2-(r.k:ℚ))/22
def mgf (r : Row) : ℚ := 1 + 2*u r*y r + y r*y r

def expected (r : Row) (x : ℚ) : List (ℚ × ℚ) :=
  [(1/11,L r),(coeff r,(u r)⁻¹),(1/2,mgf r),(x,x/(z r*y r)),(1-x,1-x)]

/-- A second small rational verification identifies every grouped base and
coefficient with the analytical one after gcd reduction and clearing exponents. -/
def layout (r : Row) (q : ℕ × ℕ) : Bool := decide (
  0 < denominator q ∧ 0 < fraction q ∧ fraction q < 1 ∧ 0 < z r*y r ∧
  normalized (denominator q) (terms r q) = expected r (fraction q))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
set_option allowUnsafeReducibility true in
attribute [local semireducible] Rat.mul Rat.inv Rat.add Rat.sub in
theorem rational_layout : WheelEntropy.rows.all (fun r => layout r r.left && layout r r.right) = true := by
  decide

noncomputable def constantTerm (r : Row) : ℝ :=
  ((1 / 11 : ℚ) : ℝ) * Real.log (L r : ℝ) + (coeff r : ℝ) * Real.log ((u r)⁻¹ : ℚ) +
  ((1 / 2 : ℚ) : ℝ) * Real.log (mgf r : ℝ)

/-- Actual real large-cut exponent for the 6,5 wheel. The negative
log(u) coefficient is written using log(u⁻¹). -/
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
    (hc : WheelEntropy.endpoint r q = true) :
    (0 < fraction q ∧ fraction q < 1) ∧ F r (fraction q : ℝ) < 0 := by
  obtain ⟨a,b⟩ := q
  obtain ⟨hw,ha,hb,hzy,id⟩ := of_decide_eq_true hl
  have hp : smallProduct (terms r (a,b)) = true := (Bool.and_eq_true_iff.mp hc).2
  have h := normalized_negative _ hw _ hp
  rw [id, expected_score r _ ha hzy] at h
  exact ⟨⟨ha,hb⟩,h⟩

theorem convex_affine_entropy (C D : ℝ) :
    ConvexOn ℝ (Set.Icc 0 1) (fun x => C - x*D - Real.binEntropy x) := by
  have aff : ConvexOn ℝ (Set.Icc (0:ℝ) 1) (fun x => C - x*D) := by
    refine ⟨convex_Icc _ _, fun x _ y _ a b _ _ hab => ?_⟩
    simp only [smul_eq_mul]
    apply le_of_eq
    linear_combination -C * hab
  exact aff.sub Real.strictConcave_binEntropy.concaveOn

/-- For every one of the eight actual rows, F is bounded above on its
entire real interval by a fixed strictly negative number. -/
theorem real_row_bound (r : Row) (hr : r ∈ WheelEntropy.rows) :
    ∃ margin : ℝ, 0 < margin ∧ ∀ x ∈ Set.Icc (fraction r.left : ℝ) (fraction r.right : ℝ),
      F r x ≤ -margin := by
  obtain ⟨ll,lr⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp rational_layout r hr)
  obtain ⟨el,er⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp WheelEntropy.entropy_certificate r hr)
  obtain ⟨⟨al,bl⟩,lf⟩ := endpoint_sound r r.left ll el
  obtain ⟨⟨ar,br⟩,rf⟩ := endpoint_sound r r.right lr er
  refine ⟨-max (F r (fraction r.left)) (F r (fraction r.right)), neg_pos.mpr (max_lt lf rf), ?_⟩
  intro x hx
  rw [neg_neg]
  apply (convex_affine_entropy (constantTerm r) _).le_max_of_mem_Icc _ _ hx
  · exact ⟨by exact_mod_cast al.le, by exact_mod_cast bl.le⟩
  · exact ⟨by exact_mod_cast ar.le, by exact_mod_cast br.le⟩

def covers (stop : ℕ × ℕ) : (ℕ × ℕ) → List Row → Bool
  | start, [] => decide (start = stop)
  | start, r::rs => decide (start = r.left) && covers stop r.right rs

theorem cover_table : covers (1,2) (1,10000) WheelEntropy.rows = true := by decide

theorem cover_semantics (rs : List Row) (start stop : ℕ × ℕ) (h : covers stop start rs = true)
    (nontrivial : (fraction start : ℝ) < fraction stop) (x : ℝ)
    (hx : x ∈ Set.Icc (fraction start : ℝ) (fraction stop : ℝ)) :
    ∃ r ∈ rs, x ∈ Set.Icc (fraction r.left : ℝ) (fraction r.right : ℝ) := by
  induction rs generalizing start with
  | nil =>
    have eq : start = stop := of_decide_eq_true h
    subst start
    exact False.elim ((lt_irrefl _) nontrivial)
  | cons r rs ih =>
    obtain ⟨eq,rest⟩ := Bool.and_eq_true_iff.mp h
    have e : start = r.left := of_decide_eq_true eq
    subst start
    by_cases hxr : x ≤ (fraction r.right : ℝ)
    · exact ⟨r, by simp, hx.1, hxr⟩
    · have after := lt_of_not_ge hxr
      obtain ⟨t, ht, htx⟩ := ih r.right rest (after.trans_le hx.2) ⟨after.le,hx.2⟩
      exact ⟨t, by simp [ht], htx⟩

private theorem finite_margins {α : Type*} (rs : List α) (P : α → ℝ → Prop)
    (mono : ∀ r a b, a ≤ b → P r b → P r a)
    (each : ∀ r ∈ rs, ∃ e, 0 < e ∧ P r e) : ∃ e, 0 < e ∧ ∀ r ∈ rs, P r e := by
  induction rs with
  | nil => exact ⟨1, zero_lt_one, by simp⟩
  | cons h t ih =>
    obtain ⟨e,he,hh⟩ := each h (by simp)
    obtain ⟨f,hf,hf'⟩ := ih (fun r hr => each r (by simp [hr]))
    refine ⟨min e f, lt_min he hf, ?_⟩
    intro r hr
    rcases List.mem_cons.mp hr with rfl | ht
    · exact mono _ _ _ (min_le_left _ _) hh
    · exact mono _ _ _ (min_le_right _ _) (hf' _ ht)

/-- One strictly positive margin works throughout the entire closed real
interval. Each density is covered by a row with its certified parameters. -/
theorem uniform_real_exponent : ∃ η : ℝ, 0 < η ∧ ∀ x ∈ Set.Icc (1/10000 : ℝ) (1/2),
    ∃ r ∈ WheelEntropy.rows, x ∈ Set.Icc (fraction r.left : ℝ) (fraction r.right : ℝ) ∧
      F r x ≤ -η := by
  let P := fun (r : Row) (c : ℝ) => ∀ x ∈ Set.Icc (fraction r.left : ℝ) (fraction r.right : ℝ),
    F r x ≤ -c
  have mono : ∀ r a b, a ≤ b → P r b → P r a := by
    intro r a b hab h x hx
    exact (h x hx).trans (neg_le_neg hab)
  obtain ⟨η,hη,all⟩ := finite_margins WheelEntropy.rows P mono real_row_bound
  refine ⟨η,hη,?_⟩
  intro x hx
  obtain ⟨r,hr,inside⟩ := cover_semantics _ _ _ cover_table
    (by norm_num [fraction]) x (by simpa [fraction] using hx)
  exact ⟨r,hr,inside,all r hr x inside⟩

end CertifiedEntropy

namespace CertifiedEntropy.W64
open WheelEntropy (reduce scale spectralScale smallProduct)
open Wheel64 (Row Regime)

def common (r : Row) : ℕ := if r.regime = .low then 1728 else 54
def w (r : Row) (q : ℕ × ℕ) := common r*q.2 / (common r).gcd q.2

def terms (r : Row) (x : ℕ × ℕ) : List Term :=
  let (a,b) := x
  let W := w r x
  let s := scale
  let m := s^6 + 2*r.t^4*r.tilt*r.y + s^4*r.y^2
  [(reduce r.bound spectralScale,W/27),(reduce s r.t,(4-r.k)*5*(W/54)),
   (reduce m (s^6),W/2),(reduce (a*s^2) (b*r.z*r.y),a*(W/b)),
   (reduce (b-a) b,(b-a)*(W/b)),(reduce s r.tilt,if r.regime = .low then W/64 else 0)]

def L (r : Row) := fraction (r.bound,spectralScale)
def t (r : Row) := fraction (r.t,scale)
def u (r : Row) := t r * t r * t r * t r
def v (r : Row) := fraction (r.tilt,scale)
def y (r : Row) := fraction (r.y,scale)
def z (r : Row) := fraction (r.z,scale)
def coeff (r : Row) : ℚ := (4-(r.k:ℚ))*5/54
def tiltCoeff (r : Row) : ℚ := if r.regime = .low then 1/64 else 0
def mgf (r : Row) : ℚ := 1 + 2*u r*v r*y r + y r*y r

def expected (r : Row) (x : ℚ) : List (ℚ × ℚ) :=
  [(1/27,L r),(coeff r,(t r)⁻¹),(1/2,mgf r),(x,x/(z r*y r)),(1-x,1-x),
   (tiltCoeff r,(v r)⁻¹)]

def layout (r : Row) (q : ℕ × ℕ) : Bool := decide (
  0 < w r q ∧ 0 < fraction q ∧ fraction q < 1 ∧ 0 < z r*y r ∧
  normalized (w r q) (terms r q) = expected r (fraction q))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
set_option allowUnsafeReducibility true in
attribute [local semireducible] Rat.mul Rat.inv Rat.add Rat.sub in
theorem rational_layout : Wheel64.rows.all (fun r => layout r r.left && layout r r.right) = true := by
  decide

noncomputable def constantTerm (r : Row) : ℝ :=
  ((1/27:ℚ):ℝ)*Real.log (L r : ℝ) + (coeff r : ℝ)*Real.log ((t r)⁻¹ : ℚ) +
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
    (hc : Wheel64.endpoint r q = true) :
    (0 < fraction q ∧ fraction q < 1) ∧ F r (fraction q : ℝ) < 0 := by
  obtain ⟨a,b⟩ := q
  obtain ⟨hw,ha,hb,hzy,id⟩ := of_decide_eq_true hl
  have hp : smallProduct (terms r (a,b)) = true := (Bool.and_eq_true_iff.mp hc).2
  have h := normalized_negative _ hw _ hp
  rw [id, expected_score r _ ha hzy] at h
  exact ⟨⟨ha,hb⟩,h⟩

theorem real_row_bound (r : Row) (hr : r ∈ Wheel64.rows) :
    ∃ margin : ℝ, 0 < margin ∧ ∀ x ∈ Set.Icc (fraction r.left : ℝ) (fraction r.right : ℝ),
      F r x ≤ -margin := by
  obtain ⟨ll,lr⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp rational_layout r hr)
  obtain ⟨el,er⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp Wheel64.entropy_certificate r hr)
  obtain ⟨⟨al,bl⟩,lf⟩ := endpoint_sound r r.left ll el
  obtain ⟨⟨ar,br⟩,rf⟩ := endpoint_sound r r.right lr er
  refine ⟨-max (F r (fraction r.left)) (F r (fraction r.right)), neg_pos.mpr (max_lt lf rf), ?_⟩
  intro x hx
  rw [neg_neg]
  apply (convex_affine_entropy (constantTerm r) _).le_max_of_mem_Icc _ _ hx
  · exact ⟨by exact_mod_cast al.le, by exact_mod_cast bl.le⟩
  · exact ⟨by exact_mod_cast ar.le, by exact_mod_cast br.le⟩

theorem cover_semantics (rs : List Row) (start : ℕ × ℕ) (h : Wheel64.coverFrom start rs = true)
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

/-- **Both matching regimes, all real densities, one uniform margin.** -/
theorem uniform_real_exponent : ∃ η : ℝ, 0 < η ∧ ∀ high : Bool,
    ∀ x ∈ Set.Icc (1/10000 : ℝ) (1/2), ∃ r ∈ Wheel64.rows,
      applicable high r = true ∧ x ∈ Set.Icc (fraction r.left : ℝ) (fraction r.right : ℝ) ∧
        F r x ≤ -η := by
  let P := fun (r : Row) (c : ℝ) => ∀ x ∈ Set.Icc (fraction r.left : ℝ) (fraction r.right : ℝ),
    F r x ≤ -c
  have mono : ∀ r a b, a ≤ b → P r b → P r a := by
    intro r a b hab h x hx
    exact (h x hx).trans (neg_le_neg hab)
  obtain ⟨η,hη,all⟩ := finite_margins Wheel64.rows P mono real_row_bound
  refine ⟨η,hη,?_⟩
  intro high x hx
  have table : Wheel64.coverFrom (1,10000) (Wheel64.rows.filter (applicable high)) = true := by
    cases high
    · exact Wheel64.both_regimes_cover.1
    · exact Wheel64.both_regimes_cover.2
  obtain ⟨r,hr,inside⟩ := cover_semantics _ _ table (by norm_num [fraction]) x (by simpa [fraction] using hx)
  obtain ⟨member,regime⟩ := List.mem_filter.mp hr
  exact ⟨r,member,regime,inside,all r member x inside⟩

end CertifiedEntropy.W64
