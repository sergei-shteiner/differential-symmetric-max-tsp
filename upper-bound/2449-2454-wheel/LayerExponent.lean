import CertifiedEntropy
import BinomialMode
import WheelProofRows

/-! From a counted checker layer of the 6.5 wheel to the certified real
exponential bound. The binomial coefficient and all exponents are exact. -/
namespace LayerExponent
noncomputable section
open CertifiedEntropy
open WheelEntropy (Row scale)

def rate (j m : ℕ) : ℝ := (j : ℝ) / m

private theorem complement_rate {a b : ℕ} (hm : 0 < a+b) :
    1-rate a (a+b) = (b:ℝ)/(a+b) := by
  unfold rate
  push_cast
  have hm' : (0:ℝ) < a+b := by exact_mod_cast hm
  field_simp

theorem modal_log (a b : ℕ) (ha : 0 < a) (hb : 0 < b) :
    (a+b:ℝ)*Real.binEntropy (rate a (a+b)) ≤
      Real.log ((a+b:ℕ).choose a : ℝ) + Real.log ((a+b:ℝ)+1) := by
  have h := WheelBinomial.binomial_denominator a b hb
  unfold WheelBinomial.term at h
  simp only [Nat.add_sub_cancel_left] at h
  have hp : 0 < (a+b:ℕ).choose a := Nat.choose_pos (by omega)
  have raw : (a+b:ℝ)^(a+b) ≤ ((a+b:ℝ)+1)*((a+b:ℕ).choose a:ℝ) * (a:ℝ)^a * (b:ℝ)^b := by
    exact_mod_cast (show (a+b)^(a+b) ≤ (a+b+1)*(a+b).choose a*a^a*b^b by simpa [mul_assoc] using h)
  have hc : (0:ℝ) < ((a+b:ℕ).choose a:ℝ) := by exact_mod_cast hp
  have ha' : (0:ℝ) < a := by exact_mod_cast ha
  have hb' : (0:ℝ) < b := by exact_mod_cast hb
  have hm' : (0:ℝ) < a+b := by positivity
  have logs := Real.log_le_log (by positivity) raw
  simp (disch := positivity) only [Real.log_mul, Real.log_pow, Nat.cast_add] at logs
  rw [Real.binEntropy, complement_rate (by omega)]
  simp only [rate, Nat.cast_add, Real.log_inv, Real.log_div ha'.ne' hm'.ne', Real.log_div hb'.ne' hm'.ne']
  have e : (a+b:ℝ)*(a/(a+b)) = a := by field_simp
  have f : (a+b:ℝ)*(b/(a+b)) = b := by field_simp
  linear_combination (norm := ring_nf) logs +
    (-Real.log (a:ℝ)+Real.log (a+b:ℝ))*e + (-Real.log (b:ℝ)+Real.log (a+b:ℝ))*f
  exact le_rfl

abbrev LT (r : Row) : ℝ := (fraction (r.t,scale) : ℝ)
abbrev LY (r : Row) : ℝ := (y r : ℝ)
abbrev LZ (r : Row) : ℝ := (z r : ℝ)
abbrev LEig (r : Row) : ℝ := (L r : ℝ)
abbrev LM (r : Row) : ℝ := (mgf r : ℝ)

theorem row_positive (r : Row) (hr : r ∈ WheelEntropy.rows) :
    0 < LT r ∧ 0 < LY r ∧ 0 < LZ r ∧ 0 < LEig r ∧ 0 < LM r ∧ r.k ≤ 2 := by
  have h := List.all_eq_true.mp WheelEntropy.spectral_certificate r hr
  unfold WheelEntropy.spectral at h
  obtain ⟨_,hl,ht,_,hz,hy,hk,_⟩ := of_decide_eq_true h
  have : 0 < (scale : ℝ) := by norm_num [WheelEntropy.scale]
  have : 0 < (WheelEntropy.spectralScale : ℝ) := by norm_num [WheelEntropy.spectralScale]
  simp only [LT,LY,LZ,LEig,LM,mgf,u,L,y,z,fraction, Rat.cast_add, Rat.cast_mul,
    Rat.cast_div, Rat.cast_natCast, Rat.cast_ofNat, Rat.cast_one]
  exact ⟨by positivity, by positivity, by positivity, by positivity, by positivity, hk⟩

/-- Finite positive factors, before replacing the product by exp(mF). -/
noncomputable def layerProduct (r : Row) (periods pairs j other : ℕ) (x : ℝ) :=
    LEig r^periods * LM r^pairs * (x/(LZ r * LY r))^j * (1-x)^other /
      LT r^((2-r.k)*periods)

theorem product_identity (r : Row) (hr : r ∈ WheelEntropy.rows) (a n j q : ℕ)
    (hm : j+q = 11*a) (hp : j+q = 2*n) (hj : 0 < j) (hq : 0 < q) :
    layerProduct r a n j q (rate j (j+q)) = Real.exp ((j+q:ℝ)*F r (rate j (j+q))) := by
  obtain ⟨ht,hy,hz,hL,hM,hk⟩ := row_positive r hr
  let x := rate j (j+q)
  have mass : (0:ℝ) < j+q := by positivity
  have pos : 0 < x := by dsimp [x,rate]; positivity
  have rem : 0 < 1-x := by dsimp [x]; rw [complement_rate (by omega)]; positivity
  have jval : (j+q:ℝ)*x = j := by dsimp [x,rate]; push_cast; field_simp
  have qval : (j+q:ℝ)*(1-x) = q := by linarith [jval]
  have mval : (j+q:ℝ) = 11*a := by exact_mod_cast hm
  have nval : (j+q:ℝ) = 2*n := by exact_mod_cast hp
  have xyz : (0:ℝ) < LZ r * LY r := by positivity
  have valpos : 0 < layerProduct r a n j q x := by unfold layerProduct; positivity
  change layerProduct r a n j q x = _
  rw [← Real.log_injOn_pos.eq_iff valpos (Real.exp_pos _)]
  rw [Real.log_exp]
  change Real.log (layerProduct r a n j q x) = (j+q:ℝ)*F r x
  unfold layerProduct F constantTerm coeff
  simp (disch := positivity) only [Real.log_div, Real.log_mul, Real.log_pow, Nat.cast_mul,
    Nat.cast_sub hk, Rat.cast_sub, Rat.cast_div, Rat.cast_ofNat, Rat.cast_one, Rat.cast_natCast,
    Rat.cast_inv, Real.log_inv, Real.binEntropy, Rat.cast_mul, u]
  change _ = (j+q:ℝ) * ((1 / 11 * Real.log (LEig r) + (2 - r.k) / 22 *
    -(Real.log (LT r) + Real.log (LT r)) + 1 / 2 * Real.log (LM r) - x * (Real.log (LZ r) + Real.log (LY r))) -
    (x * -Real.log x + (1-x) * -Real.log (1-x)))
  linear_combination (norm := ring_nf)
    (Real.log (LEig r) / (-11) + (2 - r.k) * Real.log (LT r) / 11) * mval -
    Real.log (LM r) / 2 * nval +
    (Real.log (LZ r) + Real.log (LY r) - Real.log x) * jval - Real.log (1-x) * qval

/-- Convert the exact first-moment bound to the single-layer real bound. -/
theorem from_count (r : Row) (hr : r ∈ WheelEntropy.rows) (a n j q : ℕ)
    (hm : j+q = 11*a) (hp : j+q = 2*n) (hj : 0 < j) (hq : 0 < q)
    (bad population : ℝ) (hP : 0 < population)
    (raw : LZ r^j * ((j+q:ℕ).choose j : ℝ) * LY r^j * LT r^((2-r.k)*a) * bad ≤
      2 * population * LM r^n * LEig r^a) :
    bad ≤ 2*population*((j+q:ℝ)+1)*Real.exp ((j+q:ℝ)*F r (rate j (j+q))) := by
  by_cases hb : 0 < bad
  · obtain ⟨ht,hy,hz,hL,hM,_⟩ := row_positive r hr
    let x := rate j (j+q)
    have pos : 0 < x := by dsimp [x,rate]; positivity
    have rem : 0 < 1-x := by dsimp [x]; rw [complement_rate (by omega)]; positivity
    have cc : (0:ℝ) < ((j+q:ℕ).choose j : ℝ) := by exact_mod_cast Nat.choose_pos (Nat.le_add_right j q)
    have id := congrArg Real.log (product_identity r hr a n j q hm hp hj hq)
    change Real.log (layerProduct r a n j q x) = Real.log (Real.exp ((j+q:ℝ)*F r x)) at id
    unfold layerProduct at id
    have logs := Real.log_le_log (by positivity) raw
    have mode := modal_log j q hj hq
    change (j+q:ℝ)*Real.binEntropy x ≤ _ at mode
    have jval : (j+q:ℝ)*x = j := by dsimp [x,rate]; push_cast; field_simp
    have qval : (j+q:ℝ)*(1-x) = q := by linarith [jval]
    rw [Real.binEntropy, Real.log_inv, Real.log_inv, mul_add, ← mul_assoc, jval, ← mul_assoc, qval] at mode
    simp (disch := positivity) only [Real.log_div, Real.log_mul, Real.log_pow, Real.log_exp] at logs id
    change bad ≤ 2*population*((j+q:ℝ)+1)*Real.exp ((j+q:ℝ)*F r x)
    apply (Real.log_le_log_iff hb (by positivity)).mp
    simp (disch := positivity) only [Real.log_div, Real.log_mul, Real.log_pow, Real.log_exp]
    linarith
  · exact (le_of_not_gt hb).trans (by positivity)

private theorem divNat_rat (v d : ℕ) : (NNRat.divNat v d : ℚ) = fraction (v,d) := by
  simp [fraction, NNRat.coe_divNat, Rat.divInt_eq_div]

open WheelProofPeriod WheelProofMatching WheelProofCircle WheelProofCuts

/-- A bound on the actual number of deficient-cut permutations, with no
first-moment inequality assumed. The wheel is the specific 6,5 labelled
cycle and the matching is sampled by permuting `2*n` slots. -/
theorem actual_layer (r : Row) (hr : r ∈ WheelEntropy.rows) (a n j q : ℕ)
    (hp : j+q=2*n) (hj : 0<j) (hq : 0<q)
    (e : Fin (rep wheel65 (a+1)).length ≃ Slots n) :
    ((failingPerms (j := j) (cycleArcs e (marks (rep wheel65 (a+1))))).card : ℝ) ≤
     2 * (Fintype.card (Equiv.Perm (Slots n)):ℝ) * ((j+q:ℝ)+1) *
       Real.exp ((j+q:ℝ)*F r (rate j (j+q))) := by
  have sizes := Fintype.card_congr e
  simp only [Slots, Fintype.card_fin, Fintype.card_prod, Fintype.card_bool,
    (wheel_sizes (a+1)).1] at sizes
  have hm : j+q = 11*(a+1) := by omega
  apply from_count r hr (a+1) n j q hm hp hj hq
  · exact_mod_cast (Fintype.card_pos : 0 < Fintype.card (Equiv.Perm (Slots n)))
  · have hn := WheelProofRows.row_cut r hr a n j e
    change (_:ℚ) ≤ _ at hn
    rw [← hp] at hn
    push_cast at hn
    simp only [WheelProofRows.z, WheelProofRows.y, WheelProofRows.t, WheelProofRows.eigen,
      divNat_rat] at hn
    have toReal := (Rat.cast_le (K := ℝ)).mpr hn
    push_cast at toReal
    simpa [LZ,LY,LT,LM,LEig,mgf,u,z,y,L,fraction, pow_two] using toReal

/-- The actual layer probabilities decay uniformly. The only inputs are
the checker number, labelling and large-layer range. There is no assumed
entropy margin, moment bound, or graph-expansion hypothesis. -/
theorem uniform_large_layer : ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧ ∀ (a n j : ℕ)
    (e : Fin (rep wheel65 (a+1)).length ≃ Slots n),
    rate j (2*n) ∈ Set.Icc (1/10000:ℝ) (1/2) →
    ((failingPerms (j := j) (cycleArcs e (marks (rep wheel65 (a+1))))).card : ℝ) /
      Fintype.card (Equiv.Perm (Slots n)) ≤ 2*((2*n:ℕ)+1:ℝ)*(ρ^(2*n)) := by
  obtain ⟨η,hη,cert⟩ := CertifiedEntropy.uniform_real_exponent
  refine ⟨Real.exp (-η), Real.exp_pos _, (Real.exp_lt_one_iff).mpr (neg_neg_of_pos hη), ?_⟩
  intro a n j e range
  have sizes := Fintype.card_congr e
  simp only [Slots, Fintype.card_fin, Fintype.card_prod, Fintype.card_bool,
    (wheel_sizes (a+1)).1] at sizes
  have mpos : 0 < 2*n := by omega
  have rmpos : (0:ℝ) < ↑(2*n:ℕ) := by exact_mod_cast mpos
  have lo := (le_div_iff₀ rmpos).mp range.1
  have hi := (div_le_iff₀ rmpos).mp range.2
  have rj : (0:ℝ) < j := by linarith
  have less : (j:ℝ) < (2*n:ℕ) := by linarith
  have hj : 0 < j := by exact_mod_cast rj
  have ltj : j < 2*n := by exact_mod_cast less
  have sum : j+(2*n-j) = 2*n := by omega
  obtain ⟨r,hr,_,decay⟩ := cert _ range
  have bound := actual_layer r hr a n j (2*n-j) sum hj (by omega) e
  have realSum : (j:ℝ) + (2*n-j:ℕ) = ↑(2*n:ℕ) := by exact_mod_cast sum
  rw [sum,realSum] at bound
  have exponent := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left decay rmpos.le)
  rw [Real.exp_nat_mul (-η) (2*n)] at exponent
  apply (div_le_iff₀ (by exact_mod_cast (Fintype.card_pos : 0 < Fintype.card (Equiv.Perm (Slots n))))).mpr
  apply bound.trans
  calc
    _ ≤ 2*(Fintype.card (Equiv.Perm (Slots n)):ℝ)*((2*n:ℕ)+1:ℝ)*(Real.exp (-η))^(2*n) :=
      mul_le_mul_of_nonneg_left exponent (by positivity)
    _ = _ := by ring

def macroLayers (m : ℕ) : Finset ℕ := (Finset.range m).filter (fun j =>
  rate j m ∈ Set.Icc (1/10000:ℝ) (1/2))

/-- Probability of the union of actual deficient-cut events in all large
layers. The right side is exactly the geometric majorant in `WheelLimits.large_total`. -/
theorem macro_union : ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧ ∀ (a n : ℕ)
    (e : Fin (rep wheel65 (a+1)).length ≃ Slots n),
    (((macroLayers (2*n)).biUnion (fun j => failingPerms (j := j)
      (cycleArcs e (marks (rep wheel65 (a+1)))))).card : ℝ) /
      Fintype.card (Equiv.Perm (Slots n)) ≤
    2 * (2*n:ℕ) * (((2*n:ℕ):ℝ)+1) * ρ^(2*n) := by
  classical
  obtain ⟨ρ,hρ,hρ',each⟩ := uniform_large_layer
  refine ⟨ρ,hρ,hρ',?_⟩
  intro a n e
  let m := 2*n
  let B := fun j => failingPerms (j := j) (cycleArcs e (marks (rep wheel65 (a+1))))
  let P : ℝ := Fintype.card (Equiv.Perm (Slots n))
  let C := 2*((m:ℝ)+1)*ρ^m
  have hP : 0 < P := by dsimp [P]; exact_mod_cast (Fintype.card_pos : 0 < Fintype.card (Equiv.Perm (Slots n)))
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hcount := Finset.card_biUnion_le (s := macroLayers m) (t := B)
  have hcount' : (((macroLayers m).biUnion B).card : ℝ) ≤ ∑ j ∈ macroLayers m, ((B j).card : ℝ) := by
    exact_mod_cast hcount
  have card : (macroLayers m).card ≤ m :=
    (Finset.card_le_card (Finset.filter_subset _ _)).trans_eq (Finset.card_range _)
  have sub (j : ℕ) (hj : j ∈ macroLayers m) : ((B j).card : ℝ)/P ≤ C :=
    each a n j e (Finset.mem_filter.mp hj).2
  change (((macroLayers m).biUnion B).card : ℝ)/P ≤ 2*(m:ℝ)*((m:ℝ)+1)*ρ^m
  calc
    _ ≤ (∑ j ∈ macroLayers m, ((B j).card : ℝ))/P := div_le_div_of_nonneg_right hcount' hP.le
    _ = ∑ j ∈ macroLayers m, ((B j).card : ℝ)/P := Finset.sum_div ..
    _ ≤ ∑ _j ∈ macroLayers m, C := Finset.sum_le_sum sub
    _ = ((macroLayers m).card : ℝ)*C := by simp
    _ ≤ (m:ℝ)*C := mul_le_mul_of_nonneg_right (by exact_mod_cast card) hC
    _ = _ := by dsimp [C]; ring

end
end LayerExponent
