import WheelProofCuts
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Finite small-cut estimates. A uniform permutation places labelled checkers in pairs of slots.
The matching estimate below is a finite probability bound for an actual fixed checker subset.
Both wheel designs need only that marked gaps are separated by at least five checker steps. -/
namespace TinyCuts
open Finset WheelProofMatching WheelProofCuts
open scoped BigOperators

/-- Set of matching pairs having *both* endpoints selected. -/
def fullRows {n : ℕ} (s : Finset (Slots n)) : Finset (Fin n) :=
  univ.filter (fun i => (i,false) ∈ s ∧ (i,true) ∈ s)

theorem count_rows {n : ℕ} (s : Finset (Slots n)) :
    2*(fullRows s).card + crosses s = s.card := by
  rw [← selected_card s]
  unfold fullRows crosses
  rw [Finset.card_filter]
  rw [Finset.mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  by_cases l : (i,false) ∈ s <;> by_cases r : (i,true) ∈ s <;>
    simp [pairLabels, cross, selected, ones, l, r]

def pairEndSet {n h : ℕ} (j : Layer (Fin n) h) : Layer (Slots n) (2*h) :=
  ⟨j.val ×ˢ (univ : Finset Bool), mem_powersetCard.mpr
    ⟨subset_univ _, by simp [card_product, (mem_powersetCard.mp j.property).2, Nat.mul_comm]⟩⟩

theorem pairEndSet_inj {n h : ℕ} : Function.Injective (@pairEndSet n h) := by
  intro j k eq
  apply Subtype.ext
  ext i
  have same := congrArg (fun p : Layer (Slots n) (2*h) => (i,false) ∈ p.val) eq
  simpa [pairEndSet] using iff_of_eq same

def allPairEnds (n h : ℕ) : Finset (Layer (Slots n) (2*h)) :=
  univ.image (@pairEndSet n h)

theorem card_allPairEnds (n h : ℕ) : (allPairEnds n h).card = n.choose h := by
  simp [allPairEnds, card_image_of_injective _ pairEndSet_inj, Layer]

/-- For a specified set of 2h labels the exact chance it is internally paired
is binom(n,h)/binom(2n,2h), in a uniform perfect matching on 2n checkers. -/
theorem paired_exact {n h : ℕ} (e : Layer (Slots n) (2*h)) :
    ((2*n).choose (2*h) : ℚ≥0) *
      (∑ π : Equiv.Perm (Slots n), (if permute π e ∈ allPairEnds n h then 1 else 0 : ℚ≥0)) =
      Fintype.card (Equiv.Perm (Slots n)) * n.choose h := by
  have hu := uniform_layer e (fun t => if t ∈ allPairEnds n h then 1 else 0)
  have sumhit {X : Type} [Fintype X] [DecidableEq X] (S : Finset X) :
      (∑ t, (if t ∈ S then 1 else 0 : ℚ≥0)) = S.card := by simp
  have slots : Fintype.card (Slots n) = 2*n := by simp [Slots, Nat.mul_comm]
  rw [sumhit, card_allPairEnds, slots] at hu
  exact hu

def candidates {n : ℕ} (s : Finset (Slots n)) (h : ℕ) : Finset (Layer (Slots n) (2*h)) :=
  univ.filter (fun e => e.val ⊆ s)

def candidates_equiv {n h : ℕ} (s : Finset (Slots n)) :
    ↥(candidates s h) ≃ ↥(s.powersetCard (2*h)) where
  toFun e := ⟨e.val.val, mem_powersetCard.mpr
    ⟨(mem_filter.mp e.property).2, (mem_powersetCard.mp e.val.property).2⟩⟩
  invFun e :=
    ⟨⟨e.val, mem_powersetCard.mpr ⟨subset_univ _, (mem_powersetCard.mp e.property).2⟩⟩,
      mem_filter.mpr ⟨mem_univ _, (mem_powersetCard.mp e.property).1⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem card_candidates {n : ℕ} (s : Finset (Slots n)) (h : ℕ) :
    (candidates s h).card = s.card.choose (2*h) := by
  simpa only [Fintype.card_coe, card_powersetCard] using Fintype.card_congr (candidates_equiv (h := h) s)

/-- Extract the preimages of h wholly selected rows as an actual witness
among the binom(s,2h) endpoint sets inside the original checker subset. -/
theorem fullRows_witness {n k h : ℕ} (s : Layer (Slots n) k) (π : Equiv.Perm (Slots n))
    (enough : h ≤ (fullRows (permute π s).val).card) :
    ∃ e ∈ candidates s.val h, permute π e ∈ allPairEnds n h := by
  obtain ⟨j, subset, card⟩ := exists_subset_card_eq enough
  let rows : Layer (Fin n) h := ⟨j, mem_powersetCard.mpr ⟨subset_univ _, card⟩⟩
  let e := permute π.symm (pairEndSet rows)
  have eq : permute π e = pairEndSet rows := (permuteEquiv π).right_inv _
  refine ⟨e, mem_filter.mpr ⟨mem_univ _, ?_⟩, ?_⟩
  · apply (map_subset_map (f := π.toEmbedding)).mp
    change (permute π e).val ⊆ (permute π s).val
    rw [eq]
    rintro ⟨i,b⟩ hi
    have h := (mem_filter.mp (subset (mem_product.mp hi).1)).2
    cases b
    · exact h.1
    · exact h.2
  · rw [eq]
    exact mem_image.mpr ⟨rows, mem_univ _, rfl⟩

/-- Uniform labelled perfect matching: probability of at least h internal
edges in a fixed k-set, bounded by binom(k,2h)binom(n,h)/binom(2n,2h). -/
theorem internal_pairs_bound {n k h : ℕ} (s : Layer (Slots n) k) :
    ((2*n).choose (2*h) : ℚ≥0) * (∑ π : Equiv.Perm (Slots n),
      (if h ≤ (fullRows (permute π s).val).card then 1 else 0 : ℚ≥0)) ≤
      k.choose (2*h) * (Fintype.card (Equiv.Perm (Slots n)) * (n.choose h : ℚ≥0)) := by
  classical
  let events := candidates s.val h
  have union := indicator_union events (fun π e => permute π e ∈ allPairEnds n h)
  have sub : (∑ π : Equiv.Perm (Slots n),
      (if h ≤ (fullRows (permute π s).val).card then 1 else 0 : ℚ≥0)) ≤
      ∑ π, (if ∃ e ∈ events, permute π e ∈ allPairEnds n h then 1 else 0 : ℚ≥0) := by
    apply sum_le_sum
    intro π _
    split_ifs with a b b
    · rfl
    · exact False.elim (b (fullRows_witness s π a))
    all_goals rfl
  calc
    _ ≤ ((2*n).choose (2*h) : ℚ≥0) *
      ∑ e ∈ events, ∑ π : Equiv.Perm (Slots n),
        (if permute π e ∈ allPairEnds n h then 1 else 0 : ℚ≥0) :=
      mul_le_mul_left' (sub.trans union) _
    _ = _ := by
      rw [Finset.mul_sum]
      simp_rw [paired_exact]
      simp [events, card_candidates, (mem_powersetCard.mp s.property).2, nsmul_eq_mul]

theorem choose_square {n h : ℕ} : n.choose h * n.choose h ≤ (2*n).choose (2*h) := by
  rw [two_mul n, Nat.add_choose_eq]
  have ht : (h,h) ∈ Finset.antidiagonal (2*h) := by simp [two_mul]
  exact Finset.single_le_sum (f := fun ij : ℕ × ℕ => n.choose ij.1 * n.choose ij.2)
    (fun _ _ => Nat.zero_le _) ht


/-- Endpoint-set probability estimate using two equal halves of the checker set
instead of the double-factorial product. -/
theorem matching_factor {n h k : ℕ} (cap : 2*h ≤ k) (short : k < 2*n) :
    (n.choose h : ℚ) ≤ ((2*n).choose (2*h) : ℚ) *
      ((k : ℚ) / (2*n-k : ℕ))^h := by
  have hn : h ≤ n := by omega
  have A : (0:ℚ) < (n+1-h : ℕ) := by exact_mod_cast (show 0<n+1-h by omega)
  have D : (0:ℚ) < (2*n-k : ℕ) := by exact_mod_cast (show 0<2*n-k by omega)
  have fpos : (0:ℚ) < h.factorial := by exact_mod_cast h.factorial_pos
  have ch : (0:ℚ) < n.choose h := by exact_mod_cast (Nat.choose_pos hn)
  have fac : (h.factorial : ℚ) ≤ (h:ℚ)^h := by exact_mod_cast Nat.factorial_le_pow h
  have powC := (div_le_iff₀ fpos).mp (Nat.pow_le_choose (α := ℚ) h n)
  have pa : ((n+1-h:ℕ) : ℚ)^h ≤ (n.choose h : ℚ) * (h:ℚ)^h :=
    powC.trans (mul_le_mul_of_nonneg_left fac ch.le)
  have root : (h:ℚ)/((n+1-h:ℕ):ℚ) ≤ (k:ℚ)/((2*n-k:ℕ):ℚ) := by
    apply (div_le_div_iff₀ A D).mpr
    rw [Nat.cast_sub (show h ≤ n+1 by omega), Nat.cast_sub short.le]
    push_cast
    have hn' : (2*h:ℚ) ≤ k := by exact_mod_cast cap
    nlinarith [mul_le_mul_of_nonneg_right hn' (Nat.cast_nonneg n : (0:ℚ) ≤ n)]
  have one : (1:ℚ) ≤ (n.choose h : ℚ) * ((k:ℚ)/((2*n-k:ℕ):ℚ))^h := by
    calc
      1 ≤ (n.choose h : ℚ) * ((h:ℚ)/((n+1-h:ℕ):ℚ))^h := by
        rw [div_pow, ← mul_div_assoc, le_div_iff₀ (pow_pos A h), one_mul]
        exact pa
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (div_nonneg (Nat.cast_nonneg h) A.le) root h) ch.le
  have sq : (n.choose h : ℚ) * n.choose h ≤ (2*n).choose (2*h) := by exact_mod_cast choose_square (n:=n) (h:=h)
  calc
    _ = (n.choose h : ℚ)*1 := by ring
    _ ≤ (n.choose h : ℚ)*((n.choose h : ℚ)*((k:ℚ)/((2*n-k:ℕ):ℚ))^h) :=
      mul_le_mul_of_nonneg_left one ch.le
    _ ≤ _ := by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right sq (pow_nonneg (div_nonneg (Nat.cast_nonneg k) D.le) h)

theorem choose_le_power_two (n j : ℕ) : n.choose j ≤ 2^n := by
  let u := (univ : Finset (Fin n))
  have sub : u.powersetCard j ⊆ u.powerset := fun _ he => mem_powerset.mpr (mem_powersetCard.mp he).1
  simpa [u] using card_le_card sub

/-- Bound for the *actual* finite uniform probability of h internal pairs. -/
theorem fixed_probability {n k h : ℕ} (s : Layer (Slots n) k)
    (cap : 2*h ≤ k) (short : k < 2*n) :
    (((∑ π : Equiv.Perm (Slots n),
      (if h ≤ (fullRows (permute π s).val).card then 1 else 0 : ℚ≥0)) : ℚ≥0) : ℚ) /
      Fintype.card (Equiv.Perm (Slots n)) ≤
      2^k * ((k:ℚ)/(2*n-k:ℕ))^h := by
  let u : ℚ≥0 := ∑ π : Equiv.Perm (Slots n),
    (if h ≤ (fullRows (permute π s).val).card then 1 else 0 : ℚ≥0)
  let N := Fintype.card (Equiv.Perm (Slots n))
  change (u:ℚ) / (N:ℚ) ≤ _
  have Npos : (0:ℚ) < N := by exact_mod_cast Fintype.card_pos
  have Cpos : (0:ℚ) < (2*n).choose (2*h) := by exact_mod_cast Nat.choose_pos (cap.trans short.le)
  have exactBound : ((2*n).choose (2*h) : ℚ) * (u:ℚ) ≤
      (k.choose (2*h):ℚ) * ((N:ℚ) * n.choose h) := by
    simpa only [NNRat.coe_mul, NNRat.coe_natCast, u, N] using
      NNRat.coe_le_coe.mpr (internal_pairs_bound s (h := h))
  have allSubs : (k.choose (2*h):ℚ) ≤ (2:ℚ)^k := by exact_mod_cast choose_le_power_two k (2*h)
  apply (div_le_iff₀ Npos).mpr
  apply (mul_le_mul_left Cpos).mp
  calc
    _ ≤ _ := exactBound
    _ ≤ (2:ℚ)^k * ((N:ℚ) * (((2*n).choose (2*h):ℚ) * ((k:ℚ)/(2*n-k:ℕ))^h)) :=
      mul_le_mul allSubs (mul_le_mul_of_nonneg_left (matching_factor cap short) Npos.le)
        (by positivity) (by positivity)
    _ = _ := by ring

/-- Per-gap version of the circle crossing saving. An unmarked gap does
not carry a contact. A marked gap can save one only when it touches a run. -/
theorem gap_saving (m x y c : Bool) (hc : c = true → m = true) :
    edgeCut x y + bit c ≤ arcCut m x y c + bit (m && (x || y)) := by
  cases m <;> cases x <;> cases y <;> cases c <;> simp_all [edgeCut, arcCut, bit]

def touches {I : Type*} [Fintype I] [DecidableEq I] {n : ℕ}
    (a : Arcs I n) (s : Finset (Slots n)) : ℕ :=
  ∑ i, bit (decide (i ∈ a.marks) && (decide (a.src i ∈ s) || decide (a.dst i ∈ s)))

def directCuts {I : Type*} [Fintype I] [DecidableEq I] {n : ℕ}
    (a : Arcs I n) (s : Finset (Slots n)) : ℕ :=
  ∑ i, edgeCut (decide (a.src i ∈ s)) (decide (a.dst i ∈ s))

theorem circle_saving {I : Type*} [Fintype I] [DecidableEq I] {n : ℕ}
    (a : Arcs I n) (s : Finset (Slots n)) (c : Finset I) (sub : c ⊆ a.marks) :
    directCuts a s + c.card ≤ circleCut a s c + touches a s := by
  have sumBits : (∑ i : I, bit (decide (i ∈ c))) = c.card := by simp [bit]
  rw [← sumBits]
  unfold directCuts circleCut touches
  rw [← sum_add_distrib, ← sum_add_distrib]
  apply sum_le_sum
  intro i _
  apply gap_saving
  simpa using (show i ∈ c → i ∈ a.marks from fun hi => sub hi)

/-- A bad checker set with q runs forces the stated number of internally
matched pairs when the marked-run-spacing inequality holds. -/
theorem bad_small {I : Type*} [Fintype I] [DecidableEq I] {n k q : ℕ}
    (a : Arcs I n) (π : Equiv.Perm (Slots n)) (s : Layer (Slots n) k)
    (run_edges : directCuts a s.val = 2*q) (spacing : 5*touches a s.val ≤ 5*q+k)
    (bad : badAt a π s) :
    5*q < k ∧ 4*k + 5*q < 10*(fullRows (permute π s).val).card := by
  obtain ⟨c,hc,hbad⟩ := bad
  have save := circle_saving a s.val c (mem_powerset.mp hc)
  have hb := (lt_min_iff.mp hbad).1
  unfold boundary at hb
  have pairs := count_rows (permute π s).val
  have card := (mem_powersetCard.mp (permute π s).property).2
  omega


/-- A run starting just after its first incident gap and having j checkers
touches gaps at positions 0,...,j. Five-step separation yields this bound. -/
theorem spaced_positions (marks : List ℕ) (lo hi : ℕ)
    (sep : marks.Pairwise (fun x y => x+5 ≤ y))
    (inside : ∀ x ∈ marks, lo ≤ x ∧ x ≤ hi) :
    5*marks.length ≤ 5+(hi-lo) := by
  induction marks generalizing lo with
  | nil => simp
  | cons x xs ih =>
    have hx := inside x (List.mem_cons_self _ _)
    have sep' := List.pairwise_cons.mp sep
    have inside' (y) (hy : y ∈ xs) : x+5 ≤ y ∧ y ≤ hi :=
      ⟨sep'.1 y hy, (inside y (List.mem_cons_of_mem _ hy)).2⟩
    have rest := ih (x+5) sep'.2 inside'
    cases xs with
    | nil => simp
    | cons y ys =>
      have hy := inside' y (List.mem_cons_self _ _)
      simp only [List.length_cons] at rest ⊢
      omega

structure RunProfile where
  length : ℕ
  marked : List ℕ
  spaced : marked.Pairwise (fun a b => a+5 ≤ b)
  inRange : ∀ x ∈ marked, x ≤ length

theorem profileSpacing (runs : List RunProfile) :
    5*(runs.map (fun p => p.marked.length)).sum ≤ 5*runs.length+(runs.map RunProfile.length).sum := by
  induction runs with
  | nil => simp
  | cons p ps ih =>
    have localBound := spaced_positions p.marked 0 p.length p.spaced
      (fun x hx => ⟨Nat.zero_le _, p.inRange x hx⟩)
    simp at localBound
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    omega

/-- A list of positive run lengths summing to s is coded by its q−1
internal partial sums. The full run code adds the q starts on the circle. -/
abbrev RunCode (m s q : ℕ) := Layer (Fin m) q × Layer (Fin (s-1)) (q-1)

theorem runCode_card (m s q : ℕ) :
    Fintype.card (RunCode m s q) = m.choose q * (s-1).choose (q-1) := by
  simp only [RunCode, Fintype.card_prod, Layer, Fintype.card_coe, card_powersetCard,
    card_univ, Fintype.card_fin]

/-- Decoding is allowed to produce the same set from several codes.
The cardinal upper bound needs only that every member has a code. -/
theorem run_family_bound {α : Type*} [DecidableEq α] {m s q : ℕ}
    (sets : Finset α) (decode : RunCode m s q → α)
    (complete : ∀ a ∈ sets, ∃ code, decode code = a) :
    sets.card ≤ m.choose q * (s-1).choose (q-1) := by
  rw [← runCode_card]
  calc
    _ ≤ (univ.image decode).card := card_le_card (fun a ha =>
      let ⟨c, hc⟩ := complete a ha
      mem_image.mpr ⟨c, mem_univ _, hc⟩)
    _ ≤ _ := (card_image_le).trans (by simp)


theorem scaled_choose (m q : ℕ) (t : ℝ) (hq : q ≤ m) (ht : 0 ≤ t) :
    (m.choose q : ℝ) * t^q ≤ (1+t)^m := by
  rw [add_comm 1 t, add_pow]
  have h := Finset.single_le_sum (s := range (m+1))
    (f := fun j => t^j * (1:ℝ)^(m-j) * (m.choose j : ℝ))
    (fun j _ => by positivity) (mem_range.mpr (by omega : q < m+1))
  simpa [mul_comm] using h

/-- An exponential bound for the *actual* binomial run-code count, avoiding
a derivative calculation for (e²/v²)^v. -/
theorem run_binom_strong {m s q : ℕ} (hs : 0<s) (hm : s≤m) (_hq : 0<q) (small : 5*q ≤ s) :
    (m.choose q : ℝ) * s.choose q * ((s:ℝ)/m)^q ≤ (3:ℝ)^s := by
  let x : ℝ := (s:ℝ)/m
  have mpos : (0:ℝ) < m := by exact_mod_cast (show 0<m by omega)
  have xnon : 0 ≤ x := div_nonneg (Nat.cast_nonneg s) mpos.le
  have e : Real.exp (1/5) ≤ 5/4 := by
    have h := Real.add_one_le_exp (-(1/5))
    rw [Real.exp_neg, inv_eq_one_div] at h
    have v : (4/5:ℝ) ≤ 1/Real.exp (1/5) := by linarith
    have z := (le_div_iff₀ (Real.exp_pos _)).mp v
    linarith
  have a : (m.choose q : ℝ)*(x/5)^q ≤ (5/4:ℝ)^s := by
    calc
      _ ≤ (1+x/5)^m := scaled_choose m q _ (by omega) (by positivity)
      _ ≤ (Real.exp (x/5))^m := pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (x/5)]) _
      _ = (Real.exp (1/5))^s := by
        rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
        congr 1
        dsimp [x]
        field_simp; ring
      _ ≤ _ := pow_le_pow_left₀ (Real.exp_pos _).le e _
  have b : (s.choose q : ℝ)*(1/4:ℝ)^q ≤ (5/4:ℝ)^s := by
    calc
      _ ≤ (1+(1/4:ℝ))^s := scaled_choose s q _ (by omega) (by norm_num)
      _ = _ := by norm_num
  have c : (20:ℝ)^q ≤ (19/10:ℝ)^s := by
    calc
      _ ≤ ((19/10:ℝ)^5)^q := pow_le_pow_left₀ (by norm_num) (by norm_num) _
      _ = (19/10:ℝ)^(5*q) := (pow_mul _ _ _).symm
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) small
  calc
    _ = ((m.choose q:ℝ)*(x/5)^q) * ((s.choose q:ℝ)*(1/4:ℝ)^q) * 20^q := by
      change _ * x^q = _
      have eq : x^q = (x/5)^q*(1/4:ℝ)^q*(20:ℝ)^q := by
        rw [← mul_pow, ← mul_pow]; congr 1; ring
      rw [eq]; ring
    _ ≤ ((5/4:ℝ)^s * (5/4:ℝ)^s) * (19/10:ℝ)^s :=
      mul_le_mul (mul_le_mul a b (by positivity) (by positivity)) c (by positivity) (by positivity)
    _ ≤ _ := by rw [←mul_pow, ←mul_pow]; apply pow_le_pow_left₀ <;> norm_num

theorem run_binom_bound {m s q : ℕ} (hs : 0<s) (hm : s≤m) (hq : 0<q) (small : 5*q ≤ s) :
    (m.choose q : ℝ) * (s-1).choose (q-1) * ((s:ℝ)/m)^q ≤ (3:ℝ)^s := by
  have choice : (s-1).choose (q-1) ≤ s.choose q := by
    obtain ⟨s',rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hs)
    obtain ⟨q',rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hq)
    simp [Nat.choose_succ_succ]
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (by exact_mod_cast choice : ((s-1).choose (q-1):ℝ) ≤ s.choose q) (by positivity))
    (by positivity)).trans (run_binom_strong hs hm hq small)

theorem simplified_factor {x : ℝ} {s q h : ℕ} (positive : 0<x) (tiny : x≤1/10000)
    (internal : 3*s + 10*q ≤ 10*h) (cap : h≤s) :
    (3:ℝ)^s * (1/x)^q * (2^s * (x/(1-x))^h) ≤
      ((601/100:ℝ)*x^(3/10:ℝ))^s := by
  have xle : x≤1 := by linarith
  have onepos : 0<1-x := by linarith
  have hq : q≤h := by omega
  have expBound : x^(h-q) ≤ (x^(3/10:ℝ))^s := by
    rw [←Real.rpow_natCast, ←Real.rpow_natCast (x^(3/10:ℝ)), ←Real.rpow_mul positive.le]
    apply Real.rpow_le_rpow_of_exponent_ge positive xle
    rw [Nat.cast_sub hq]
    have hs : 3*(s:ℝ)+10*q ≤ 10*h := by exact_mod_cast internal
    linarith
  have d : (1/(1-x))^h ≤ (601/600:ℝ)^s := by
    calc
      _ ≤ (601/600:ℝ)^h := pow_le_pow_left₀ (by positivity)
        ((div_le_iff₀ onepos).mpr (by linarith)) _
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) cap
  have cancel : (1/x)^q * x^h = x^(h-q) := by
    have add := Nat.sub_add_cancel hq
    nth_rw 1 [← add]
    rw [pow_add]
    field_simp
  calc
    _ = (6:ℝ)^s * (1/(1-x))^h * x^(h-q) := by
      rw [← cancel, show (6:ℝ) = 3*2 by norm_num, mul_pow]
      rw [show x/(1-x) = x*(1/(1-x)) by ring, mul_pow]
      ring
    _ ≤ (6:ℝ)^s * (601/600:ℝ)^s * (x^(3/10:ℝ))^s :=
      mul_le_mul (mul_le_mul_of_nonneg_left d (by positivity)) expBound (by positivity) (by positivity)
    _ = _ := by rw [←mul_pow, ←mul_pow]; norm_num


noncomputable def frequency {X : Type*} [Fintype X] (p : X → Prop) : ℝ := by
  classical
  exact (∑ x, (if p x then 1 else 0 : ℝ)) / Fintype.card X

theorem frequency_mono {X : Type*} [Fintype X] {p q : X → Prop} (sub : ∀ x, p x → q x) :
    frequency p ≤ frequency q := by
  classical
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply sum_le_sum
  intro x _
  by_cases h : p x
  · simp [h, sub x h]
  · simp [h]; split <;> norm_num

theorem frequency_union {X E : Type*} [Fintype X] [DecidableEq E]
    (f : Finset E) (p : E → X → Prop) :
    frequency (fun x => ∃ e ∈ f, p e x) ≤ ∑ e ∈ f, frequency (p e) := by
  classical
  simp only [frequency, ← Finset.sum_div]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  rw [Finset.sum_comm]
  apply sum_le_sum
  intro x _
  by_cases exists' : ∃ e ∈ f, p e x
  · obtain ⟨e,he,h⟩ := exists'
    rw [if_pos ⟨e,he,h⟩]
    have t := Finset.single_le_sum (f := fun e => if p e x then (1:ℝ) else 0)
      (fun e _ => by dsimp only; split <;> norm_num) he
    simpa only [if_pos h] using t
  · rw [if_neg exists']
    exact Finset.sum_nonneg (fun e _ => by split <;> norm_num)

theorem frequency_eq_card {X : Type*} [Fintype X] (P : X → Prop) [DecidablePred P] :
    frequency P = ((univ.filter P).card : ℝ) / Fintype.card X := by
  unfold frequency
  congr 1
  calc
    _ = ∑ x : X, (if P x then 1 else 0 : ℝ) :=
      sum_congr rfl (fun x _ => by by_cases h : P x <;> simp [h])
    _ = _ := Finset.sum_boole (α := ℝ) P univ

theorem fixed_frequency {n s h : ℕ} (S : Layer (Slots n) s)
    (cap : 2*h≤s) (short : s<2*n) :
    frequency (fun π => h≤(fullRows (permute π S).val).card) ≤
      2^s * ((s:ℝ)/(2*n-s:ℕ))^h := by
  have t := (Rat.cast_le (K := ℝ)).mpr (fixed_probability S cap short)
  classical
  rw [frequency_eq_card (fun π => h≤(fullRows (permute π S).val).card)]
  simpa [apply_ite] using t

/-- Fully composed concrete family bound at fixed checker size and number of runs.
The geometric inputs are exactly the two per-subset run inequalities and
the existence of a start/length code for every family member. -/
theorem run_group_frequency {I : Type*} [Fintype I] [DecidableEq I]
    {n s q : ℕ} (a : Arcs I n) (sets : Finset (Layer (Slots n) s))
    (K : ℝ) (hK : 0 ≤ K)
    (count_bound : 5*q≤s → (sets.card:ℝ)*((s:ℝ)/(2*n))^q ≤ K*(3:ℝ)^s)
    (geometry : ∀ S ∈ sets, directCuts a S.val = 2*q ∧ 5*touches a S.val ≤ 5*q+s)
    (spos : 0<s) (_qpos : 0<q) (tiny : 10000*s ≤ 2*n) :
    frequency (fun π => ∃ S ∈ sets, badAt a π S) ≤
      K*((601/100:ℝ)*((s:ℝ)/(2*n))^(3/10:ℝ))^s := by
  classical
  let x := (s:ℝ)/(2*n)
  have mpos : (0:ℝ) < 2*n := by exact_mod_cast (show 0<2*n by omega)
  have xpos : 0<x := div_pos (by exact_mod_cast spos) mpos
  have xtiny : x≤1/10000 := by
    dsimp [x]
    apply (div_le_iff₀ mpos).mpr
    have t : 10000*(s:ℝ) ≤ 2*n := by exact_mod_cast tiny
    linarith
  let h := (4*s+5*q)/10+1
  by_cases ex : ∃ (π : Equiv.Perm (Slots n)) (S : Layer (Slots n) s), S ∈ sets ∧ badAt a π S
  · obtain ⟨π,S,mem,bad⟩ := ex
    have g := geometry S mem
    have v := bad_small a π S g.1 g.2 bad
    have num := count_rows (permute π S).val
    have scard := (mem_powersetCard.mp (permute π S).property).2
    have enough : h ≤ (fullRows (permute π S).val).card :=
      Nat.succ_le_iff.mpr ((Nat.div_lt_iff_lt_mul (by decide : 0<10)).mpr
        (by simpa [Nat.mul_comm] using v.2))
    have cap : 2*h ≤ s := by omega
    have power : 3*s+10*q≤10*h := by dsimp [h]; omega
    have short : s<2*n := by omega
    have one (T) (memT : T ∈ sets) : frequency (fun π => badAt a π T) ≤
        2^s*(x/(1-x))^h := by
      have gt := geometry T memT
      calc
        _ ≤ frequency (fun π => h ≤ (fullRows (permute π T).val).card) :=
          frequency_mono (fun p b =>
            let forced := (bad_small a p T gt.1 gt.2 b).2
            show h ≤ _ by dsimp [h]; omega)
        _ ≤ _ := by
          have m0 : (2*n:ℝ) ≠ 0 := ne_of_gt mpos
          have diff : ((2*n-s:ℕ):ℝ) = 2*n-s := by rw [Nat.cast_sub short.le]; push_cast; rfl
          have ratio : (s:ℝ)/(2*n-s:ℕ) = x/(1-x) := by
            rw [diff]
            dsimp [x]
            field_simp
          simpa only [←ratio] using (fixed_frequency T cap short)
    have c := count_bound v.1.le
    have nc : (sets.card : ℝ) ≤ (K*(3:ℝ)^s)*(1/x)^q := by
      rw [one_div, inv_pow, ← div_eq_mul_inv, le_div_iff₀ (pow_pos xpos q)]
      exact c
    calc
      _ ≤ ∑ T ∈ sets, frequency (fun π => badAt a π T) := frequency_union _ _
      _ ≤ ∑ _T ∈ sets, (2^s*(x/(1-x))^h : ℝ) := sum_le_sum one
      _ = (sets.card:ℝ)*(2^s*(x/(1-x))^h) := by simp [nsmul_eq_mul]
      _ ≤ ((K*(3:ℝ)^s)*(1/x)^q)*(2^s*(x/(1-x))^h) :=
        mul_le_mul_of_nonneg_right nc (mul_nonneg (by positivity)
          (pow_nonneg (div_nonneg xpos.le (by linarith)) h))
      _ = K*((3^s*(1/x)^q)*(2^s*(x/(1-x))^h)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (simplified_factor xpos xtiny power (by omega)) hK
  · have no (π : Equiv.Perm (Slots n)) : ¬∃ S ∈ sets, badAt a π S :=
      fun ⟨S,mem,b⟩ => ex ⟨π,S,mem,b⟩
    simp only [frequency, if_neg (no _), sum_const_zero, zero_div]
    positivity


section Word

/-- Transition and occupancy counts while reading the labelled checker circle. -/
def onesWord : List Bool → ℕ
  | [] => 0
  | v::vs => bit v + onesWord vs

def nextState (prev : Bool) : List Bool → Bool
  | [] => prev
  | v::vs => nextState v vs

def starts (prev : Bool) : List Bool → ℕ
  | [] => 0
  | v::vs => bit (!prev && v) + starts v vs

def flips (prev : Bool) : List Bool → ℕ
  | [] => 0
  | v::vs => edgeCut prev v + flips v vs

theorem flow (prev : Bool) (w : List Bool) :
    flips prev w + bit (nextState prev w) = 2*starts prev w + bit prev := by
  induction w generalizing prev with
  | nil => simp [flips, starts, nextState]
  | cons v vs ih =>
    have e := ih v
    simp only [flips, starts, nextState]
    cases prev <;> cases v <;> simp [bit, edgeCut] at e ⊢ <;> omega

theorem starts_append (z : Bool) (a b : List Bool) :
    starts z (a++b) = starts z a + starts (nextState z a) b := by
  induction a generalizing z with
  | nil => simp [starts, nextState]
  | cons v vs ih => simp [starts, nextState, ih, Nat.add_assoc]

theorem ones_append (a b : List Bool) : onesWord (a++b) = onesWord a+onesWord b := by
  induction a with
  | nil => simp [onesWord]
  | cons v vs ih => simp [onesWord, ih, Nat.add_assoc]

theorem state_append (z : Bool) (a b : List Bool) :
    nextState z (a++b) = nextState (nextState z a) b := by
  induction a generalizing z with
  | nil => rfl
  | cons v vs ih => exact ih v

def touchBlock (z : Bool) (b : List Bool) : ℕ := bit (z || b.headD false)

/-- Finite local certificate for the actual block spacings of both wheels.
The endpoint potential is five times the bit on the checker just before
the next marked gap. -/
theorem block_credit (z : Bool) (b : List Bool) (len : b.length=5 ∨ b.length=6) :
    5*touchBlock z b + 5*bit (nextState z b) ≤ 5*bit z + 5*starts z b + onesWord b := by
  rcases b with _ | ⟨a,b⟩ <;> simp at len
  rcases b with _ | ⟨d,b⟩ <;> simp at len
  rcases b with _ | ⟨e,b⟩ <;> simp at len
  rcases b with _ | ⟨f,b⟩ <;> simp at len
  rcases b with _ | ⟨g,b⟩ <;> simp at len
  rcases b with _ | ⟨i,b⟩
  · revert z a d e f g
    decide
  · have lb : b=[] := by cases b <;> simp_all
    subst b
    revert z a d e f g i
    decide

def touchedBlocks (z : Bool) : List (List Bool) → ℕ
  | [] => 0
  | b::bs => touchBlock z b + touchedBlocks (nextState z b) bs

theorem blocks_credit (z : Bool) (bs : List (List Bool))
    (lens : ∀ b ∈ bs, b.length=5 ∨ b.length=6) :
    5*touchedBlocks z bs + 5*bit (nextState z bs.flatten) ≤
      5*bit z + 5*starts z bs.flatten + onesWord bs.flatten := by
  induction bs generalizing z with
  | nil => simp [touchedBlocks, nextState, starts, onesWord]
  | cons b bs ih =>
    have e := block_credit z b (lens b (by simp))
    have r := ih (nextState z b) (fun b' hb => lens b' (by simp [hb]))
    simp only [List.flatten_cons, ones_append, starts_append, state_append, touchedBlocks]
    omega

theorem circle_blocks (z : Bool) (bs : List (List Bool))
    (lens : ∀ b ∈ bs, b.length=5 ∨ b.length=6) (closed : nextState z bs.flatten=z) :
    flips z bs.flatten = 2*starts z bs.flatten ∧
    5*touchedBlocks z bs ≤ 5*starts z bs.flatten + onesWord bs.flatten := by
  have a := flow z bs.flatten
  have b := blocks_credit z bs lens
  rw [closed] at a b
  omega

/-- Absolute checker position of each entrance. -/
def entrances (prev : Bool) (i : ℕ) : List Bool → Finset ℕ
  | [] => ∅
  | v::vs => if !prev && v then insert i (entrances v (i+1) vs) else entrances v (i+1) vs

/-- Number of checkers already selected when an exit is encountered.
Such ranks may range from 0 to s, including a cut straddling position zero. -/
def exits (prev : Bool) (r : ℕ) : List Bool → Finset ℕ
  | [] => ∅
  | v::vs => if prev && !v then insert r (exits v (r+bit v) vs) else exits v (r+bit v) vs

theorem entrance_range (p : Bool) (i : ℕ) (w : List Bool) (x) (mem : x ∈ entrances p i w) :
    i ≤ x ∧ x < i + w.length := by
  induction w generalizing p i with
  | nil => simp [entrances] at mem
  | cons v vs ih =>
    simp only [entrances] at mem
    split at mem
    · rcases mem_insert.mp mem with rfl | h
      · simp
      · have h := ih v (i+1) h; simp; omega
    · have h := ih v (i+1) mem; simp; omega

theorem exit_range (p : Bool) (r : ℕ) (w : List Bool) (x) (mem : x ∈ exits p r w) :
    r + bit (!p) ≤ x ∧ x ≤ r+onesWord w := by
  induction w generalizing p r with
  | nil => simp [exits] at mem
  | cons v vs ih =>
    simp only [onesWord]
    by_cases ins : (p && !v)=true
    · simp only [exits, ins, if_true, mem_insert] at mem
      rcases mem with rfl | hh
      · cases p <;> cases v <;> simp_all [bit]
      · obtain ⟨hl,hr⟩ := ih v (r+bit v) hh
        cases p <;> cases v <;> simp [bit] at hl hr ins ⊢ <;> omega
    · simp only [exits, ins, if_false] at mem
      obtain ⟨hl,hr⟩ := ih v (r+bit v) mem
      cases p <;> cases v <;> simp [bit] at hl hr ins ⊢ <;> omega

theorem card_entrances (p : Bool) (i : ℕ) (w : List Bool) :
    (entrances p i w).card = starts p w := by
  induction w generalizing p i with
  | nil => rfl
  | cons v vs ih =>
    have absent : i ∉ entrances v (i+1) vs := fun mem => by
      have h := entrance_range v (i+1) vs i mem; omega
    cases p <;> cases v <;> simp [entrances, starts, bit, absent, ih, Nat.add_comm]

theorem card_exits (p : Bool) (r : ℕ) (w : List Bool) :
    (exits p r w).card + bit (nextState p w) = starts p w + bit p := by
  induction w generalizing p r with
  | nil => simp [exits, nextState, starts]
  | cons v vs ih =>
    have absent : r ∉ exits false r vs := fun mem => by
      have h := (exit_range false r vs r mem).1
      simp [bit] at h
    have a := ih v (r+bit v)
    cases p <;> cases v <;> simp [exits, starts, nextState, bit, absent] at a ⊢ <;> omega


def decodeWord : ℕ → Bool → ℕ → ℕ → Finset ℕ → Finset ℕ → List Bool
  | 0, _, _, _, _, _ => []
  | m+1, p, i, r, a, b =>
    let v := if p then decide (r ∉ b) else decide (i ∈ a)
    v :: decodeWord m v (i+1) (r+bit v) (a.erase i) (if p && !v then b.erase r else b)

theorem decode_entrances_exits (w : List Bool) (p : Bool) (i r : ℕ) :
    decodeWord w.length p i r (entrances p i w) (exits p r w) = w := by
  induction w generalizing p i r with
  | nil => rfl
  | cons v vs ih =>
    have a0 (t : Bool) : i ∉ entrances t (i+1) vs := fun mem => by
      have lb := (entrance_range t (i+1) vs i mem).1; omega
    have b0 : r ∉ exits false r vs := fun mem => by
      have lb := (exit_range false r vs r mem).1; simp [bit] at lb
    have b1 : r ∉ exits true (r+1) vs := fun mem => by
      have lb := (exit_range true (r+1) vs r mem).1; simp [bit] at lb
    cases p <;> cases v <;>
      simp [decodeWord, entrances, exits, bit, a0, b0, b1, erase_eq_of_not_mem, erase_insert, ih]

/-- Exact finite count for circular binary words with a fixed distinguished
position and q runs. The extra bit records the bit before the distinguished
position and the exit ranks range from 0 to s inclusive. -/
theorem circle_word_count {m s q : ℕ} (words : Finset (List Bool))
    (info : ∀ w ∈ words, w.length=m ∧ onesWord w=s ∧
       starts (nextState false w) w=q ∧ nextState (nextState false w) w=nextState false w) :
    words.card ≤ 2*m.choose q*(s+1).choose q := by
  classical
  let as := (range m).powersetCard q
  let bs := (range (s+1)).powersetCard q
  let encode (w : List Bool) := (nextState false w, entrances (nextState false w) 0 w,
    exits (nextState false w) 0 w)
  have mem (w) (hw : w ∈ words) : encode w ∈ (univ : Finset Bool) ×ˢ (as ×ˢ bs) := by
    obtain ⟨size, count, nq, closed⟩ := info w hw
    have e := card_exits (nextState false w) 0 w
    have ca := card_entrances (nextState false w) 0 w
    have cb : (exits (nextState false w) 0 w).card=q := by rw [closed,nq] at e; omega
    apply mem_product.mpr
    refine ⟨mem_univ _, mem_product.mpr ⟨mem_powersetCard.mpr ⟨?_, ca.trans nq⟩,
      mem_powersetCard.mpr ⟨?_, cb⟩⟩⟩
    · intro i hi
      have bound := (entrance_range _ 0 w i hi).2
      exact mem_range.mpr (by simpa [size] using bound)
    · intro i hi
      have bound := (exit_range _ 0 w i hi).2
      exact mem_range.mpr (by simp [count] at bound; omega)
  have inj : Set.InjOn encode ↑words := by
    intro u hu v hv eq
    have len : u.length=v.length := (info u hu).1.trans (info v hv).1.symm
    have p := congrArg Prod.fst eq
    have a := congrArg (fun k => k.2.1) eq
    have b := congrArg (fun k => k.2.2) eq
    dsimp only [encode] at p a b
    calc
      _ = _ := (decode_entrances_exits u (nextState false u) 0 0).symm
      _ = _ := by rw [len, a, b, p]; exact decode_entrances_exits v _ _ _
  have cnt := card_le_card_of_injOn encode mem inj
  simpa [as, bs, card_product, Nat.mul_assoc] using cnt


theorem stable_last (w : List Bool) : nextState (nextState false w) w=nextState false w := by
  cases w <;> rfl

theorem starts_le_ones (p : Bool) (w : List Bool) : starts p w ≤ onesWord w := by
  induction w generalizing p with
  | nil => rfl
  | cons v vs ih =>
    have h := ih v
    cases p <;> cases v <;> simp [starts, onesWord, bit] <;> omega

theorem zero_flips (p : Bool) (w : List Bool) (h : flips p w=0) :
    if p then onesWord w=w.length else onesWord w=0 := by
  induction w generalizing p with
  | nil => cases p <;> rfl
  | cons v vs ih =>
    cases p <;> cases v <;> simp [flips, edgeCut] at h
    all_goals first
      | simpa [onesWord, bit] using ih false h
      | have t := ih true h; simp [onesWord, bit] at t ⊢; omega

theorem circular_starts_positive (w : List Bool) (positive : 0<onesWord w)
    (miss : onesWord w<w.length) :
    0<starts (nextState false w) w := by
  have f := flow (nextState false w) w
  rw [stable_last] at f
  by_contra! h
  have zero : flips (nextState false w) w=0 := by omega
  have const := zero_flips _ _ zero
  cases st : nextState false w <;> simp [st] at const <;> omega

end Word

/-- End-to-end small checker bound from a labelled checker order. The bound
has a factor four for the initial checker bit and the range 0,...,s of exit
ranks. Neither changes summability of the majorant. -/
theorem checker_frequency {I : Type*} [Fintype I] [DecidableEq I] {n s : ℕ}
    (a : Arcs I n) (word : Layer (Slots n) s → List Bool)
    (inj : Function.Injective word)
    (geom : ∀ S, let w := word S
      w.length=2*n ∧ onesWord w=s ∧
      directCuts a S.val = 2*starts (nextState false w) w ∧
      5*touches a S.val ≤ 5*starts (nextState false w) w + s)
    (pos : 0<s) (tiny : 10000*s≤2*n) :
    frequency (fun π => ∃ S : Layer (Slots n) s, badAt a π S) ≤
      4*(s:ℝ)*((601/100:ℝ)*((s:ℝ)/(2*n))^(3/10:ℝ))^s := by
  classical
  let qf (S : Layer (Slots n) s) := starts (nextState false (word S)) (word S)
  let sets (q : ℕ) := (univ : Finset (Layer (Slots n) s)).filter (fun S => qf S=q)
  let R := ((601/100:ℝ)*((s:ℝ)/(2*n))^(3/10:ℝ))^s
  have smallq (q : ℕ) (hq : 0<q) :
      frequency (fun π => ∃ S ∈ sets q, badAt a π S) ≤ 4*R := by
    apply run_group_frequency (q := q) a (sets q) 4 (by norm_num)
    · intro cut
      have wf (w) (hw : w ∈ (sets q).image word) :
          w.length=2*n ∧ onesWord w=s ∧ starts (nextState false w) w=q ∧
            nextState (nextState false w) w=nextState false w := by
        obtain ⟨S,hs,rfl⟩ := mem_image.mp hw
        exact ⟨(geom S).1,(geom S).2.1,(mem_filter.mp hs).2,stable_last _⟩
      have ncode := circle_word_count ((sets q).image word) wf
      rw [card_image_of_injective _ inj] at ncode
      have plus : (s+1).choose q ≤ 2*s.choose q := by
        obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hq)
        rw [Nat.choose_succ_succ]
        have near := Nat.choose_le_succ_of_lt_half_left (n := s) (r := j) (by omega)
        simp only [Nat.succ_eq_add_one] at *
        omega
      have nc : (sets q).card ≤ 4 * ((2*n).choose q * s.choose q) := by
        calc
          _ ≤ _ := ncode
          _ ≤ _ := Nat.mul_le_mul_left _ plus
          _ = _ := by ring
      have ncr : ((sets q).card:ℝ) ≤ 4 * (((2*n).choose q:ℝ) * s.choose q) := by exact_mod_cast nc
      have rr := run_binom_strong (m := 2*n) (s := s) (q := q) pos (by omega) hq cut
      push_cast at rr
      calc
        _ ≤ (4*(((2*n).choose q:ℝ)*s.choose q)) * ((s:ℝ)/(2*n))^q :=
          mul_le_mul_of_nonneg_right ncr (by positivity)
        _ = 4*((((2*n).choose q:ℝ)*s.choose q) * ((s:ℝ)/(2*n))^q) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left rr (by norm_num)
    · intro S hS
      have which : qf S=q := (mem_filter.mp hS).2
      dsimp [qf] at which
      simpa only [←which] using (geom S).2.2
    · exact pos
    · exact hq
    · exact tiny
  have group (π) (ev : ∃ S : Layer (Slots n) s, badAt a π S) :
      ∃ i ∈ range s, ∃ S ∈ sets (i+1), badAt a π S := by
    obtain ⟨S,hS⟩ := ev
    obtain ⟨len,count,_,_⟩ := geom S
    have qpos : 0<qf S := circular_starts_positive _ (by omega) (by omega)
    have lim := starts_le_ones (nextState false (word S)) (word S)
    change qf S ≤ _ at lim
    refine ⟨qf S-1,mem_range.mpr (by omega),S,mem_filter.mpr ⟨mem_univ _,by omega⟩,hS⟩
  calc
    _ ≤ frequency (fun π => ∃ i ∈ range s, ∃ S ∈ sets (i+1), badAt a π S) := frequency_mono group
    _ ≤ _ := frequency_union (range s) (fun i π => ∃ S ∈ sets (i+1), badAt a π S)
    _ ≤ ∑ _i ∈ range s, 4*R := sum_le_sum (fun i _ => smallq (i+1) (by omega))
    _ = _ := by simp [R, nsmul_eq_mul]; ring


theorem empty_safe {I : Type*} [Fintype I] [DecidableEq I] {n : ℕ}
    (a : Arcs I n) (π : Equiv.Perm (Slots n)) (s : Layer (Slots n) 0) :
    ¬badAt a π s := by
  rintro ⟨c,hc,hbad⟩
  have empty : s.val=∅ := card_eq_zero.mp (mem_powersetCard.mp s.property).2
  have save := circle_saving a s.val c (mem_powerset.mp hc)
  rw [empty] at save
  simp [directCuts, touches, edgeCut, bit] at save
  have e := (lt_min_iff.mp hbad).1
  unfold boundary at e
  rw [empty] at e
  omega

theorem frequency_count {I : Type*} [Fintype I] [DecidableEq I] {n s : ℕ} (a : Arcs I n) :
    frequency (fun π => ∃ S : Layer (Slots n) s, badAt a π S) =
      ((failingPerms (j := s) a).card : ℝ) / Fintype.card (Equiv.Perm (Slots n)) := by
  classical
  rw [frequency_eq_card (fun π => ∃ S : Layer (Slots n) s, badAt a π S)]
  rfl

theorem zero_failures {I : Type*} [Fintype I] [DecidableEq I] {n : ℕ} (a : Arcs I n) :
    (failingPerms (j := 0) a).card=0 := by
  classical
  apply card_eq_zero.mpr
  apply eq_empty_iff_forall_not_mem.mpr
  intro π hp
  obtain ⟨S,hS⟩ := (mem_filter.mp hp).2
  exact empty_safe a π S hS

#print axioms checker_frequency
#print axioms zero_failures
end TinyCuts
