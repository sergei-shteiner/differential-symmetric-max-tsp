import WheelProofMatching

/-! A finite graph-cut witness for the first-moment method. Each marked arc
is subdivided by its own contact. A permutation pairs the checker slots.
Only natural exponents occur: multiplying every marked transfer by `t^k`
clears its potentially negative exponent. -/
namespace WheelProofCuts
open Finset WheelProofMatching
open scoped BigOperators

variable {I : Type*} [Fintype I] [DecidableEq I] {n : ℕ}

structure Arcs (I : Type*) (n : ℕ) where
  src : I → Slots n
  dst : I → Slots n
  marks : Finset I

def bit (p : Bool) : ℕ := if p then 1 else 0
def edgeCut (a b : Bool) : ℕ := if a = b then 0 else 1

def arcCut (marked x y c : Bool) : ℕ :=
  if marked then edgeCut x c + edgeCut c y else edgeCut x y

/-- Number of crossed circle edges. On an unmarked arc it is a single
edge. On a marked arc we count both edges at its own contact. -/
def circleCut (a : Arcs I n) (s : Finset (Slots n)) (c : Finset I) :=
  ∑ i, arcCut (decide (i ∈ a.marks)) (decide (a.src i ∈ s))
    (decide (a.dst i ∈ s)) (decide (i ∈ c))

def boundary {j : ℕ} (a : Arcs I n) (π : Equiv.Perm (Slots n))
    (s : Layer (Slots n) j) (c : Finset I) : ℕ :=
  circleCut a s.1 c + crosses (permute π s).1

def badAt {j : ℕ} (a : Arcs I n) (π : Equiv.Perm (Slots n))
    (s : Layer (Slots n) j) :=
  ∃ c ∈ a.marks.powerset, boundary a π s c < min c.card (a.marks.card - c.card)

/-- Maximise over the two labels of a contact independently. A mark
contributes an extra exponent `k` if it is unselected. -/
def arcExp (D k : ℕ) (marked x y c : Bool) :=
  D * arcCut marked x y c + if marked && !c then k else 0

def arcBest (D k : ℕ) (marked x y : Bool) :=
  min (arcExp D k marked x y false) (arcExp D k marked x y true)

def bestExp (a : Arcs I n) (D k : ℕ) (s : Finset (Slots n)) :=
  ∑ i, arcBest D k (decide (i ∈ a.marks)) (decide (a.src i ∈ s)) (decide (a.dst i ∈ s))

theorem arc_best_le (D k : ℕ) (m x y c : Bool) : arcBest D k m x y ≤ arcExp D k m x y c := by
  cases c
  · exact min_le_left _ _
  · exact min_le_right _ _

theorem best_le (a : Arcs I n) (D k : ℕ) (s : Finset (Slots n))
    {c : Finset I} (hc : c ⊆ a.marks) :
    bestExp a D k s ≤ D * circleCut a s c + k * (a.marks.card - c.card) := by
  have h (i : I) := arc_best_le D k (decide (i ∈ a.marks)) (decide (a.src i ∈ s))
    (decide (a.dst i ∈ s)) (decide (i ∈ c))
  have g := Finset.sum_le_sum (s := (univ : Finset I)) (fun i _ => h i)
  have splitWeight (i : I) :
      (if decide (i ∈ a.marks) && !decide (i ∈ c) then k else 0) =
      k * (if i ∈ a.marks \ c then 1 else 0) := by
    by_cases hm : i ∈ a.marks <;> by_cases hg : i ∈ c <;> simp [hm, hg]
  simpa only [bestExp, arcExp, circleCut, splitWeight, sum_add_distrib,
    ← Finset.mul_sum, sum_boole, filter_mem_eq_inter, univ_inter, card_sdiff hc,
    Nat.cast_id] using g

theorem weighted_min {d c q b D k : ℕ} (hd : d = 2*q) (hk : k ≤ D) (hc : c ≤ d)
    (hb : b < min c (d-c)) : D*b + k*(d-c) ≤ (D+k)*q := by
  have p := (lt_min_iff.mp hb).1
  have p' := (lt_min_iff.mp hb).2
  obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le hk
  calc
    _ = k*(b+(d-c)) + l*b := by ring
    _ ≤ k*(2*q) + l*q := Nat.add_le_add (Nat.mul_le_mul_left _ (by omega)) (Nat.mul_le_mul_left _ (by omega))
    _ = _ := by ring

theorem bad_lower {j D k q : ℕ} (a : Arcs I n) (π : Equiv.Perm (Slots n))
    (s : Layer (Slots n) j) (hd : a.marks.card = 2*q) (hk : k ≤ D)
    (t : ℚ≥0) (ht : t ≤ 1) (bad : badAt a π s) :
    t^((D+k)*q) ≤ (t^D) ^ crosses (permute π s).1 * t ^ bestExp a D k s.1 := by
  obtain ⟨c, hc, hb⟩ := bad
  have hsub := mem_powerset.mp hc
  have h := weighted_min hd hk (card_le_card hsub) hb
  have h' := best_le a D k s.1 hsub
  have e : D * crosses (permute π s).1 + bestExp a D k s.1 ≤ (D+k)*q := by
    unfold boundary at h
    rw [Nat.mul_add] at h
    omega
  rw [← pow_mul, ← pow_add]
  exact pow_le_pow_of_le_one (zero_le t) ht e

/-- The union bound and Markov bound with a common matching estimate.
All expectations are cross-multiplied into sums over finite sample spaces. -/
theorem union_moment {X S : Type*} [Fintype X] [Fintype S] [DecidableEq S]
    (bad : X → S → Prop) [∀ x s, Decidable (bad x s)]
    (C : S → ℚ≥0) (W : S → X → ℚ≥0) (D T R : ℚ≥0)
    (hw : ∀ x s, bad x s → T ≤ C s * W s x)
    (hm : ∀ s, D * (∑ x, W s x) ≤ R) :
    (D*T) * (∑ x : X, (if ∃ s, bad x s then 1 else 0 : ℚ≥0)) ≤ R * ∑ s, C s := by
  classical
  have h1 := indicator_union (univ : Finset S) bad
  simp only [mem_univ, true_and] at h1
  have term (s : S) (x : X) : T * (if bad x s then 1 else 0) ≤ C s * W s x := by
    by_cases hx : bad x s
    · simpa [hx] using hw x s hx
    · simp [hx]
  calc
    _ ≤ (D*T) * ∑ s : S, ∑ x : X, (if bad x s then 1 else 0 : ℚ≥0) := mul_le_mul_left' h1 _
    _ = ∑ s : S, D * ∑ x : X, T * (if bad x s then 1 else 0 : ℚ≥0) := by
      simp_rw [← Finset.mul_sum]; ring
    _ ≤ ∑ s : S, D * ∑ x : X, C s * W s x :=
      sum_le_sum (fun s _ => mul_le_mul_left' (sum_le_sum (fun x _ => term s x)) _)
    _ = ∑ s : S, C s * (D * ∑ x : X, W s x) := by
      refine sum_congr rfl (fun s _ => ?_)
      rw [← Finset.mul_sum, mul_left_comm]
    _ ≤ ∑ s : S, C s * R := sum_le_sum (fun s _ => mul_le_mul_left' (hm s) _)
    _ = _ := by rw [← Finset.sum_mul, mul_comm]

noncomputable def failingPerms {j : ℕ} (a : Arcs I n) : Finset (Equiv.Perm (Slots n)) := by
  classical
  exact univ.filter (fun π => ∃ s : Layer (Slots n) j, badAt a π s)

/-- Actual number of permutations admitting a deficient cut at checker size
`j`; contact labels are selected adversarially. The only remaining finite
circle factor is a sum over the labelled checker subsets themselves. -/
theorem cut_bound {j D k q : ℕ} (a : Arcs I n) (hd : a.marks.card = 2*q) (hk : k ≤ D)
    (t y : ℚ≥0) (ht : t ≤ 1) :
    ((2*n).choose j : ℚ≥0) * y^j * t^((D+k)*q) * (failingPerms (j := j) a).card ≤
    (Fintype.card (Equiv.Perm (Slots n)) * (1 + 2*t^D*y + y^2)^n) *
      ∑ s : Layer (Slots n) j, t ^ bestExp a D k s.1 := by
  classical
  have h := union_moment (fun π s => badAt a π s) (fun s => t ^ bestExp a D k s.1)
    (fun s π => (t^D)^crosses (permute π s).1) (((2*n).choose j : ℚ≥0)*y^j)
    (t^((D+k)*q)) _
    (fun π s hb => by simpa [mul_comm] using bad_lower a π s hd hk t ht hb)
    (fun s => matching_moment s (t^D) y)
  simpa [failingPerms] using h

end WheelProofCuts
