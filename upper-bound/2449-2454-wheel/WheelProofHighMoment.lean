import WheelProofHigh

namespace WheelProofHighMoment
open Finset LocalCut WheelProofMatching WheelProofSampler WheelProofHigh
open scoped BigOperators

/-- Group an observable according to its integer crossing count. -/
theorem group {X : Type*} [Fintype X] (k : X → ℕ) (p : X → Prop) [DecidablePred p]
    (w : ℕ → ℚ≥0) :
    (∑ x, (if p x then w (k x) else 0)) =
      ∑ b ∈ univ.image k, ((univ.filter (fun x => k x=b ∧ p x)).card : ℚ≥0) * w b := by
  classical
  have own (x : X) : k x ∈ univ.image k := mem_image_of_mem _ (mem_univ _)
  have h (x : X) : (if p x then w (k x) else 0) =
      ∑ b ∈ univ.image k, (if k x=b ∧ p x then w b else 0) := by
    by_cases h : p x <;> simp [h,own,Finset.sum_ite_eq]
  simp_rw [h]
  rw [sum_comm]
  refine sum_congr rfl (fun b _ => ?_)
  simp [Finset.sum_ite, nsmul_eq_mul]

/-- A cardinality saving valid at every crossing count persists after
weighting crossing count `b` by any nonnegative observable. -/
theorem recombine {X : Type*} [Fintype X] (k : X → ℕ) (p : X → Prop) [DecidablePred p]
    (w : ℕ → ℚ≥0) (d c : ℕ) (h : ∀ b,
      (univ.filter (fun x => k x=b ∧ p x)).card*d ≤ (univ.filter (fun x => k x=b)).card*c) :
    (∑ x, (if p x then w (k x) else 0)) * d ≤ (∑ x, w (k x)) * c := by
  classical
  have all := group k (fun _ => True) w
  simp only [if_true, and_true] at all
  rw [group, all, Finset.sum_mul, Finset.sum_mul]
  refine sum_le_sum (fun b _ => ?_)
  have hb : (((univ.filter (fun x => k x=b ∧ p x)).card : ℚ≥0)*d) ≤
      ((univ.filter (fun x => k x=b)).card : ℚ≥0)*c := by exact_mod_cast h b
  simpa only [mul_assoc, mul_comm, mul_left_comm] using mul_le_mul_right' hb (w b)

variable {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]

def admissible (S : Finset A) (T : Finset B) (f : Matching (A ⊕ B)) : Prop :=
  Fintype.card A + Fintype.card B ≤ 64*(L f).card ∧ Disjoint (L f) S ∧ Disjoint (R f) T

/-- High-crossing, endpoint-avoiding matchings have a uniform multiplicative
saving `961^j/1024^j` even after the matching moment tilt. -/
theorem high_moment (S : Finset A) (T : Finset B) (j : ℕ) (sj : S.card=j) (tj : T.card=j)
    (a0 : 0<Fintype.card A) (b0 : 0<Fintype.card B) (u : ℚ≥0) :
    (∑ f : Matching (A⊕B), (if Fintype.card A + Fintype.card B ≤ 64*(L f).card ∧
      Disjoint (L f) S ∧ Disjoint (R f) T then u^(L f).card else 0)) * (1024^j : ℕ) ≤
      (∑ f : Matching (A⊕B), u^(L f).card) * (961^j : ℕ) := by
  classical
  apply recombine (fun f => (L f).card) _ (fun b => u^b)
  intro b
  by_cases hi : Fintype.card A+Fintype.card B ≤ 64*b
  · have rewriteP (f : Matching (A ⊕ B)) :
        ((L f).card=b ∧ Fintype.card A+Fintype.card B ≤ 64*(L f).card ∧
          Disjoint (L f) S ∧ Disjoint (R f) T) ↔ (L f).card=b ∧ Disjoint (L f) S ∧ Disjoint (R f) T := by
      by_cases hb : (L f).card=b <;> simp [hb,hi]
    simp_rw [rewriteP]
    exact count_high S T b j sj tj a0 b0 hi
  · have none (f : Matching (A ⊕ B)) : ¬((L f).card=b ∧ Fintype.card A+Fintype.card B ≤ 64*(L f).card ∧
          Disjoint (L f) S ∧ Disjoint (R f) T) := by rintro ⟨h,h',_⟩; exact hi (h ▸ h')
    simp [none]

def pulled {n : ℕ} (e : A ⊕ B ≃ Slots n) (π : Equiv.Perm (Slots n)) :=
  relabel e.symm (sample π)

/-- The paired-slot and involution samplers remain identical after
transporting to the chosen split into selected and unselected checkers. -/
theorem uniform_split {n : ℕ} (e : A ⊕ B ≃ Slots n) (F : Matching (A ⊕ B) → ℚ≥0) :
    Fintype.card (Matching (Slots n)) * (∑ π : Equiv.Perm (Slots n), F (pulled e π)) =
    Fintype.card (Equiv.Perm (Slots n)) * ∑ f, F f := by
  have h := uniform_sampler (fun f => F (relabel e.symm f))
  have trans := (relabel e.symm).sum_comp F
  rw [trans] at h
  exact h

private theorem cancelR (d x y : ℚ≥0) (hd : 0<d) (h : x*d ≤ y*d) : x≤y :=
  le_of_mul_le_mul_right (show (x:ℚ)*(d:ℚ) ≤ (y:ℚ)*(d:ℚ) from h) (show (0:ℚ) < d from hd)

private theorem gamma_mul : NNRat.divNat 961 1024 * (1024:ℚ≥0) = 961 := by
  apply Subtype.ext
  change (Rat.divInt 961 1024)*(1024:ℚ)=961
  norm_num [Rat.divInt_eq_div]

/-- Conditional weighted endpoint avoidance for the actual checker slot
permutation sampler and arbitrary prescribed forbidden endpoint subsets. -/
theorem split_high {n : ℕ} (e : A ⊕ B ≃ Slots n) (S : Finset A) (T : Finset B) (j : ℕ)
    (sj : S.card=j) (tj : T.card=j) (a0 : 0<Fintype.card A) (b0 : 0<Fintype.card B) (u : ℚ≥0) :
    (∑ π : Equiv.Perm (Slots n),
      (if Fintype.card A + Fintype.card B ≤ 64*(L (pulled e π)).card ∧
        Disjoint (L (pulled e π)) S ∧ Disjoint (R (pulled e π)) T then u^(L (pulled e π)).card else 0)) ≤
      (NNRat.divNat 961 1024)^j * ∑ π : Equiv.Perm (Slots n), u^(L (pulled e π)).card := by
  classical
  let W (f : Matching (A⊕B)) := if Fintype.card A+Fintype.card B ≤ 64*(L f).card ∧
      Disjoint (L f) S ∧ Disjoint (R f) T then u^(L f).card else 0
  let V (f : Matching (A⊕B)) := u^(L f).card
  let g := NNRat.divNat 961 1024
  let M := (Fintype.card (Matching (Slots n)) : ℚ≥0)
  let P := (Fintype.card (Equiv.Perm (Slots n)) : ℚ≥0)
  have mpos : 0<M := by
    dsimp only [M]
    exact_mod_cast (Fintype.card_pos_iff.mpr ⟨(standard : Matching (Slots n))⟩)
  have base : g*(1024:ℚ≥0)=961 := gamma_mul
  have scale : g^j * (1024^j : ℕ) = (961^j : ℕ) := by
    push_cast; rw [← mul_pow,base]
  have h : (∑ f, W f)*(1024^j : ℕ) ≤ (∑ f, V f)*(961^j : ℕ) := high_moment S T j sj tj a0 b0 u
  have cut : (∑ f, W f) ≤ g^j*(∑ f, V f) := by
    apply cancelR (d := (1024^j : ℕ))
    · exact_mod_cast (Nat.pow_pos (by decide : 0<1024) (n := j))
    · rw [← scale] at h
      simpa only [mul_assoc,mul_comm,mul_left_comm] using h
  have hW : M * (∑ π, W (pulled e π)) = P * (∑ f, W f) := uniform_split e W
  have hV : M * (∑ π, V (pulled e π)) = P * (∑ f, V f) := uniform_split e V
  change (∑ π, W (pulled e π)) ≤ g^j*(∑ π, V (pulled e π))
  apply cancelR M _ _ mpos
  calc
    _ = P*(∑ f, W f) := by rw [mul_comm, hW]
    _ ≤ P*(g^j*(∑ f, V f)) := mul_le_mul_left' cut _
    _ = g^j*(M*(∑ π, V (pulled e π))) := by rw [hV]; ring
    _ = _ := by ring

end WheelProofHighMoment
