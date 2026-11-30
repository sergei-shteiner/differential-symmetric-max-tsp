import WheelProofMinimal

/-! Low-crossing matching regime for the actual minimizing-cut event. -/
namespace WheelProofLow
open Finset WheelProofMatching WheelProofCuts WheelProofCircle WheelProofMinimal
open scoped BigOperators

variable {I : Type*} [Fintype I] [DecidableEq I] {n : ℕ}

def lowHit (a : Arcs I n) {j : ℕ} (π : Equiv.Perm (Slots n)) (s : Layer (Slots n) j) :=
  ∃ c : Finset I, witness a π s.1 c ∧ decide (2*n ≤ 64*crosses (permute π s).1) = false

theorem low_bound {j k q H : ℕ} (a : Arcs I n) (hd : a.marks.card = 2*q) (hk : k ≤ 4)
    (hH : 2*n ≤ 64*H) (t y v : ℚ≥0) (ht : t ≤ 1) (hv : v ≤ 1) :
    ((2*n).choose j : ℚ≥0)*y^j*(t^((4+k)*q)*v^H)*(restricted a j false).card ≤
    (Fintype.card (Equiv.Perm (Slots n)) * (1+2*(t^4*v)*y+y^2)^n) *
      ∑ s : Layer (Slots n) j, t ^ bestExp a 4 k s.1 := by
  classical
  have point (π : Equiv.Perm (Slots n)) (s : Layer (Slots n) j) (h : lowHit a π s) :
      t^((4+k)*q)*v^H ≤ t^bestExp a 4 k s.1 * (t^4*v)^crosses (permute π s).1 := by
    obtain ⟨c,hw,hb⟩ := h
    have bad : badAt a π s := ⟨c, mem_powerset.mpr hw.1, hw.2.1⟩
    have hcross : crosses (permute π s).1 ≤ H := by
      have h' : ¬ 2*n ≤ 64*crosses (permute π s).1 := of_decide_eq_false hb
      omega
    have p := mul_le_mul' (bad_lower a π s hd hk t ht bad)
      (pow_le_pow_of_le_one (zero_le v) hv hcross)
    simpa only [mul_pow, mul_assoc, mul_left_comm, mul_comm] using p
  have h := union_moment (fun π s => lowHit a π s) (fun s => t ^ bestExp a 4 k s.1)
    (fun s π => (t^4*v)^crosses (permute π s).1) (((2*n).choose j : ℚ≥0)*y^j)
    (t^((4+k)*q)*v^H) _ point (fun s => matching_moment s (t^4*v) y)
  simpa [restricted,lowHit] using h

theorem low_circle {m j k q H : ℕ} (e : Fin (m+1) ≃ Slots n)
    (marks : Finset (Fin (m+1))) (hd : marks.card=2*q) (hk : k ≤ 4)
    (hH : 2*n ≤ 64*H) (t y z v : ℚ≥0) (ht : t ≤ 1) (hv : v ≤ 1) :
    z^j * (((2*n).choose j : ℚ≥0)*y^j*(t^((4+k)*q)*v^H)*
      (restricted (cycleArcs e marks) j false).card) ≤
      (Fintype.card (Equiv.Perm (Slots n))*(1+2*(t^4*v)*y+y^2)^n) *
        ∑ b : Bool, matProduct (fun i => entry t z 4 k (decide (i ∈ marks))) b b := by
  let a := cycleArcs e marks
  let f (s : Finset (Slots n)) := t ^ bestExp a 4 k s * z ^ s.card
  have base := mul_le_mul_left' (low_bound (j := j) a hd hk hH t y v ht hv) (z^j)
  have circle : z^j * (∑ s : Layer (Slots n) j, t ^ bestExp a 4 k s.1) ≤
      ∑ b : Bool, matProduct (fun i => entry t z 4 k (decide (i ∈ marks))) b b := by
    rw [← all_graph_colours e marks]
    calc
      _ = ∑ s : Layer (Slots n) j, f s.1 := by
        rw [Finset.mul_sum]
        refine sum_congr rfl (fun s _ => ?_)
        simp only [f, (mem_powersetCard.mp s.2).2, mul_comm]
      _ ≤ _ := by
        rw [sum_coe_sort ((univ : Finset (Slots n)).powersetCard j) f]
        exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => zero_le _)
  rw [mul_left_comm (z^j) (Fintype.card (Equiv.Perm (Slots n))*(1+2*(t^4*v)*y+y^2)^n)] at base
  exact base.trans (mul_le_mul_left' circle _)

end WheelProofLow
