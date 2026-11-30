import WheelRows64
import WheelProofLow

/-! Turn the cycle and matching moments into the finite inequality for a
full number of 64-period blocks of the density-32/5 wheel. -/
namespace WheelCount64
open Finset WheelRows64 WheelProofPeriod WheelProofMatching WheelProofCuts
open WheelProofCircle WheelProofMinimal
open Wheel64 (Row)
open scoped BigOperators

def wheel (a : ℕ) := rep wheel64 (64*(a+1))
def checks (a : ℕ) := 1728*(a+1)
def pairs (a : ℕ) := 864*(a+1)
def halfContacts (a : ℕ) := 160*(a+1)
def threshold (a : ℕ) := 27*(a+1)

theorem sizes (a : ℕ) : (wheel a).length = checks a ∧
    (marks (wheel a)).card = 2*halfContacts a := by
  obtain ⟨_,_,h,h'⟩ := wheel_sizes (64*(a+1))
  unfold wheel checks halfContacts; omega

def normal (r : Row) (a j : ℕ) (bad population : ℕ) :=
  z r^j * ((checks a).choose j : ℚ≥0) * y r^j * t r^((4-r.k)*halfContacts a) *
    tilt r^(threshold a) * bad ≤
      2*population*(1+2*(t r)^4*tilt r*y r+y r^2)^(pairs a)*(eigen r)^(64*(a+1))

theorem cancel (r : Row) (hr : r ∈ Wheel64.rows) (a j bad population : ℕ)
    (h : z r^j * (((checks a).choose j : ℚ≥0)*y r^j*
      (t r^((4+r.k)*halfContacts a)*tilt r^(threshold a))*bad) ≤
      (population*(1+2*(t r)^4*tilt r*y r+y r^2)^(pairs a)) *
      (2 * scaledEigen r^(64*(a+1)))) : normal r a j bad population := by
  obtain ⟨hk,ht,_,_,_⟩ := parameters r hr
  let g := (t r ^ (5 * r.k)) ^ (64*(a+1))
  have pg : (0:ℚ) < g := pow_pos (pow_pos (show (0:ℚ) < t r from ht) _) _
  have ee : (4+r.k)*halfContacts a = (4-r.k)*halfContacts a+(5*r.k)*(64*(a+1)) := by
    have ek : 4+r.k = 4-r.k + 2*r.k := by omega
    rw [ek,Nat.add_mul]; unfold halfContacts; ring
  have pp : t r^((4+r.k)*halfContacts a) = t r^((4-r.k)*halfContacts a)*g := by
    rw [ee,pow_add,pow_mul (t r) (5*r.k)]
  rw [pp,scaledEigen,mul_pow] at h
  have bound :
      (z r^j * ((checks a).choose j : ℚ≥0) * y r^j * t r^((4-r.k)*halfContacts a) *
        tilt r^(threshold a) * bad) * g ≤
      (2*population*(1+2*(t r)^4*tilt r*y r+y r^2)^(pairs a)*(eigen r)^(64*(a+1))) * g := by
    convert h using 1 <;> dsimp [g] <;> ring
  unfold normal
  change (_ : ℚ) ≤ _
  exact le_of_mul_le_mul_right (show (_:ℚ) * _ ≤ _ * _ from bound) pg

theorem restricted_subset {I : Type*} [Fintype I] [DecidableEq I] {n : ℕ}
    (arcs : Arcs I n) (j : ℕ) (high : Bool) :
    restricted arcs j high ⊆ failingPerms (j := j) arcs := by
  classical
  intro π h
  obtain ⟨_,s,c,w,_⟩ := mem_filter.mp h
  exact mem_filter.mpr ⟨mem_univ _,s,c,mem_powerset.mpr w.1,w.2.1⟩

noncomputable def B {a n : ℕ} (e : Fin (wheel a).length ≃ Slots n) (j : ℕ) (high : Bool) :=
  restricted (cycleArcs e (marks (wheel a))) j high

theorem slot_count {a n : ℕ} (e : Fin (wheel a).length ≃ Slots n) :
    2*n=checks a ∧ n=pairs a := by
  have h := Fintype.card_congr e
  simp only [Slots,Fintype.card_fin,Fintype.card_prod,Fintype.card_bool,(sizes a).1] at h
  unfold checks pairs at *; omega

theorem ordinaryTrace (r : Row) (hr : r ∈ Wheel64.rows) (hreg : r.regime ≠ .high) (a : ℕ) :
    (∑ b : Bool, matProduct (fun i => entry (t r) (z r) 4 r.k
      (decide (i ∈ marks (wheel a)))) b b) ≤ 2 * scaledEigen r ^ (64*(a+1)) := by
  have h := row_trace r hr (64*(a+1))
  have e : entry64 (t r) (z r) (gamma r) r.k = entry (t r) (z r) 4 r.k := by
    funext i x y; simp [entry64,gamma,hreg]
  rw [e] at h
  exact h

theorem low (r : Row) (hr : r ∈ Wheel64.rows) (hreg : r.regime ≠ .high) (a n j : ℕ)
    (e : Fin (wheel a).length ≃ Slots n) :
    normal r a j (B e j false).card (Fintype.card (Equiv.Perm (Slots n))) := by
  obtain ⟨hk,_,ht,hv,_⟩ := parameters r hr
  obtain ⟨sz,np⟩ := slot_count e
  have hh : 2*n ≤ 64*threshold a := by rw [sz]; unfold checks threshold; omega
  have moment := WheelProofLow.low_circle (m := (wheel a).length-1) (j := j) e
    (marks (wheel a)) (sizes a).2 hk hh (t r) (y r) (z r) (tilt r) ht hv
  have total := moment.trans (mul_le_mul_left' (ordinaryTrace r hr hreg a) _)
  apply cancel r hr
  rw [sz] at total
  simpa only [B,np,mul_assoc] using total

theorem plain (r : Row) (hr : r ∈ Wheel64.rows) (hreg : r.regime = .plain)
    (a n j : ℕ) (e : Fin (wheel a).length ≃ Slots n) (high : Bool) :
    normal r a j (B e j high).card (Fintype.card (Equiv.Perm (Slots n))) := by
  obtain ⟨hk,_,ht,_,alt⟩ := parameters r hr
  have hv : tilt r = 1 := alt.resolve_left (by simp [hreg])
  obtain ⟨sz,np⟩ := slot_count e
  let arcs := cycleArcs e (marks (wheel a))
  have sub : (B e j high).card ≤ (failingPerms (j := j) arcs).card :=
    card_le_card (restricted_subset arcs j high)
  have moment := circle_cut_bound (m := (wheel a).length-1) (j := j) e (marks (wheel a))
    (sizes a).2 hk (t r) (y r) (z r) ht
  have total := moment.trans (mul_le_mul_left' (ordinaryTrace r hr (by simp [hreg]) a) _)
  apply cancel r hr
  rw [sz] at total
  rw [hv,one_pow,mul_one,mul_one]
  change _ ≤ _
  have base : z r^j * (((checks a).choose j : ℚ≥0)*y r^j*t r^((4+r.k)*halfContacts a)*
      (failingPerms (j := j) arcs).card) ≤ _ := total
  calc
    _ ≤ z r^j * (((checks a).choose j : ℚ≥0)*y r^j*t r^((4+r.k)*halfContacts a)*
        (failingPerms (j := j) arcs).card) :=
      mul_le_mul_left' (mul_le_mul_left' (Nat.cast_le.mpr sub) _) _
    _ ≤ _ := by simpa only [← np] using base

end WheelCount64
