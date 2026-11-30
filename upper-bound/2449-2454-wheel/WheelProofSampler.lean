import WheelProofMatching
import LocalCut

/-! Equivalence of the two probability spaces used for the wheel. Uniform
permutations of paired slots induce the uniform distribution on actual
fixed-point-free involutions. Every result concerns finite exact sums. -/
namespace WheelProofSampler
open WheelProofMatching LocalCut Finset
open scoped BigOperators

variable {α : Type*} [Fintype α]

/-- Select the lesser-ranked endpoint of each undirected matching edge. -/
abbrev Rep (rank : α ≃ Fin (Fintype.card α)) (f : Matching α) :=
  {x : α // rank x < rank (f.1 x)}

def other_lt (rank : α ≃ Fin (Fintype.card α)) (f : Matching α) (x : α)
    (h : ¬ rank x < rank (f.1 x)) : rank (f.1 x) < rank x :=
  lt_of_le_of_ne (le_of_not_gt h) (fun eq => f.2.2 x (rank.injective eq))

/-- Orient all edges by one common label order. Its inverse recovers the
chosen representative and which of its two slots an actual vertex uses. -/
def repIso (rank : α ≃ Fin (Fintype.card α)) (f : Matching α) : Rep rank f × Bool ≃ α where
  toFun p := if p.2 then f.1 p.1.1 else p.1.1
  invFun x := if h : rank x < rank (f.1 x) then (⟨x,h⟩, false)
    else (⟨f.1 x, by rw [f.2.1]; exact other_lt rank f x h⟩, true)
  left_inv p := by
    obtain ⟨⟨x,hx⟩,b⟩ := p
    have hback : ¬rank (f.1 x) < rank (f.1 (f.1 x)) := by rw [f.2.1]; exact not_lt_of_ge hx.le
    have hx' : ¬rank (f.1 x) < rank x := not_lt_of_ge hx.le
    cases b <;> simp [hx, hx', hback, f.2.1]
  right_inv x := by
    by_cases hx : rank x < rank (f.1 x) <;> simp [hx, f.2.1]

def flipSlot {α : Type*} (p : α × Bool) : α × Bool := (p.1, !p.2)

def standard {n : ℕ} : Matching (Slots n) := ⟨
  ⟨flipSlot, flipSlot, by rintro ⟨i,b⟩; cases b <;> rfl,
    by rintro ⟨i,b⟩; cases b <;> rfl⟩, by
    constructor
    · rintro ⟨i,b⟩; cases b <;> rfl
    · rintro ⟨i,b⟩; cases b <;> simp [flipSlot]⟩

theorem rep_flip (rank : α ≃ Fin (Fintype.card α)) (f : Matching α)
    (x : Rep rank f × Bool) : repIso rank f (flipSlot x) = f.1 (repIso rank f x) := by
  obtain ⟨r,b⟩ := x
  cases b <;> simp [flipSlot, repIso, f.2.1]

/-- Any perfect matching on `2n` vertices can be represented by a pairing
of ordered slots, so discarding slot labels omits no graph. -/
theorem represent {n : ℕ} (f : Matching (Slots n)) :
    ∃ e : Equiv.Perm (Slots n), relabel e standard = f := by
  classical
  let rank := Fintype.equivFin (Slots n)
  have eq := Fintype.card_congr (repIso rank f)
  simp only [Slots, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin] at eq
  have count : Fintype.card (Fin n) = Fintype.card (Rep rank f) := by
    rw [Fintype.card_fin]; omega
  let r := Fintype.equivOfCardEq count
  let e := (r.prodCongr (Equiv.refl Bool)).trans (repIso rank f)
  refine ⟨e, Subtype.ext ?_⟩
  apply Equiv.ext
  intro x
  obtain ⟨x,rfl⟩ := e.surjective x
  rw [relabel_apply]
  exact rep_flip rank f ((r.prodCongr (Equiv.refl Bool)) x)

def sample {n : ℕ} (π : Equiv.Perm (Slots n)) := relabel π.symm standard

theorem relabel_trans {X Y Z : Type*} (e : X ≃ Y) (g : Y ≃ Z) (f : Matching X) :
    relabel g (relabel e f) = relabel (e.trans g) f := by
  apply Subtype.ext; ext x; rfl

/-- Every event (or weighted observable) on involutions has the same
expectation under the slot permutation sampler. -/
theorem uniform_sampler {n : ℕ} (F : Matching (Slots n) → ℚ≥0) :
    Fintype.card (Matching (Slots n)) * (∑ π : Equiv.Perm (Slots n), F (sample π)) =
      Fintype.card (Equiv.Perm (Slots n)) * ∑ f : Matching (Slots n), F f := by
  classical
  have same (f : Matching (Slots n)) :
      (∑ π : Equiv.Perm (Slots n), F (relabel π.symm f)) =
      ∑ π : Equiv.Perm (Slots n), F (sample π) := by
    obtain ⟨σ,rfl⟩ := represent f
    let e : Equiv.Perm (Slots n) ≃ Equiv.Perm (Slots n) :=
      (Equiv.refl _).equivCongr σ.symm
    refine Fintype.sum_equiv e _ _ (fun π => ?_)
    rw [relabel_trans]
    rfl
  calc
    _ = ∑ f : Matching (Slots n), ∑ π : Equiv.Perm (Slots n), F (relabel π.symm f) := by
      simp_rw [same]; simp [nsmul_eq_mul]
    _ = ∑ π : Equiv.Perm (Slots n), ∑ f : Matching (Slots n), F (relabel π.symm f) := Finset.sum_comm
    _ = _ := by
      have h (π : Equiv.Perm (Slots n)) :
          (∑ f : Matching (Slots n), F (relabel π.symm f)) = ∑ f, F f := (relabel π.symm).sum_comp F
      simp_rw [h]; simp [nsmul_eq_mul]

/-- Count each crossing matching edge at its unique selected endpoint. -/
def edgeCrosses [DecidableEq α] (f : Matching α) (s : Finset α) :=
  ∑ x : α, (if x ∈ s ∧ f.1 x ∉ s then 1 else 0 : ℕ)

theorem standard_cross {n : ℕ} (s : Finset (Slots n)) : edgeCrosses standard s = crosses s := by
  rw [edgeCrosses, Fintype.sum_prod_type]
  unfold crosses
  refine sum_congr rfl (fun i _ => ?_)
  simp only [Fintype.sum_bool]
  by_cases h : (i, false) ∈ s <;> by_cases h' : (i, true) ∈ s <;>
    simp [standard, flipSlot, cross, pairLabels, h, h']

theorem sample_cross {n j : ℕ} (π : Equiv.Perm (Slots n)) (s : Layer (Slots n) j) :
    edgeCrosses (sample π) s.1 = crosses (permute π s).1 := by
  rw [← standard_cross]
  unfold edgeCrosses
  refine Fintype.sum_equiv π _ _ (fun x => ?_)
  have b : π ((sample π).1 x) = (standard (n := n)).1 (π x) := by
    change π (π.symm ((standard (n := n)).1 (π x))) = _
    simp
  simp only [permute, Finset.mem_map_equiv]
  rw [← b]
  simp

end WheelProofSampler
