import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Algebra.BigOperators.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Local minimality and endpoint avoidance for the two-regime wheel proof.
Cardinalities and probability inequalities are cross-multiplied. -/
namespace LocalCut
open scoped BigOperators

def disagreement (a b : Bool) : ℕ := if a = b then 0 else 1

def boundary {α : Type*} (c : α → Bool) (edges : List (α × α)) : ℕ :=
  (edges.map (fun e => disagreement (c e.1) (c e.2))).sum

def flip {α : Type*} [DecidableEq α] (c : α → Bool) (v : α) (w : α) : Bool :=
  if w = v then !(c w) else c w

theorem flip_away {α : Type*} [DecidableEq α] (c : α → Bool) (v : α)
    (edges : List (α × α)) (away : ∀ e ∈ edges, e.1 ≠ v ∧ e.2 ≠ v) :
    boundary (flip c v) edges = boundary c edges := by
  unfold boundary
  congr 1
  apply List.map_congr_left
  intro e he
  simp [flip, (away e he).1, (away e he).2]

/-- An edge list may count parallel edges. Expose the three incident edges
at a checker, oriented out of it for convenience, and leave the rest arbitrary. -/
theorem cubic_local_min {α : Type*} [DecidableEq α] (c : α → Bool)
    (v a b d : α) (ha : a ≠ v) (hb : b ≠ v) (hd : d ≠ v)
    (other : List (α × α)) (away : ∀ e ∈ other, e.1 ≠ v ∧ e.2 ≠ v)
    (minimal : boundary c ([(v,a),(v,b),(v,d)] ++ other) ≤
      boundary (flip c v) ([(v,a),(v,b),(v,d)] ++ other)) :
    disagreement (c v) (c a) + disagreement (c v) (c b) + disagreement (c v) (c d) ≤ 1 := by
  have off := flip_away c v other away
  unfold boundary at minimal off
  simp only [List.map_append, List.sum_append, off, Nat.add_le_add_iff_right] at minimal
  simp [flip, ha, hb, hd] at minimal
  cases hv : c v <;> cases hx : c a <;> cases hy : c b <;> cases hz : c d <;>
    simp_all [disagreement]

/-- In particular, an endpoint of an ordinary crossing cannot also be an
endpoint of a crossing matching edge. -/
theorem disallow_second_crossing (a b x y : Bool)
    (localMin : disagreement a b + disagreement a x + disagreement a y ≤ 1)
    (ordinary : a ≠ b) : a = x ∧ a = y := by
  cases a <;> cases b <;> cases x <;> cases y <;> simp_all [disagreement]

/-- Starting with any violating colouring, minimize over all checker choices
with contacts fixed. Its threshold depends only on those fixed contacts. -/
theorem minimize_fixed_contacts {α : Type*} [Fintype α]
    (contacts : Finset α) (edges : List (α × α)) (original : α → Bool)
    (threshold : ℕ) (bad : boundary original edges < threshold) :
    ∃ c : α → Bool, (∀ x ∈ contacts, c x = original x) ∧ boundary c edges < threshold ∧
      ∀ c' : α → Bool, (∀ x ∈ contacts, c' x = original x) →
        boundary c edges ≤ boundary c' edges := by
  classical
  let choices := Finset.univ.filter (fun c : α → Bool => ∀ x ∈ contacts, c x = original x)
  have get (c : α → Bool) : c ∈ choices ↔ ∀ x ∈ contacts, c x = original x := by simp [choices]
  have initial : original ∈ choices := (get _).mpr (by simp)
  obtain ⟨c, hc, hmin⟩ := choices.exists_min_image (fun f => boundary f edges) ⟨_, initial⟩
  exact ⟨c, (get _).mp hc, lt_of_le_of_lt (hmin _ initial) bad,
    fun c' h => hmin _ ((get _).mpr h)⟩

/-- Count the admissible pairs of endpoint sets with prescribed size on
both sides. Avoiding `badL` and `badR` is a condition on two independent
endpoint choices. -/
theorem count_endpoint_pairs {α δ : Type*} [DecidableEq α] [DecidableEq δ]
    (L badL : Finset α) (R badR : Finset δ) (b : ℕ)
    (hl : badL ⊆ L) (hr : badR ⊆ R) :
    ((((L \ badL).powersetCard b).product ((R \ badR).powersetCard b)).card) =
      (L.card - badL.card).choose b * (R.card - badR.card).choose b := by
  calc
    _ = ((L \ badL).powersetCard b).card * ((R \ badR).powersetCard b).card :=
      Finset.card_product _ _
    _ = _ := by rw [Finset.card_powersetCard, Finset.card_powersetCard,
      Finset.card_sdiff hl, Finset.card_sdiff hr]

/-- Avoiding the next forbidden checker is no easier after avoiding earlier
ones. This is the elementary without-replacement step. -/
theorem avoid_step (n s b : ℕ) (hn : n < s) :
    n.choose b * s ≤ (n+1).choose b * (s-b) := by
  have hc : (n+1) * (n.choose b * s) ≤ (n+1) * ((n+1).choose b * (s-b)) := calc
    (n+1) * (n.choose b * s) = (n.choose b * (n+1)) * s := by ring
    _ = ((n+1).choose b * (n+1-b)) * s := by rw [Nat.choose_mul_succ_eq]
    _ = (n+1).choose b * (s*(n+1-b)) := by ring
    _ ≤ (n+1).choose b * ((s-b)*(n+1)) := by
      apply Nat.mul_le_mul_left
      rw [Nat.mul_sub, Nat.sub_mul, Nat.mul_comm s (n+1), Nat.mul_comm b (n+1)]
      exact Nat.sub_le_sub_left (Nat.mul_le_mul_right b hn) _
    _ = (n+1) * ((n+1).choose b * (s-b)) := by ring
  exact Nat.le_of_mul_le_mul_left hc (by omega)

/-- The exact hypergeometric avoidance probability is at most the
with-replacement estimate, including the case `s-j < b`. -/
theorem avoid_many (s b j : ℕ) (hj : j ≤ s) :
    (s-j).choose b * s^j ≤ s.choose b * (s-b)^j := by
  induction j with
  | zero => simp
  | succ j ih =>
    have h1 := avoid_step (s-(j+1)) s b (by omega)
    have he : s-(j+1)+1 = s-j := by omega
    rw [he] at h1
    calc
      (s-(j+1)).choose b * s^(j+1) = ((s-(j+1)).choose b * s) * s^j := by ring
      _ ≤ ((s-j).choose b * (s-b)) * s^j := Nat.mul_le_mul_right _ h1
      _ = ((s-j).choose b * s^j) * (s-b) := by ring
      _ ≤ (s.choose b * (s-b)^j) * (s-b) := Nat.mul_le_mul_right _ (ih (by omega))
      _ = s.choose b * (s-b)^(j+1) := by ring

/-- For a cut of unequal side sizes `s` and `t`, forcing `b` crossings gives
at least the endpoint suppression that holds at a balanced cut. The
parameter `p` is any certified lower bound for `b/(s+t)`. -/
theorem balanced_bound (s t b p : ℚ) (bs : b ≤ s) (bt : b ≤ t)
    (pb : p*(s+t) ≤ b) (hp : 0 ≤ p) (hp' : p ≤ 1) :
    (s-b)*(t-b) ≤ (1-2*p)^2 * (s*t) := by
  have first : (s-b)*(t-b) ≤ (s-p*(s+t))*(t-p*(s+t)) :=
    mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
  refine first.trans ?_
  have h := mul_nonneg (mul_nonneg hp (sub_nonneg.mpr hp')) (sq_nonneg (s-t))
  nlinarith only [h]

/-- The joint suppression used in the high-crossing regime, with all
denominators cleared. The two binomial products count actual pairs of
endpoint subsets. The factor `(31/32)^(2j)` is exact. -/
theorem high_avoidance (s t b j : ℕ) (hs : 0 < s) (ht : 0 < t)
    (bs : b ≤ s) (bt : b ≤ t) (js : j ≤ s) (jt : j ≤ t) (high : s+t ≤ 64*b) :
    ((s-j).choose b * (t-j).choose b) * 1024^j ≤
      (s.choose b * t.choose b) * 961^j := by
  have singles := Nat.mul_le_mul (avoid_many s b j js) (avoid_many t b j jt)
  have joint : ((s-j).choose b * (t-j).choose b) * (s*t)^j ≤
      (s.choose b * t.choose b) * ((s-b)*(t-b))^j := by
    simpa only [mul_pow, mul_assoc, mul_left_comm, mul_comm] using singles
  have hs' : (b : ℚ) ≤ s := by exact_mod_cast bs
  have ht' : (b : ℚ) ≤ t := by exact_mod_cast bt
  have hm' : (s : ℚ) + t ≤ 64*b := by exact_mod_cast high
  have ratio := balanced_bound s t b (1/64) hs' ht' (by linarith) (by norm_num) (by norm_num)
  have ratio' : 1024*((s-b)*(t-b)) ≤ 961*(s*t) := by
    zify [bs, bt]
    norm_num at ratio
    exact_mod_cast (show (1024 : ℚ) * (((s : ℚ)-b)*(t-b)) ≤ 961*(s*t) by linarith)
  have pw := Nat.pow_le_pow_left ratio' j
  rw [mul_pow (1024:ℕ) ((s-b)*(t-b)), mul_pow (961:ℕ) (s*t)] at pw
  let A := (s-j).choose b * (t-j).choose b
  let D := s.choose b * t.choose b
  have total : ((A*1024^j)*(s*t)^j) ≤ (D*961^j)*(s*t)^j := calc
    _ = (A*(s*t)^j)*1024^j := by ring
    _ ≤ (D*((s-b)*(t-b))^j)*1024^j := Nat.mul_le_mul_right _ joint
    _ = D*(1024^j*((s-b)*(t-b))^j) := by ring
    _ ≤ D*(961^j*(s*t)^j) := Nat.mul_le_mul_left _ pw
    _ = _ := by ring
  exact Nat.le_of_mul_le_mul_right total (Nat.pow_pos (Nat.mul_pos hs ht))

/-- Perfect matchings are fixed-point-free involutions of their label set. -/
abbrev Matching (α : Type*) := {f : Equiv.Perm α //
  (∀ a, f (f a) = a) ∧ (∀ a, f a ≠ a)}

/-- Label changes transport the actual internal matchings bijectively. -/
def relabel {α δ : Type*} (e : α ≃ δ) : Matching α ≃ Matching δ where
  toFun f := ⟨(e.equivCongr e) f.1, by
    constructor
    · intro x; change e (f.1 (e.symm (e (f.1 (e.symm x)))) ) = x
      simp [f.2.1]
    · intro x hx; apply f.2.2 (e.symm x); apply e.injective
      simpa using hx⟩
  invFun f := ⟨(e.symm.equivCongr e.symm) f.1, by
    constructor
    · intro x; change e.symm (f.1 (e (e.symm (f.1 (e x))))) = x
      simp [f.2.1]
    · intro x hx; apply f.2.2 (e x); apply e.symm.injective
      simpa using hx⟩
  left_inv f := by
    apply Subtype.ext; ext x
    change e.symm (e (f.1 (e.symm (e x)))) = f.1 x
    simp
  right_inv f := by
    apply Subtype.ext; ext x
    change e (e.symm (f.1 (e (e.symm x)))) = f.1 x
    simp

/-- A matching with prescribed crossing endpoints consists of a crossing
bijection and two internal perfect matchings on the remaining checkers. -/
abbrev Completion {α δ : Type*} (u : Finset α) (v : Finset δ) :=
  (↥u ≃ ↥v) × Matching {a : α // a ∉ u} × Matching {a : δ // a ∉ v}

/-- Every endpoint pair in a given crossing layer has identical completion
multiplicity. The explicit equivalence proves uniformity and independence
of the two subset choices under the uniform conditional matching model. -/
noncomputable def completionEquiv {α δ : Type*} [Fintype α] [Fintype δ]
    [DecidableEq α] [DecidableEq δ] (u u' : Finset α) (v v' : Finset δ)
    (hu : u.card = u'.card) (hv : v.card = v'.card) :
    Completion u v ≃ Completion u' v' := by
  classical
  have eu : Fintype.card ↥u = Fintype.card ↥u' := by simpa using hu
  have ev : Fintype.card ↥v = Fintype.card ↥v' := by simpa using hv
  let a := Fintype.equivOfCardEq eu
  let b := Fintype.equivOfCardEq ev
  let a' := Fintype.equivOfCardEq (Fintype.card_compl_eq_card_compl
    (fun x : α => x ∈ u) (fun x : α => x ∈ u') eu)
  let b' := Fintype.equivOfCardEq (Fintype.card_compl_eq_card_compl
    (fun x : δ => x ∈ v) (fun x : δ => x ∈ v') ev)
  exact (a.equivCongr b).prodCongr ((relabel a').prodCongr (relabel b'))

/-- Membership-preserving permutation of equal-cardinality marked subsets. -/
theorem subsetPermutation {α : Type*} [Fintype α] (u v : Finset α)
    (same : u.card = v.card) : ∃ e : Equiv.Perm α, ∀ x, e x ∈ v ↔ x ∈ u := by
  classical
  let p := fun x => x ∈ u
  let q := fun x => x ∈ v
  have ep : Fintype.card (Subtype p) = Fintype.card (Subtype q) := by simpa [p,q] using same
  let a := Fintype.equivOfCardEq ep
  let b := Fintype.equivOfCardEq (Fintype.card_compl_eq_card_compl p q ep)
  let e := ((Equiv.sumCompl p).symm.trans (a.sumCongr b)).trans (Equiv.sumCompl q)
  refine ⟨e, fun x => ?_⟩
  change q (e x) ↔ p x
  by_cases h : p x
  · simp only [e, Equiv.trans_apply, Equiv.sumCompl_apply_symm_of_pos p x h,
      Equiv.sumCongr_apply, Sum.map_inl, Equiv.sumCompl_apply_inl]
    exact iff_of_true (a ⟨x,h⟩).property h
  · simp only [e, Equiv.trans_apply, Equiv.sumCompl_apply_symm_of_neg p x h,
      Equiv.sumCongr_apply, Sum.map_inr, Equiv.sumCompl_apply_inr]
    exact iff_of_false (b ⟨x,h⟩).property h

/-- The actual fibre consists of perfect matchings on the entire disjoint
union whose crossing endpoints are exactly the prescribed subsets. -/
def hasEndpoints {α δ : Type*} (u : Finset α) (v : Finset δ) (f : Matching (α ⊕ δ)) : Prop :=
  (∀ x, (f.1 (.inl x)).isRight = true ↔ x ∈ u) ∧
  (∀ y, (f.1 (.inr y)).isLeft = true ↔ y ∈ v)

theorem relabel_apply {α δ : Type*} (e : α ≃ δ) (f : Matching α) (x : α) :
    (relabel e f).1 (e x) = e (f.1 x) := by
  change e (f.1 (e.symm (e x))) = _
  simp

/-- The raw matching fibres themselves are equipotent. No independence or
probabilistic assumption is needed beyond uniform sampling of matchings. -/
theorem raw_fibres_equipotent {α δ : Type*} [Fintype α] [Fintype δ]
    (u u' : Finset α) (v v' : Finset δ) (hu : u.card = u'.card) (hv : v.card = v'.card) :
    Nonempty ({f : Matching (α ⊕ δ) // hasEndpoints u v f} ≃
      {f : Matching (α ⊕ δ) // hasEndpoints u' v' f}) := by
  classical
  obtain ⟨p, hp⟩ := subsetPermutation u u' hu
  obtain ⟨q, hq⟩ := subsetPermutation v v' hv
  let e := p.sumCongr q
  refine ⟨(relabel e).subtypeEquiv (fun f => ?_)⟩
  have left (x : α) : ((relabel e f).1 (.inl (p x))).isRight = (f.1 (.inl x)).isRight := by
    change ((relabel e f).1 (e (.inl x))).isRight = _
    rw [relabel_apply]; cases f.1 (.inl x) <;> rfl
  have right (x : δ) : ((relabel e f).1 (.inr (q x))).isLeft = (f.1 (.inr x)).isLeft := by
    change ((relabel e f).1 (e (.inr x))).isLeft = _
    rw [relabel_apply]; cases f.1 (.inr x) <;> rfl
  constructor
  · rintro ⟨hl,hr⟩
    constructor
    · intro x; obtain ⟨x,rfl⟩ := p.surjective x; rw [left, hp]; exact hl x
    · intro y; obtain ⟨y,rfl⟩ := q.surjective y; rw [right, hq]; exact hr y
  · rintro ⟨hl,hr⟩
    constructor
    · intro x; rw [← left, ← hp]; exact hl (p x)
    · intro y; rw [← right, ← hq]; exact hr (q y)

theorem unique_endpoints {α δ : Type*} (u u' : Finset α) (v v' : Finset δ)
    (f : Matching (α ⊕ δ)) (h : hasEndpoints u v f) (h' : hasEndpoints u' v' f) :
    u = u' ∧ v = v' := by
  exact ⟨Finset.ext (fun x => (h.1 x).symm.trans (h'.1 x)),
    Finset.ext (fun y => (h.2 y).symm.trans (h'.2 y))⟩

noncomputable def fibreSize {α δ : Type*} [Fintype α] [Fintype δ]
    (u : Finset α) (v : Finset δ) : ℕ := by
  classical
  exact Fintype.card {f : Matching (α ⊕ δ) // hasEndpoints u v f}

/-- This sum counts actual matchings once each by `unique_endpoints`. -/
noncomputable def matchingCount {α δ : Type*} [Fintype α] [Fintype δ]
    (U : Finset α) (V : Finset δ) (b : ℕ) :=
  ∑ pair ∈ ((U.powersetCard b).product (V.powersetCard b)), fibreSize pair.1 pair.2

theorem matchingCount_eq {α δ : Type*} [Fintype α] [Fintype δ]
    (U u : Finset α) (V v : Finset δ) (b : ℕ) (hu : u.card = b) (hv : v.card = b) :
    matchingCount U V b = (U.card.choose b * V.card.choose b) * fibreSize u v := by
  classical
  have weights (p : Finset α × Finset δ) (hp : p ∈ (U.powersetCard b).product (V.powersetCard b)) :
      fibreSize p.1 p.2 = fibreSize u v := by
    obtain ⟨hL,hR⟩ := Finset.mem_product.mp hp
    obtain ⟨e⟩ := raw_fibres_equipotent p.1 u p.2 v
      ((Finset.mem_powersetCard.mp hL).2.trans hu.symm)
      ((Finset.mem_powersetCard.mp hR).2.trans hv.symm)
    exact Fintype.card_congr e
  unfold matchingCount
  rw [Finset.sum_congr rfl weights, Finset.sum_const, nsmul_eq_mul]
  congr 1
  exact (Finset.card_product _ _).trans (by simp [Finset.card_powersetCard])

/-- End-to-end conditional bound. Its numerator counts precisely the
matchings with `b` crossing edges avoiding all forbidden endpoints, and its
denominator counts all matchings with that number of crossing edges. -/
theorem conditional_high {α δ : Type*} [Fintype α] [Fintype δ] [DecidableEq α] [DecidableEq δ]
    (badL : Finset α) (badR : Finset δ) (b j : ℕ) (leftCount : badL.card = j)
    (rightCount : badR.card = j) (bs : b ≤ Fintype.card α) (bt : b ≤ Fintype.card δ)
    (ls : 0 < Fintype.card α) (rt : 0 < Fintype.card δ)
    (large : Fintype.card α + Fintype.card δ ≤ 64*b) :
    matchingCount (Finset.univ \ badL) (Finset.univ \ badR) b * 1024^j ≤
      matchingCount (Finset.univ : Finset α) (Finset.univ : Finset δ) b * 961^j := by
  classical
  obtain ⟨u, _, hu⟩ := Finset.exists_subset_card_eq
    (show b ≤ (Finset.univ : Finset α).card by simpa using bs)
  obtain ⟨v, _, hv⟩ := Finset.exists_subset_card_eq
    (show b ≤ (Finset.univ : Finset δ).card by simpa using bt)
  have jl := badL.card_le_univ
  have jr := badR.card_le_univ
  rw [leftCount] at jl
  rw [rightCount] at jr
  have H := Nat.mul_le_mul_right (fibreSize u v)
    (high_avoidance _ _ b j ls rt bs bt jl jr large)
  rw [matchingCount_eq _ u _ v b hu hv, matchingCount_eq _ u _ v b hu hv]
  simp only [Finset.card_sdiff (Finset.subset_univ _), leftCount, rightCount, Finset.card_univ]
  simpa only [mul_assoc, mul_left_comm, mul_comm] using H

end LocalCut
