import CenterAlgorithm
import OrdinaryHallMatching
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.ProdSigma
import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.Order.Ring.Int

/-! Executable distinct representatives for the corrected incidence graph in
Section 9. Two copies of each vertex make the diagonal prohibition in the
capped assignment solver harmless, even for an unused right vertex. -/

namespace OrdinaryHallAlgorithm

open CenterFactor CenterOptimal CenterScaling CenterAlgorithm Finset
open scoped BigOperators

variable {C R : Type} [DecidableEq C] [DecidableEq R]

private abbrev Vertex (C R : Type) := (Sum C R) × Bool

private def nodes (cs : List C) (rs : List R) : List (Vertex C R) :=
  (cs.map Sum.inl ++ rs.map Sum.inr).product [false,true]

omit [DecidableEq C] [DecidableEq R] in
private theorem nodes_full (cs : List C) (rs : List R)
    (hc : ∀ c, c ∈ cs) (hr : ∀ r, r ∈ rs) : ∀ u, u ∈ nodes cs rs := by
  rintro ⟨c | r, b⟩ <;> cases b <;> simp [nodes,List.mem_product,List.mem_map,hc,hr]

omit [DecidableEq C] [DecidableEq R] in
private theorem nodes_nodup (cs : List C) (rs : List R) (hc : cs.Nodup) (hr : rs.Nodup) :
    (nodes cs rs).Nodup := by
  apply List.Nodup.product _ (by decide : [false,true].Nodup)
  apply (hc.map Sum.inl_injective).append (hr.map Sum.inr_injective)
  intro x hx hx'
  aesop

omit [DecidableEq C] [DecidableEq R] in
private theorem nodes_length (cs : List C) (rs : List R) :
    (nodes cs rs).length = (cs.length + rs.length)*2 := by
  exact (List.length_product (cs.map Sum.inl ++ rs.map Sum.inr : List (Sum C R)) [false,true]).trans
    (by simp only [List.length_append,List.length_map]; rfl)

private def flip {A : Type} (g : A → A) (u : A × Bool) : A × Bool := (g u.1,!u.2)

private def permMatrix {A : Type} [DecidableEq A] (g : A → A) (i j : A × Bool) : Int :=
  if j = flip g i then 1 else 0

private theorem list_total {A : Type} [DecidableEq A] [Fintype A] (vs : List A) (nd : vs.Nodup)
    (full : ∀ i, i ∈ vs) (f : A → Int) : total vs f = ∑ i, f i := by
  have as_set (xs : List A) (h : xs.Nodup) : total xs f = ∑ i ∈ xs.toFinset, f i := by
    induction xs with
    | nil => simp [total]
    | cons a xs ih =>
      obtain ⟨ha,hx⟩ := List.nodup_cons.mp h
      simpa [total,List.toFinset_cons,ha] using congrArg (f a + ·) (ih hx)
  have e : vs.toFinset = univ := Finset.eq_univ_of_forall (by simpa using full)
  rw [as_set vs nd,e]

private theorem matrix_factor {A : Type} [DecidableEq A] [Fintype A] (g : A → A)
    (inv : Function.Involutive g) (vs : List (A × Bool)) (nd : vs.Nodup) (full : ∀ i, i ∈ vs) :
    Factor vs 1 (permMatrix g) := by
  have ff (i : A × Bool) : flip g (flip g i) = i := by rcases i with ⟨a,b⟩; simp [flip,inv a]
  refine ⟨fun i _ j _ => by by_cases h : j = flip g i <;> simp [permMatrix,h],
    ?_,?_,?_⟩
  · rintro ⟨a,b⟩ _; cases b <;> simp [permMatrix,flip]
  · intro i _; rw [list_total vs nd full]; simp [permMatrix]
  · intro j _; rw [list_total vs nd full]
    have eq (i) : j = flip g i ↔ i = flip g j :=
      ⟨fun h => h ▸ (ff i).symm,fun h => h ▸ (ff j).symm⟩
    simp [permMatrix,eq]

private noncomputable def mate (f : C → R) : Sum C R → Sum C R
  | .inl c => .inr (f c)
  | .inr r => by
    classical
    exact if h : ∃ c, f c = r then .inl h.choose else .inr r

omit [DecidableEq C] [DecidableEq R] in
private theorem mate_inv (f : C → R) (inj : Function.Injective f) : Function.Involutive (mate f) := by
  intro u
  cases u with
  | inl c =>
    have h : ∃ a, f a = f c := ⟨c,rfl⟩
    simp [mate,h,inj h.choose_spec]
  | inr r =>
    by_cases h : ∃ c, f c = r
    · simp [mate,h,h.choose_spec]
    · simp [mate,h]

/-- Only the outgoing row of the first copy of a left vertex is constrained. -/
private def penalty (row : C → Finset R) : Vertex C R → Vertex C R → Bool
  | (.inl c,false), (.inr r,true) => decide (r ∉ row c)
  | (.inl _,false), _ => true
  | _, _ => false

omit [DecidableEq C] in
private theorem free (f : C → R) (hit : ∀ c, f c ∈ row c) (u : Vertex C R) :
    penalty row u (flip (mate f) u) = false := by
  rcases u with ⟨c | r,b⟩ <;> cases b <;> simp [penalty,flip,mate,hit]

/-- On explicitly enumerated finite sides the output is a lookup function.
The assignment matrix is materialized once, before an individual row is read. -/
def run (cs : List C) (rs : List R) (hc : ∀ c, c ∈ cs) (hr : ∀ r, r ∈ rs)
    (row : C → Finset R) : CenterScan.Meter (factorBudget (nodes cs rs).length 1 1) (C → Option R) :=
  let m := binaryAssignment (nodes cs rs) (nodes_full cs rs hc hr) (permMatrix id) (penalty row)
  ⟨fun c => rs.find? (fun r => decide (m.result (.inl c,false) (.inr r,true) = 1)),
    m.inspections,m.bound⟩

theorem work (cs : List C) (rs : List R) (hc : ∀ c, c ∈ cs) (hr : ∀ r, r ∈ rs)
    (row : C → Finset R) :
    (run cs rs hc hr row).inspections ≤ factorBudget ((cs.length + rs.length)*2) 1 1 := by
  rw [← nodes_length cs rs]
  exact (run cs rs hc hr row).bound

/-- Validity for an arbitrary feasible bipartite graph. Existence of an
assignment is used only in the proof of zero optimum. -/
theorem correct [Fintype C] [Fintype R] (cs : List C) (rs : List R) (dc : cs.Nodup) (dr : rs.Nodup)
    (hc : ∀ c, c ∈ cs) (hr : ∀ r, r ∈ rs) (row : C → Finset R)
    (existsMatching : ∃ f : C → R, Function.Injective f ∧ ∀ c, f c ∈ row c) :
    let a := (run cs rs hc hr row).result
    (∀ c, ∃ r ∈ row c, a c = some r) ∧ (∀ c d r, a c = some r → a d = some r → c = d) := by
  let vs := nodes cs rs
  have nd := nodes_nodup cs rs dc dr
  have full := nodes_full cs rs hc hr
  let y := (binaryAssignment vs full (permMatrix id) (penalty row)).result
  obtain ⟨fy,oy⟩ := binaryAssignment_correct vs nd full (permMatrix id)
    (matrix_factor id (fun _ => rfl) vs nd full) (penalty row)
  change Factor vs 1 y at fy
  obtain ⟨f,inj,hit⟩ := existsMatching
  let z := permMatrix (mate f)
  let w := fun i j => ((penalty row i j).toNat : Int)
  have upper : objective vs w y ≤ objective vs w z :=
    oy z (matrix_factor (mate f) (mate_inv f inj) vs nd full)
  have zero (i j : Vertex C R) : z i j * w i j = 0 := by
    by_cases eq : j = flip (mate f) i
    · subst j; simp [w,free f hit]
    · simp [z,permMatrix,eq]
  have totals (a : Vertex C R → Vertex C R → Int) :
      objective vs w a = ∑ i, ∑ j, a i j * w i j := by
    simp only [objective,list_total vs nd full]; simp [Int.mul_comm]
  rw [totals,totals] at upper
  simp only [zero,Finset.sum_const_zero] at upper
  have nn (i j) : 0 ≤ y i j := by rcases fy.unit i (full _) j (full _) with h | h <;> omega
  have np (i j) : 0 ≤ y i j * w i j := mul_nonneg (nn i j) (Int.natCast_nonneg _)
  have cost0 : (∑ i, ∑ j, y i j * w i j) = 0 :=
    le_antisymm upper (by apply Finset.sum_nonneg; intro i _; exact Finset.sum_nonneg (fun j _ => np i j))
  have entry0 (i j) : y i j * w i j = 0 := by
    have row0 := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => Finset.sum_nonneg (fun l _ => np k l))).mp cost0 i (mem_univ i)
    exact (Finset.sum_eq_zero_iff_of_nonneg (fun l _ => np i l)).mp row0 j (mem_univ j)
  have allowed (i j) (one : y i j = 1) : penalty row i j = false := by
    have v := entry0 i j
    rw [one,one_mul] at v
    cases e : penalty row i j <;> simp [w,e] at *
  have has (c : C) : ∃ r ∈ row c, y (.inl c,false) (.inr r,true) = 1 := by
    let i : Vertex C R := (.inl c,false)
    have h : ∃ j, y i j = 1 := by
      by_contra! h
      have all0 (j) : y i j = 0 := (fy.unit i (full _) j (full _)).resolve_right (h j)
      have := fy.row i (full _)
      simp [list_total vs nd full,all0] at this
    obtain ⟨⟨d,b⟩,one⟩ := h
    have ok := allowed _ _ one
    cases d with
    | inl d => cases b <;> simp [i,penalty] at ok
    | inr r =>
      cases b
      · simp [i,penalty] at ok
      · exact ⟨r,by simpa [i,penalty] using ok,one⟩
  have conflict (i k j) (p : y i j = 1) (q : y k j = 1) : i = k := by
    by_contra ne
    have subset : ({i,k} : Finset (Vertex C R)) ⊆ univ := subset_univ _
    have le := Finset.sum_le_sum_of_subset_of_nonneg subset (fun a _ _ => nn a j)
    have col := fy.col j (full _)
    rw [list_total vs nd full] at col
    simp [ne,p,q,col] at le
  let pick := (run cs rs hc hr row).result
  have picked (c r) (h : pick c = some r) : y (.inl c,false) (.inr r,true) = 1 :=
    of_decide_eq_true (List.find?_some (p := fun s => decide (y (.inl c,false) (.inr s,true) = 1)) h)
  constructor
  · intro c
    obtain ⟨r,_,one⟩ := has c
    have h : (pick c).isSome := List.find?_isSome.mpr ⟨r,hr r,decide_eq_true one⟩
    cases e : pick c with
    | none => simp [e] at h
    | some s => exact ⟨s,by simpa [penalty] using allowed _ _ (picked c s e),e⟩
  · intro c d r h k
    simpa using conflict _ _ _ (picked c r h) (picked d r k)


section Corrected
open OrdinaryHallMatching
variable {K : Type} [DecidableEq K] [Fintype K] [Fintype C]

/-- Keys of the actual resources seen by a cycle after the corrected merges. -/
def options (raw : C → Finset (K × Bool)) (c : C) :=
  (raw c).image (key (merge raw))

/-- The executable output on a corrected instance is total on all requesting
cycles and never reuses a key. Each returned key has a physical incidence. -/
theorem corrected (cs : List C) (rs : List (K × Bool)) (dc : cs.Nodup) (dr : rs.Nodup)
    (hc : ∀ c, c ∈ cs) (hr : ∀ r, r ∈ rs) (raw : C → Finset (K × Bool))
    (degree : ∀ c, 3 ≤ (raw c).card) (cap : ∀ e, (neighbors raw e).card ≤ 2) :
    let a := (run cs rs hc hr (options raw)).result
    (∀ c, ∃ e ∈ raw c, a c = some (key (merge raw) e)) ∧
    (∀ c d r, a c = some r → a d = some r → c = d) := by
  obtain ⟨f,inj,hit⟩ := representatives raw degree cap
  obtain ⟨uses,distinct⟩ := correct cs rs dc dr hc hr (options raw)
    ⟨f,inj,fun c => mem_image.mpr (hit c)⟩
  refine ⟨?_,distinct⟩
  intro c
  obtain ⟨r,resource,someKey⟩ := uses c
  obtain ⟨e,he,rfl⟩ := mem_image.mp resource
  exact ⟨e,he,someKey⟩

end Corrected

end OrdinaryHallAlgorithm

#print axioms OrdinaryHallAlgorithm.correct
#print axioms OrdinaryHallAlgorithm.work
#print axioms OrdinaryHallAlgorithm.corrected
