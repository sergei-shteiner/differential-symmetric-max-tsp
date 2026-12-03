import OrdinaryFiveSimpleSource
import OrdinaryCutDensity

/-! Cut arithmetic on physical edge bags. Parallel copies count separately. -/
namespace OrdinarySourceForestDensity
open OrdinaryColors OrdinaryCutDensity OrdinaryInitialOptimization OrdinaryInitialPipeline OrdinaryFactor Finset

def labels {n} (U : Finset (Fin n)) := U.image Fin.val

def boundary (S : Finset Nat) (es : List Edge) :=
  (es.filter (fun e => decide (¬(e.1∈S ↔ e.2∈S)))).length

theorem closed {S : Finset Nat} {es : List Edge} (zero : boundary S es=0) :
    ∀ e∈es,(e.1∈S ↔ e.2∈S) := by
  have empty := List.length_eq_zero.mp zero
  intro e he
  by_contra no
  have hit : e∈es.filter (fun x => decide (¬(x.1∈S ↔ x.2∈S))) :=
    List.mem_filter.mpr ⟨he,decide_eq_true no⟩
  rw [empty] at hit
  contradiction

theorem handshake (S : Finset Nat) (es : List Edge) :
    ∑ v∈S, (endpoints es).count v = 2*inner S es + boundary S es := by
  induction es with
  | nil => simp [endpoints,inner,boundary]
  | cons e es ih =>
    have inc (v : Nat) : (endpoints (e::es)).count v =
        (endpoints es).count v + (if e.1=v then 1 else 0) + (if e.2=v then 1 else 0) := by
      simp only [endpoints,List.flatMap_cons,List.cons_append,List.nil_append,List.count_cons,beq_iff_eq]
      omega
    simp only [inc,Finset.sum_add_distrib,ih,Finset.sum_ite_eq]
    by_cases a : e.1∈S <;> by_cases b : e.2∈S <;> simp [inner,boundary,List.filter_cons,a,b] <;> omega

theorem handshake_fin {n} (U : Finset (Fin n)) (es : List Edge) :
    ∑ v∈U, (endpoints es).count v.val = 2*inner (labels U) es + boundary (labels U) es := by
  rw [←handshake,labels,Finset.sum_image]
  exact fun _ _ _ _ h => Fin.ext h

theorem hand_first {n k} (U : Finset (Fin n)) (f : First n k) :
    let S := labels U; let es := edgeList (chosen f)
    2*inner S es + boundary S es = k*U.card := by
  dsimp only
  rw [←handshake_fin]
  have atCity (v : Fin n) : (endpoints (edgeList (chosen f))).count v.val=k := by
    rw [selected_degree _ (projection f),List.count_eq_one_of_mem (List.nodup_range n) (List.mem_range.mpr v.isLt),Nat.mul_one]
  simp [atCity,Nat.mul_comm]

theorem simple_of_strict (es : List Edge) (nd : es.Nodup) (lt : ∀ e∈es, e.1<e.2) : Simple es := by
  constructor
  · apply List.nodup_flatMap.mpr
    constructor
    · intro e he
      have ne : e≠e.swap := by
        intro eq
        exact (lt e he).ne (congrArg Prod.fst eq)
      simpa using ne
    · apply nd.imp_of_mem
      intro e f he hf diff
      apply List.disjoint_left.mpr
      intro a ha hb
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at ha hb
      rcases ha with h|h <;> rcases hb with k|k
      · exact diff (h.symm.trans k)
      · have eq : e=f.swap := h.symm.trans k
        exact (lt e he).asymm (by rw [eq]; exact lt f hf)
      · have eq : f=e.swap := k.symm.trans h
        exact (lt f hf).asymm (by rw [eq]; exact lt e he)
      · exact diff (by simpa using congrArg Prod.swap (h.symm.trans k))
  · intro e h; exact (lt e h).ne

theorem tiny {n} (U : Finset (Fin n)) (es : List Edge) (ne : 0<U.card) (sm : U.card≤2)
    (nd : es.Nodup) (lt : ∀ e∈es,e.1<e.2) : inner (labels U) es ≤ U.card-1 := by
  have h := simple_bound (labels U) es (simple_of_strict es nd lt)
  have size : (labels U).card=U.card := Finset.card_image_of_injective _ Fin.val_injective
  rw [size] at h
  rcases (show U.card=1 ∨ U.card=2 by omega) with eq|eq <;> rw [eq] at h ⊢ <;> omega

/-- Only one small exceptional case can survive the boundary arithmetic:
a closed triangle with one matching edge or a closed square with two. -/
theorem density (u c m r dc dm : Nat)
    (cover : 2*c+dc=2*u) (matching : 2*m+dm=u) (rounded : 2*r≤2*u+dc)
    (small : u≤2 → 2*c+2*m+r≤5*(u-1))
    (kite : dc=0 → ((u=3 ∧ m=1) ∨ (u=4 ∧ m=2)) → r<u) :
    2*c+2*m+r≤5*(u-1) := by
  by_cases sm : u≤2
  · exact small sm
  by_cases crit : dc=0 ∧ ((u=3 ∧ m=1) ∨ (u=4 ∧ m=2))
  · have := kite crit.1 crit.2; omega
  · omega

end OrdinarySourceForestDensity
#print axioms OrdinarySourceForestDensity.handshake_fin
#print axioms OrdinarySourceForestDensity.tiny
#print axioms OrdinarySourceForestDensity.density
