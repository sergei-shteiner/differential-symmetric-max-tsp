import OrdinaryRingExtension

/-! A colour may enter and leave the same block through distinct cities.
First order the exterior edges by successively removing a leaf of the
contracted forest. Then use the existing path splicer in reverse order. -/
namespace OrdinaryExteriorPathGlue
open OrdinaryColors OrdinaryTriangleQuotient OrdinaryTwoColors OrdinaryGlobalForests PathSplice
open OrdinaryExchangeRuns (canonical)
open private degree_perm degree_sublist from OrdinaryTriangleQuotient
attribute [local instance 2000] instBEqOfDecidableEq

private def leaf (p : Edge → Edge) (es : List Edge) (e : Edge) : Bool :=
  let qs := es.map p
  decide (degree (p e).1 qs=1 ∨ degree (p e).2 qs=1)

private def order (p : Edge → Edge) : Nat → List Edge → Option (List Edge)
  | _,[] => some []
  | 0,_::_ => none
  | k+1,e::es => do
    let x ← (e::es).find? (leaf p (e::es))
    let tail ← order p k ((e::es).erase x)
    return x::tail

private theorem dropped (p : Edge → Edge) (es : List Edge) (x : Edge) (hx : x∈es)
    (degreeOne : leaf p es x=true) :
    degree (p x).1 ((es.erase x).map p)=0 ∨ degree (p x).2 ((es.erase x).map p)=0 := by
  have pm := (List.perm_cons_erase hx).map p
  have d₁ := degree_perm (p x).1 pm
  have d₂ := degree_perm (p x).2 pm
  simp only [List.map_cons,degree,incidence,if_pos rfl,ite_true] at d₁ d₂
  change decide (degree (p x).1 (es.map p)=1 ∨ degree (p x).2 (es.map p)=1)=true at degreeOne
  rcases of_decide_eq_true degreeOne with a|b
  · rw [a] at d₁; left; omega
  · rw [b] at d₂; right; omega

private theorem order_spec (p : Edge → Edge) (k : Nat) (es ys : List Edge)
    (found : order p k es=some ys) : ys.Perm es ∧ Peel (ys.map p) := by
  induction k generalizing es ys with
  | zero =>
    cases es with
    | nil => cases found; exact ⟨.nil,.nil⟩
    | cons => contradiction
  | succ k ih =>
    cases es with
    | nil => cases found; exact ⟨.nil,.nil⟩
    | cons e es =>
      let all := e::es
      cases q : all.find? (leaf p all) with
      | none => simp [order,←show all=e::es from rfl,q] at found
      | some x =>
        have hx := List.mem_of_find?_eq_some q
        have deg := dropped p all x hx (List.find?_eq_some.mp q).1
        cases s : order p k (all.erase x) with
        | none => simp [order,←show all=e::es from rfl,q,s] at found
        | some zs =>
          obtain rfl : x::zs=ys := by simpa [order,←show all=e::es from rfl,q,s] using found
          obtain ⟨pm,ordered⟩ := ih _ _ s
          refine ⟨(pm.cons x).trans (List.perm_cons_erase hx).symm,.cons ?_ ordered⟩
          simpa only [degree_perm (p x).1 (pm.map p),degree_perm (p x).2 (pm.map p)] using deg

private theorem incident (v : Nat) (es : List Edge) (pos : 0<degree v es) :
    ∃e∈es,e.1=v ∨ e.2=v := by
  induction es with
  | nil => contradiction
  | cons e es ih =>
    by_cases h : e.1=v ∨ e.2=v
    · exact ⟨e,.head _,h⟩
    · obtain ⟨a,b⟩ := not_or.mp h
      obtain ⟨f,hf,hit⟩ := ih (by simpa [degree,incidence,a,b] using pos)
      exact ⟨f,.tail _ hf,hit⟩

private theorem order_leaves (p : Edge → Edge) (k : Nat) (es : List Edge)
    (fuel : es.length≤k) (leaves : ∀xs,xs.Sublist (es.map p) → xs≠[] → ∃v,degree v xs=1) : (order p k es).isSome=true := by
  induction k generalizing es with
  | zero => have empty := List.length_eq_zero.mp (Nat.eq_zero_of_le_zero fuel); subst es; rfl
  | succ k ih =>
    cases es with
    | nil => rfl
    | cons e es =>
      let all := e::es
      have deg1 := leaves (all.map p) (List.Sublist.refl _) (by simp [all])
      obtain ⟨v,hv⟩ := deg1
      obtain ⟨q,hq,hit⟩ := incident v _ (hv ▸ Nat.zero_lt_one)
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hq
      have valid : leaf p all x=true := by
        apply decide_eq_true; exact hit.elim (fun a => .inl (a ▸ hv)) (fun b => .inr (b ▸ hv))
      have has := List.find?_isSome.mpr ⟨x,hx,valid⟩
      cases f : all.find? (leaf p all) with
      | none => simp [f] at has
      | some y =>
        have hy := List.mem_of_find?_eq_some f
        have small := (List.perm_cons_erase hy).length_eq
        have sub := (List.erase_sublist y all).map p
        have lf := fun xs (h : xs.Sublist ((all.erase y).map p)) => leaves xs (h.trans sub)
        have tail := ih (all.erase y) (by change all.length≤k+1 at fuel; simp only [List.length_cons] at small; omega) lf
        cases r : order p k (all.erase y) with
        | none => simp [r] at tail
        | some zs => simp [order,←show all=e::es from rfl,f,r]

private theorem order_complete (p : Edge → Edge) (k : Nat) (es : List Edge)
    (fuel : es.length≤k) (forest : LinearForest (es.map p)) : (order p k es).isSome=true :=
  order_leaves p k es fuel forest.leaf

/-- Every physical port city is used once per colour. Repeated block
identifiers are allowed, for example at the two ends of a block path. -/
def Local (owner : Nat → Nat) (f : Forest) (es : List Edge) :=
  (∀d∈classEdges f,owner d.1=owner d.2) ∧ (∀e∈es,owner e.1≠owner e.2) ∧
  (endpoints es).Nodup ∧ ∀v∈endpoints es,available f v

private def localTest (owner : Nat → Nat) (f : Forest) (es : List Edge) :=
  (classEdges f).all (fun d => decide (owner d.1=owner d.2)) &&
  (es.all (fun e => decide (owner e.1≠owner e.2)) &&
  (decide (endpoints es).Nodup &&
   (endpoints es).all (fun v => f.any (fun p => decide (v=p.first ∨ v=p.last)))))

private theorem local_iff (owner : Nat → Nat) (f : Forest) (es : List Edge) :
    localTest owner f es=true ↔ Local owner f es := by
  simp only [localTest,Local,available,endpoint,Bool.and_eq_true_iff,List.all_eq_true,List.any_eq_true,
    decide_eq_true_eq]

instance (owner : Nat → Nat) (f : Forest) (es : List Edge) : Decidable (Local owner f es) :=
  decidable_of_iff (localTest owner f es=true) (local_iff ..)

def run? (owner : Nat → Nat) (f : Forest) (es : List Edge) : Option Forest :=
  if Local owner f es then (order (project owner) es.length es).map (liftForest f) else none

/-- This identity holds on every successful run, with full multiplicity. -/
theorem correct (owner : Nat → Nat) (f : Forest) (es : List Edge) (out : Forest)
    (found : run? owner f es=some out) :
    (cities out).Perm (cities f) ∧ (classEdges out).Perm (es.map canonical ++ classEdges f) := by
  unfold run? at found
  split at found
  · rename_i ready
    obtain ⟨inside,cross,distinct,free⟩ := ready
    obtain ⟨ys,ok,rfl⟩ := Option.map_eq_some'.mp found
    obtain ⟨pm,arr⟩ := order_spec _ _ _ _ ok
    have ports := pm.flatMap_right (fun e => [e.1,e.2])
    have joined := lift_forest owner f ys inside (fun e he => cross e (pm.mem_iff.mp he))
      (ports.nodup_iff.mpr distinct) (fun v hv => free v (ports.mem_iff.mp hv)) arr
    exact ⟨joined.1,joined.2.1.trans ((pm.map canonical).append_right _)⟩
  · cases found

/-- No leaf order is supplied by the caller. A linear forest on the
contracted blocks and available distinct port cities suffice. -/
theorem succeeds (owner : Nat → Nat) (f : Forest) (es : List Edge)
    (ready : Local owner f es) (shape : LinearForest (es.map (project owner))) :
    (run? owner f es).isSome=true := by
  have live := order_complete (project owner) es.length es (le_refl _) shape
  simpa only [run?,if_pos ready,Option.isSome_map'] using live

/-- Use the local paths themselves to identify blocks. This specialization
allows the caller to state the port condition independently on each edge. -/
theorem succeeds_on_paths (f : Forest) (es : List Edge) (nd : (cities f).Nodup)
    (distinct : (endpoints es).Nodup)
    (ports : ∀e∈es,available f e.1 ∧ available f e.2 ∧ pathId f e.1≠pathId f e.2)
    (shape : LinearForest (es.map (project (pathId f)))) :
    (run? (pathId f) f es).isSome=true := by
  let facts := absorbable_of_local nd distinct ports
  exact succeeds _ _ _ ⟨facts.internal,facts.crossing,distinct,facts.free⟩ shape

/-- An interior edge comes first in the supplied order along a four-block
chain. It would fail the earlier test that accepts a given leaf order. -/
theorem interior_first :
    let f : Forest := [.chain 0 [] 1,.chain 2 [] 3,.chain 4 [] 5,.chain 6 [] 7]
    let es : List Edge := [(3,4),(1,2),(5,6)]
    OrdinaryRingExtension.peeled (es.map (project (·/2)))=false ∧ (run? (·/2) f es).isSome=true := by
  decide

/-- The through colour of the 18-city example is constructed directly
from its three local paths, entering the middle block at 2 and leaving at 3. -/
theorem eighteen :
    let f : Forest := [.chain 11 [10,9,8,7] 6,.chain 2 [1,0,5,4] 3,.chain 14 [15,16,17,12] 13]
    let es : List Edge := [(2,6),(3,14)]
    ∃out,run? (·/6) f es=some out ∧ out.length=1 ∧
      (cities out).Perm (List.range 18) ∧ (classEdges out).Perm (es++classEdges f) := by
  dsimp only
  let f : Forest := [.chain 11 [10,9,8,7] 6,.chain 2 [1,0,5,4] 3,.chain 14 [15,16,17,12] 13]
  let es : List Edge := [(2,6),(3,14)]
  let choice := run? (·/6) f es
  have present : choice.isSome=true := by decide
  have result : choice=some (choice.getD []) := by cases e : choice <;> simp_all
  exact ⟨choice.getD [],result,by decide,by decide,by decide⟩

end OrdinaryExteriorPathGlue
#print axioms OrdinaryExteriorPathGlue.correct
#print axioms OrdinaryExteriorPathGlue.succeeds
#print axioms OrdinaryExteriorPathGlue.succeeds_on_paths
#print axioms OrdinaryExteriorPathGlue.interior_first
#print axioms OrdinaryExteriorPathGlue.eighteen
