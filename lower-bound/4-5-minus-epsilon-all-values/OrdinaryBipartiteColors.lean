import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Nodup
import Mathlib.Tactic.FinCases
import Mathlib.Logic.Equiv.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Construct a proper three-edge-coloring of a bipartite multigraph of
maximum degree three. The two sides are tagged, so parallel edges and shared
vertex labels on opposite sides are permitted. -/
namespace OrdinaryBipartiteColors

variable {E V : Type*} [DecidableEq E] [DecidableEq V]
abbrev Color := Fin 3
abbrev Proper (left right : E → V) (es : List E) (c : E → Color) :=
  ∀ a ∈ es, ∀ b ∈ es, a ≠ b → (left a = left b ∨ right a = right b) → c a ≠ c b

section Reach
variable {N : Type*} [DecidableEq N]
attribute [local instance 2000] instBEqOfDecidableEq

private def crossing (S : Finset N) (d : N × N) := decide (d.1 ∈ S ∧ d.2 ∉ S)

/-- Scan for one new reachable endpoint, remove the arc that found it, and
repeat. The fuel equals the initial number of arcs. -/
private def expand : Nat → List (N × N) → Finset N → Finset N
  | 0,_,S => S
  | k+1,ds,S =>
    match ds.find? (crossing S) with
    | none => S
    | some d => expand k (ds.erase d) (insert d.2 S)

/-- The scan charge allows one full arc-list pass for an unsuccessful search.
A successful search also pays for one full pass for erasure. -/
private def expandAudit : Nat → List (N × N) → Finset N → Finset N × Nat
  | 0,_,S => (S,0)
  | k+1,ds,S =>
    match ds.find? (crossing S) with
    | none => (S,ds.length)
    | some d =>
      let q := expandAudit k (ds.erase d) (insert d.2 S)
      (q.1,q.2 + 2*ds.length)

private theorem expandAudit_spec (k : Nat) (ds : List (N × N)) (S : Finset N) :
    (expandAudit k ds S).1 = expand k ds S ∧ (expandAudit k ds S).2 ≤ 2*k*ds.length := by
  induction k generalizing ds S with
  | zero => simp [expandAudit,expand]
  | succ k ih =>
    cases seen : ds.find? (crossing S) with
    | none =>
      simpa [expandAudit,expand,seen,Nat.mul_succ,Nat.add_mul] using
        (show ds.length ≤ 2*k*ds.length + 2*ds.length by omega)
    | some e =>
      have mem := List.mem_of_find?_eq_some seen
      have splitEdge : ds.Perm (e::ds.erase e) := List.perm_cons_erase mem
      have len := splitEdge.length_eq
      simp only [List.length_cons] at len
      obtain ⟨eq,cap⟩ := ih (ds.erase e) (insert e.2 S)
      simp only [expandAudit,expand,seen,eq,true_and]
      have smaller : (ds.erase e).length ≤ ds.length := by omega
      exact (Nat.add_le_add_right (cap.trans (Nat.mul_le_mul_left _ smaller)) _).trans
        (by simp [Nat.mul_succ,Nat.add_mul])

private theorem expand_spec (k : Nat) (ds : List (N × N)) (S : Finset N) (cap : ds.length ≤ k) :
    let T := expand k ds S
    S ⊆ T ∧ (∀ d ∈ ds, d.1 ∈ T → d.2 ∈ T) ∧
      ∀ z ∈ T, z ∈ S ∨ ∃ d ∈ ds, d.1 ∈ T ∧ d.2 = z := by
  induction k generalizing ds S with
  | zero =>
    have : ds=[] := List.length_eq_zero.mp (by omega)
    subst ds; simp [expand]
  | succ k ih =>
    cases seen : ds.find? (crossing S) with
    | none =>
      simp only [expand,seen]
      refine ⟨fun _ h => h,?_,fun _ h => .inl h⟩
      intro d hd h
      by_contra outside
      exact List.find?_eq_none.mp seen d hd (by simp [crossing,h,outside])
    | some d =>
      have hd := List.mem_of_find?_eq_some seen
      have cut : d.1 ∈ S ∧ d.2 ∉ S := of_decide_eq_true (List.find?_eq_some.mp seen).1
      have eq : ds.Perm (d :: ds.erase d) := List.perm_cons_erase hd
      have len := eq.length_eq
      simp only [List.length_cons] at len
      obtain ⟨inc,closed,prev⟩ := ih (ds.erase d) (insert d.2 S) (by omega)
      simp only [expand,seen]
      refine ⟨fun _ h => inc (Finset.mem_insert_of_mem h),?_,?_⟩
      · intro a ha h
        obtain rfl|hin := List.mem_cons.mp (eq.mem_iff.mp ha)
        · exact inc (Finset.mem_insert_self ..)
        · exact closed _ hin h
      · intro z hz
        obtain start|⟨a,ha,h₁,h₂⟩ := prev z hz
        · rcases Finset.mem_insert.mp start with h|h
          · exact .inr ⟨d,hd,inc (Finset.mem_insert_of_mem cut.1),h.symm⟩
          · exact .inl h
        · exact .inr ⟨a,eq.mem_iff.mpr (.tail _ ha),h₁,h₂⟩
end Reach

/-- Each of the two colors is oriented in just one direction. -/
private def arc (left right : E → V) (c : E → Color) (a b : Color) (e : E) :
    Option ((V ⊕ V) × (V ⊕ V)) :=
  if c e = b then some (.inl (left e),.inr (right e))
  else if c e = a then some (.inr (right e),.inl (left e))
  else none

private def reachable (left right : E → V) (es : List E) (c : E → Color)
    (a b : Color) (u : V) :=
  let ds := es.filterMap (arc left right c a b)
  expand ds.length ds {Sum.inl u}

private def freeColor (endpt : E → V) (v : V) (es : List E) (c : E → Color) : Color :=
  let used := (es.filter (fun e => endpt e == v)).map c
  (([0,1,2] : List Color).find? (fun k => decide (k ∉ used))).getD 0

omit [DecidableEq E] in
private theorem free_spec (endpt : E → V) (v : V) (es : List E) (c : E → Color)
    (small : (es.filter (fun e => endpt e == v)).length ≤ 2) :
    ∀ e ∈ es, endpt e = v → c e ≠ freeColor endpt v es c := by
  let used := (es.filter (fun e => endpt e == v)).map c
  have omitted : ∃ t : Color, t ∉ used := by
    by_contra! h
    have eq : used.toFinset = Finset.univ := Finset.eq_univ_of_forall (fun t => List.mem_toFinset.mpr (h t))
    have cap := List.toFinset_card_le used
    rw [eq,Finset.card_univ,Fintype.card_fin] at cap
    simp [used] at cap
    omega
  obtain ⟨t,ht⟩ := omitted
  have member : t ∈ ([0,1,2] : List Color) := by fin_cases t <;> decide
  unfold freeColor
  change ∀ e ∈ es, endpt e = v → c e ≠ (([0,1,2] : List Color).find? (fun k => decide (k ∉ used))).getD 0
  cases h : ([0,1,2] : List Color).find? (fun k => decide (k ∉ used)) with
  | none => exact False.elim (List.find?_eq_none.mp h t member (decide_eq_true ht))
  | some d =>
    have hd : d ∉ used := of_decide_eq_true (List.find?_eq_some.mp h).1
    intro e he eq bad
    exact hd (List.mem_map.mpr ⟨e,List.mem_filter.mpr ⟨he,by simp [eq]⟩,bad⟩)

/-- Swap the two colors inside the alternating component reached from the
left endpoint. The table is materialized by the insertion algorithm below. -/
private def exchanged (left : E → V) (S : Finset (V ⊕ V)) (a b : Color)
    (c : E → Color) (e : E) : Color :=
  if Sum.inl (left e) ∈ S then Equiv.swap a b (c e) else c e

section Exchange
variable (L R : E → V) (es : List E) (c : E → Color) (a b : Color) (u v : V)

private abbrev arcs := es.filterMap (arc L R c a b)

omit [DecidableEq E] [DecidableEq V] in
private theorem arc_mem (neq : a ≠ b) (p : (V ⊕ V) × (V ⊕ V)) :
    p ∈ arcs L R es c a b ↔
      (∃ e ∈ es, c e = b ∧ p = (.inl (L e),.inr (R e))) ∨
      (∃ e ∈ es, c e = a ∧ p = (.inr (R e),.inl (L e))) := by
  constructor
  · intro h
    obtain ⟨e,he,eq⟩ := List.mem_filterMap.mp h
    unfold arc at eq
    split at eq
    · exact .inl ⟨e,he,by assumption,(Option.some.inj eq).symm⟩
    · split at eq
      · exact .inr ⟨e,he,by assumption,(Option.some.inj eq).symm⟩
      · contradiction
  · rintro (⟨e,he,eq,rfl⟩|⟨e,he,eq,rfl⟩) <;>
      exact List.mem_filterMap.mpr ⟨e,he,by simp [arc,eq,neq]⟩

omit [DecidableEq E] [DecidableEq V] in
private theorem in_unique (neq : a ≠ b) (proper : Proper L R es c)
    (p q : (V ⊕ V) × (V ⊕ V)) (hp : p ∈ arcs L R es c a b) (hq : q ∈ arcs L R es c a b)
    (eq : p.2 = q.2) : p = q := by
  rw [arc_mem L R es c a b neq] at hp hq
  rcases hp with ⟨e,he,col,rfl⟩|⟨e,he,col,rfl⟩ <;>
    rcases hq with ⟨f,hf,tag,rfl⟩|⟨f,hf,tag,rfl⟩ <;> simp only [Sum.inr.injEq,Sum.inl.injEq] at eq
  · have same : e = f := by
      by_contra diff
      exact proper e he f hf diff (.inr eq) (col.trans tag.symm)
    rw [same]
  · contradiction
  · contradiction
  · have same : e = f := by
      by_contra diff
      exact proper e he f hf diff (.inl eq) (col.trans tag.symm)
    rw [same]

omit [DecidableEq E] in
private theorem exchange_spec (neq : a ≠ b) (proper : Proper L R es c)
    (leftFree : ∀ e ∈ es, L e = u → c e ≠ a) (rightFree : ∀ e ∈ es, R e = v → c e ≠ b) :
    let S := reachable L R es c a b u
    let d := exchanged L S a b c
    Proper L R es d ∧ ∀ e ∈ es, L e = u ∨ R e = v → d e ≠ b := by
  let ds := arcs L R es c a b
  let S := reachable L R es c a b u
  obtain ⟨inc,closed,prev⟩ := expand_spec ds.length ds {Sum.inl u} (by omega)
  change _ ⊆ S at inc
  change ∀ p ∈ ds, p.1 ∈ S → p.2 ∈ S at closed
  change ∀ z ∈ S, z ∈ ({Sum.inl u} : Finset _) ∨ ∃ p ∈ ds, p.1 ∈ S ∧ p.2 = z at prev
  have root : Sum.inl u ∈ S := inc (by simp)
  have noRoot (p) (hp : p ∈ ds) : p.2 ≠ Sum.inl u := by
    obtain ⟨e,he,col,rfl⟩|⟨e,he,col,rfl⟩ := (arc_mem L R es c a b neq _).mp hp
    · simp
    · exact fun h => leftFree e he (Sum.inl.inj h) col
  have noGoal (p) (hp : p ∈ ds) : p.2 ≠ Sum.inr v := by
    obtain ⟨e,he,col,rfl⟩|⟨e,he,col,rfl⟩ := (arc_mem L R es c a b neq _).mp hp
    · exact fun h => rightFree e he (Sum.inr.inj h) col
    · simp
  have goalOut : Sum.inr v ∉ S := by
    intro hit
    obtain h|⟨p,hp,_,eq⟩ := prev _ hit
    · simp at h
    · exact noGoal p hp eq
  have across (p) (hp : p ∈ ds) : p.1 ∈ S ↔ p.2 ∈ S := by
    refine ⟨closed p hp,fun h => ?_⟩
    obtain base|⟨q,hq,h₁,h₂⟩ := prev _ h
    · exact False.elim (noRoot p hp (Finset.mem_singleton.mp base))
    · have eq := in_unique L R es c a b neq proper q p hq hp h₂
      exact eq ▸ h₁
  have rightForm (e) (he : e ∈ es) :
      exchanged L S a b c e = if Sum.inr (R e) ∈ S then Equiv.swap a b (c e) else c e := by
    unfold exchanged
    by_cases ca : c e = a
    · have d : (Sum.inr (R e),Sum.inl (L e)) ∈ ds :=
        (arc_mem L R es c a b neq _).mpr (.inr ⟨e,he,ca,rfl⟩)
      simp only [←(across _ d)]
    · by_cases cb : c e = b
      · have d : (Sum.inl (L e),Sum.inr (R e)) ∈ ds :=
          (arc_mem L R es c a b neq _).mpr (.inl ⟨e,he,cb,rfl⟩)
        simp only [(across _ d)]
      · simp [Equiv.swap_apply_of_ne_of_ne ca cb]
  constructor
  · intro e he f hf ne share
    have old := proper e he f hf ne share
    change exchanged L S a b c e ≠ exchanged L S a b c f
    cases share with
    | inl h => unfold exchanged; rw [h]; split <;> simp_all
    | inr h => rw [rightForm e he,rightForm f hf,h]; split <;> simp_all
  · intro e he which
    change exchanged L S a b c e ≠ b
    cases which with
    | inl h =>
      have missing := leftFree e he h
      simp [exchanged,h,root,Equiv.swap_apply_eq_iff,missing]
    | inr h =>
      rw [rightForm e he,h,if_neg goalOut]
      exact rightFree e he h

end Exchange

private def insertColors (L R : E → V) (e : E) (es : List E) (c : E → Color) :
    Color × (E → Color) :=
  let a := freeColor L (L e) es c
  let b := freeColor R (R e) es c
  let S := reachable L R es c a b (L e)
  (b,exchanged L S a b c)

omit [DecidableEq E] in
private theorem insertion (L R : E → V) (e : E) (es : List E) (c : E → Color)
    (proper : Proper L R es c) (smallL : (es.filter (fun f => L f == L e)).length ≤ 2)
    (smallR : (es.filter (fun f => R f == R e)).length ≤ 2) :
    let s := insertColors L R e es c
    Proper L R es s.2 ∧ ∀ f ∈ es, L f = L e ∨ R f = R e → s.2 f ≠ s.1 := by
  let a := freeColor L (L e) es c
  let b := freeColor R (R e) es c
  have lf := free_spec L (L e) es c smallL
  have rf := free_spec R (R e) es c smallR
  by_cases eq : a = b
  · have same (f : E) : (insertColors L R e es c).2 f = c f := by
      change exchanged L _ a b c f = _
      simp [exchanged,eq]
    constructor
    · intro f hf g hg ne share
      simpa only [same] using proper f hf g hg ne share
    · intro f hf share
      rw [same]
      change c f ≠ b
      rcases share with h|h
      · rw [←eq]; exact lf f hf h
      · exact rf f hf h
  · exact exchange_spec L R es c a b (L e) (R e) eq proper lf rf

private def read (t : List (E × Color)) (e : E) := (t.lookup e).getD 0

private theorem read_map (es : List E) (c : E → Color) (e : E) (h : e ∈ es) :
    read (es.map (fun x => (x,c x))) e = c e := by
  induction es with
  | nil => simp at h
  | cons f es ih =>
    by_cases eq : f=e
    · subst f; simp [read]
    · have he := (List.mem_cons.mp h).resolve_left (Ne.symm eq)
      have miss : (e == f) = false := beq_eq_false_iff_ne.mpr (Ne.symm eq)
      simpa [read,List.lookup_cons,miss] using ih he

/-- Each recursive insertion keeps a materialized table of the old edge
colors. Looking up an old color scans that table once. -/
def colorTable (L R : E → V) : List E → List (E × Color)
  | [] => []
  | e::es =>
    let s := insertColors L R e es (read (colorTable L R es))
    (e,s.1)::es.map (fun f => (f,s.2 f))

def color (left right : E → V) (es : List E) : E → Fin 3 := read (colorTable left right es)

/-- A caller that needs many colors can build the table once and look up
each requested edge directly. -/
theorem lookup_colorTable (L R : E → V) (es : List E) (e : E) :
    ((colorTable L R es).lookup e).getD 0 = color L R es e := rfl

theorem colorTable_keys (L R : E → V) (es : List E) :
    (colorTable L R es).map Prod.fst = es := by
  cases es with
  | nil => rfl
  | cons e es => simp [colorTable,List.map_map,Function.comp_def]

private theorem tableStep (L R : E → V) (e : E) (es : List E) :
    let c := color L R es
    let s := insertColors L R e es c
    color L R (e::es) e = s.1 ∧ ∀ f ∈ es, f ≠ e → color L R (e::es) f = s.2 f := by
  constructor
  · simp [color,colorTable,read]
  · intro f hf ne
    change read ((e,_)::es.map (fun x => (x,(insertColors L R e es (color L R es)).2 x))) f = _
    have miss : (f == e) = false := beq_eq_false_iff_ne.mpr ne
    simpa [read,List.lookup_cons,miss] using read_map es _ f hf

/-- Every pair of distinct edges sharing a left or a right endpoint receives
different colors. The IDs need not be uniquely determined by the endpoints. -/
theorem color_spec (left right : E → V) (es : List E) (nd : es.Nodup)
    (leftDegree : ∀ v, (es.filter (fun e => left e == v)).length ≤ 3)
    (rightDegree : ∀ v, (es.filter (fun e => right e == v)).length ≤ 3) :
    Proper left right es (color left right es) := by
  induction es with
  | nil => simp [Proper]
  | cons e es ih =>
    obtain ⟨unused,simple⟩ := List.nodup_cons.mp nd
    have tail (L : E → V) (cap : ∀ v, ((e::es).filter (fun f => L f == v)).length ≤ 3)
        (v : V) : (es.filter (fun f => L f == v)).length ≤ 3 := by
      have h := cap v
      by_cases eq : L e = v <;> simp [eq,List.filter_cons] at h <;> omega
    have room (L : E → V) (cap : ∀ v, ((e::es).filter (fun f => L f == v)).length ≤ 3) :
        (es.filter (fun f => L f == L e)).length ≤ 2 := by
      have h := cap (L e)
      simp [List.filter_cons] at h; omega
    have old := ih simple (tail left leftDegree) (tail right rightDegree)
    obtain ⟨recolored,free⟩ := insertion left right e es _ old (room left leftDegree) (room right rightDegree)
    obtain ⟨head,rest⟩ := tableStep left right e es
    intro f hf g hg ne share
    rcases List.mem_cons.mp hf with rfl|hf <;> rcases List.mem_cons.mp hg with rfl|hg
    · exact False.elim (ne rfl)
    · rw [head,rest g hg (Ne.symm ne)]
      exact Ne.symm (free g hg (share.imp Eq.symm Eq.symm))
    · have ft : f ∈ es := (List.mem_cons.mp hf).resolve_left ne
      rw [head,rest f ft ne]
      exact free f ft share
    · have nf : f ≠ e := fun eq => unused (eq ▸ hf)
      have ng : g ≠ e := fun eq => unused (eq ▸ hg)
      rw [rest f hf nf,rest g hg ng]
      exact recolored f hf g hg ne share

/-- Instrumented construction for auditing table sharing and arc-list scans.
The scan charge counts arc visits; testing membership in the reached set
has a separate cost that depends on its representation. -/
structure BuildProfile (E : Type*) where
  rows : List (E × Color)
  insertions : Nat
  rowsWritten : Nat
  arcVisits : Nat

def profile (L R : E → V) : List E → BuildProfile E
  | [] => ⟨[],0,0,0⟩
  | e::es =>
    let prev := profile L R es
    let c := read prev.rows
    let a := freeColor L (L e) es c
    let b := freeColor R (R e) es c
    let ds := arcs L R es c a b
    let reach := expandAudit ds.length ds {Sum.inl (L e)}
    let recold := exchanged L reach.1 a b c
    ⟨(e,b)::es.map (fun x => (x,recold x)),prev.insertions+1,prev.rowsWritten+es.length+1,
      prev.arcVisits+reach.2⟩

/-- The instrumented version computes the same rows as the actual table.
For m input edges it performs m insertions, materializes m(m+1)/2 entries
and pays for at most 2m³ arc visits across all alternating searches. -/
theorem profile_spec (L R : E → V) (es : List E) :
    let p := profile L R es
    p.rows = colorTable L R es ∧ p.insertions = es.length ∧
    2*p.rowsWritten = es.length*(es.length+1) ∧ p.arcVisits ≤ 2*es.length^3 := by
  induction es with
  | nil => simp [profile,colorTable]
  | cons e es ih =>
    obtain ⟨same,rounds,rows,visits⟩ := ih
    let c := read (profile L R es).rows
    let a := freeColor L (L e) es c
    let b := freeColor R (R e) es c
    let ds := arcs L R es c a b
    obtain ⟨reachSame,charge⟩ := expandAudit_spec ds.length ds {Sum.inl (L e)}
    change (expandAudit ds.length ds {Sum.inl (L e)}).1 = reachable L R es c a b (L e) at reachSame
    have short : ds.length ≤ es.length := List.length_filterMap_le ..
    have cut : (expandAudit ds.length ds {Sum.inl (L e)}).2 ≤ 2*es.length*es.length :=
      charge.trans (Nat.mul_le_mul (Nat.mul_le_mul_left 2 short) short)
    constructor
    · change (e,b)::es.map (fun x => (x, exchanged L (expandAudit ds.length ds {Sum.inl (L e)}).1 a b c x)) = _
      rw [reachSame]
      unfold a b c
      simp only [same,colorTable,insertColors]
    · refine ⟨by simp only [profile,List.length_cons,rounds],?_,?_⟩
      · change 2*((profile L R es).rowsWritten + es.length + 1) = (es.length+1)*(es.length+1+1)
        nlinarith
      · change (profile L R es).arcVisits + (expandAudit ds.length ds {Sum.inl (L e)}).2 ≤
          2*(es.length+1)^3
        exact (Nat.add_le_add visits cut).trans (by nlinarith [Nat.zero_le (es.length^2)])

omit [DecidableEq E] in
private theorem first_two (P : E → V) (v : V) (es : List E) (c : E → Color)
    (room : (es.filter (fun f => P f == v)).length ≤ 1) : freeColor P v es c ≠ 2 := by
  let used := (es.filter (fun f => P f == v)).map c
  have bound : used.length≤1 := by simpa [used] using room
  change ((([0,1,2] : List Color).find? (fun k => decide (k ∉ used))).getD 0) ≠ 2
  cases h : used with
  | nil => decide
  | cons a r => cases r with
    | nil => fin_cases a <;> decide
    | cons b r => simp [h] at bound

/-- On graphs of maximum degree two the same executable algorithm uses only
colors zero and one: at each insertion, either zero or one is free at each end. -/
theorem first_two_colors (L R : E → V) (es : List E)
    (leftDegree : ∀ v, (es.filter (fun e => L e == v)).length ≤ 2)
    (rightDegree : ∀ v, (es.filter (fun e => R e == v)).length ≤ 2) :
    ∀ e∈es, color L R es e ≠ 2 := by
  induction es with
  | nil => simp
  | cons g es ih =>
    have tail (P : E → V) (cap : ∀ v, ((g::es).filter (fun f => P f == v)).length ≤ 2) (v : V) :
        (es.filter (fun f => P f == v)).length≤2 := by
      have h := cap v; by_cases eq : P g=v <;> simp [eq,List.filter_cons] at h <;> omega
    have room (P : E → V) (cap : ∀ v, ((g::es).filter (fun f => P f == v)).length ≤ 2) :
        (es.filter (fun f => P f == P g)).length≤1 := by
      have h := cap (P g); simp [List.filter_cons] at h; omega
    have a := first_two L (L g) es (color L R es) (room L leftDegree)
    have b := first_two R (R g) es (color L R es) (room R rightDegree)
    intro e he
    by_cases eq : e=g
    · subst e; rw [(tableStep L R g es).1]; exact b
    · have h := (List.mem_cons.mp he).resolve_left eq
      have c := ih (tail L leftDegree) (tail R rightDegree) e h
      rw [(tableStep L R g es).2 e h eq]
      unfold insertColors exchanged
      dsimp only
      split
      · intro forbidden
        rw [Equiv.swap_apply_eq_iff,Equiv.swap_apply_of_ne_of_ne (Ne.symm a) (Ne.symm b)] at forbidden
        exact c forbidden
      · exact c

end OrdinaryBipartiteColors
#print axioms OrdinaryBipartiteColors.color_spec
#print axioms OrdinaryBipartiteColors.profile_spec

#print axioms OrdinaryBipartiteColors.first_two_colors
