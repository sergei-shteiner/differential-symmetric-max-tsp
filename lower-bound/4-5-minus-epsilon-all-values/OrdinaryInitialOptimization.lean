import OrdinaryColors
import OrdinaryFactor

/-! Extract cycle listings from a selected undirected two-factor.
Each iteration follows unused incident edges until stuck. The degree parity
identity proves that the trail closes. The output preserves every edge; in a
simple two-factor each vertex occurs once and each resulting cycle has at
least three vertices. -/
namespace OrdinaryInitialOptimization
open OrdinaryColors

attribute [local instance 2000] instBEqOfDecidableEq

private def mark (x y : Nat) : Nat := if x = y then 1 else 0
private def degree (es : List Edge) (x : Nat) := (endpoints es).count x
private theorem dnil (x : Nat) : degree [] x = 0 := rfl
private theorem dcons (e : Edge) (es : List Edge) (x : Nat) :
    degree (e::es) x = mark e.1 x + mark e.2 x + degree es x := by
  simp [degree,endpoints,List.count_cons,mark,Nat.add_comm,Nat.add_left_comm,Nat.add_assoc]
private theorem dperm {es fs : List Edge} (h : es.Perm fs) (x : Nat) :
    degree es x = degree fs x := (h.flatMap_right _).count_eq x
private theorem dappend (es fs : List Edge) (x : Nat) :
    degree (es++fs) x = degree es x + degree fs x := by
  simp [degree,endpoints]
private theorem dedge (a b x : Nat) (es : List Edge) :
    degree (edge a b::es) x = mark a x + mark b x + degree es x := by
  rw [dcons]
  rcases Nat.le_total a b with h|h
  · simp [edge,Nat.min_eq_left h,Nat.max_eq_right h]
  · simp [edge,Nat.min_eq_right h,Nat.max_eq_left h,Nat.add_comm]

/-- An open trail records the departure vertex of each traversed edge. -/
private inductive Trail : Nat → List Nat → Nat → List Edge → Prop
  | stop (v) : Trail v [] v []
  | step {a b ps z used} : Trail b ps z used →
      Trail a (a::ps) z (edge a b::used)

private theorem Trail.balance {a ps z used} (h : Trail a ps z used) (x : Nat) :
    degree used x + mark a x = 2*ps.count x + mark z x := by
  induction h with
  | stop => simp [dnil]
  | @step a b ps z used _ ih =>
    rw [dedge,List.count_cons]
    simp only [cond_eq_if,beq_iff_eq]
    change _ = 2 * (ps.count x + mark a x) + _
    omega

private theorem Trail.asWalk {a ps z used} (h : Trail a ps z used) (start : Nat) :
    walkEdges start ps z = edge start a :: used := by
  induction h generalizing start with
  | stop => rfl
  | step _ ih => simp only [walkEdges,ih]

private def incident (a : Nat) (e : Edge) : Bool := e.1 == a || e.2 == a
private def other (a : Nat) (e : Edge) : Nat := if e.1 = a then e.2 else e.1
private abbrev SortedEnds (es : List Edge) := ∀ e ∈ es, e.1 ≤ e.2

private theorem nextEdge {a : Nat} {e : Edge} (h : incident a e) (ord : e.1 ≤ e.2) :
    edge a (other a e) = e := by
  obtain ⟨u,v⟩ := e
  simp only [incident,Bool.or_eq_true,beq_iff_eq] at h
  rcases h with ha|ha
  · subst a; simp [other,edge,Nat.min_eq_left ord,Nat.max_eq_right ord]
  · subst a; by_cases eq : u=v
    · subst v; simp [other,edge]
    · simp [other,edge,eq,Nat.min_eq_right ord,Nat.max_eq_left ord]

private structure WalkResult where
  departures : List Nat
  last : Nat
  rest : List Edge

private def follow : Nat → Nat → List Edge → WalkResult
  | 0, a, es => ⟨[],a,es⟩
  | k+1, a, es =>
    match es.find? (incident a) with
    | none => ⟨[],a,es⟩
    | some e =>
      let r := follow k (other a e) (es.erase e)
      ⟨a :: r.departures, r.last, r.rest⟩

private theorem follow_spec (k a : Nat) (es : List Edge) (cap : es.length ≤ k)
    (ord : SortedEnds es) :
    let r := follow k a es
    (∃ used, Trail a r.departures r.last used ∧ (used ++ r.rest).Perm es) ∧
    degree r.rest r.last = 0 := by
  induction k generalizing es a with
  | zero =>
    have : es=[] := List.length_eq_zero.mp (by omega)
    subst es; exact ⟨⟨[],.stop _,.nil⟩,rfl⟩
  | succ k ih =>
    cases seen : es.find? (incident a) with
    | none =>
      simp only [follow,seen]
      refine ⟨⟨[],.stop _,List.Perm.refl _⟩,?_⟩
      have disj := List.find?_eq_none.mp seen
      clear seen cap ord ih
      induction es with
      | nil => rfl
      | cons e es tail =>
        have head := disj e (by simp)
        simp only [incident,Bool.or_eq_true,beq_iff_eq,not_or] at head
        rw [dcons,tail (by aesop)]
        simp [mark,head.1,head.2]
    | some e =>
      have mem := List.mem_of_find?_eq_some seen
      have eq := nextEdge (List.find?_eq_some.mp seen).1 (ord e mem)
      have splitEdge : es.Perm (e::es.erase e) := List.perm_cons_erase mem
      have small := splitEdge.length_eq
      simp only [List.length_cons] at small
      obtain ⟨⟨used,trail,perm⟩,stuck⟩ := ih (other a e) (es.erase e) (by omega)
        (fun f hf => ord f (splitEdge.mem_iff.mpr (.tail _ hf)))
      simp only [follow,seen]
      refine ⟨⟨_,.step trail,?_⟩,stuck⟩
      rw [List.cons_append,eq]
      exact (perm.cons e).trans splitEdge.symm

/-- At most one new cycle per edge. Within a cycle, each successful step
removes its selected edge before looking up the next incident edge. -/
private def circuitsFuel : Nat → List Edge → List (List Nat)
  | 0,_ => []
  | _+1,[] => []
  | k+1,e::es =>
    let r := follow es.length e.2 es
    (e.1::r.departures) :: circuitsFuel k r.rest

def circuits (es : List Edge) : List (List Nat) := circuitsFuel es.length es

private theorem decompose (k : Nat) (es : List Edge) (cap : es.length ≤ k)
    (ord : SortedEnds es) (even : ∀ x, degree es x % 2 = 0) :
    ((circuitsFuel k es).flatMap circuit).Perm es ∧ ∀ s ∈ circuitsFuel k es, s ≠ [] := by
  induction k generalizing es with
  | zero =>
    have : es=[] := List.length_eq_zero.mp (by omega)
    subst es; simp [circuitsFuel]
  | succ k ih =>
    cases es with
    | nil => simp [circuitsFuel]
    | cons e es =>
      let r := follow es.length e.2 es
      obtain ⟨⟨used,trail,perm⟩,stuck⟩ := follow_spec es.length e.2 es (by omega)
        (fun f hf => ord f (by simp [hf]))
      change Trail e.2 r.departures r.last used at trail
      change (used ++ r.rest).Perm es at perm
      change degree r.rest r.last = 0 at stuck
      have eq : edge e.1 e.2 = e := by
        have h := ord e (by simp)
        simp [edge,Nat.min_eq_left h,Nat.max_eq_right h]
      have path : Trail e.1 (e.1 :: r.departures) r.last (e::used) := by
        simpa [eq] using (Trail.step (a:=e.1) trail)
      have perm' := perm.cons e
      have balance (x : Nat) := path.balance x
      have all (x : Nat) : degree (e::es) x = degree (e::used) x + degree r.rest x := by
        rw [←dappend]; exact (dperm perm' x).symm
      have closed : r.last = e.1 := by
        by_contra h
        have hb := balance r.last
        have he := even r.last
        simp only [mark,if_neg (Ne.symm h),if_pos rfl] at hb
        rw [all,stuck,Nat.add_zero] at he
        rw [Nat.add_zero] at hb
        rw [hb] at he
        simp at he
        omega
      have restEven (x : Nat) : degree r.rest x % 2 = 0 := by
        have hb := balance x
        rw [closed] at hb
        have he := even x
        rw [all] at he
        omega
      have len := perm.length_eq
      simp only [List.length_append] at len
      obtain ⟨tail,ne⟩ := ih r.rest (by simp at cap; omega)
        (fun f hf => ord f (.tail _ (perm.mem_iff.mp (List.mem_append_right _ hf)))) restEven
      have walk : circuit (e.1 :: r.departures) = e :: used := by
        change walkEdges _ _ _ = _
        rw [←closed]; simpa [closed,eq] using trail.asWalk e.1
      change (((circuit (e.1::r.departures)) ++ _).Perm _) ∧ _
      constructor
      · rw [walk]; exact ((List.Perm.refl _).append tail).trans perm'
      · intro s hs
        change s ∈ (e.1::r.departures)::circuitsFuel k r.rest at hs
        rcases List.mem_cons.mp hs with rfl|hs
        · simp
        · exact ne s hs

private theorem walked (a : Nat) (xs : List Nat) (z : Nat) :
    Trail a (a::xs) z (walkEdges a xs z) := by
  induction xs generalizing a with
  | nil => exact .step (.stop z)
  | cons b xs ih => exact .step (ih b)

private theorem cycle_degree (s : List Nat) (x : Nat) :
    degree (circuit s) x = 2*s.count x := by
  cases s with
  | nil => simp [circuit,dnil]
  | cons a xs =>
    have h := (walked a xs a).balance x
    exact Nat.add_right_cancel h

private theorem covers_degree (cs : List (List Nat)) (x : Nat) :
    degree (cs.flatMap circuit) x = 2*cs.flatten.count x := by
  induction cs with
  | nil => rfl
  | cons s cs ih =>
    simp only [List.flatMap_cons,dappend,cycle_degree,ih,List.flatten_cons,List.count_append]
    omega

theorem cover_incidence (cs : List (List Nat)) (x : Nat) :
    (endpoints (cs.flatMap circuit)).count x = 2*cs.flatten.count x :=
  covers_degree cs x

/-- Decompose the edge list of a simple two-factor on the supplied cities.
The incidence-count hypothesis also excludes edges outside the city list.
Both equalities are multiset equalities, so weights and multiplicities survive
the conversion without imposing an orientation or an order on components. -/
theorem circuits_spec (es : List Edge) (vs : List Nat)
    (strict : ∀ e ∈ es, e.1 < e.2) (unique : es.Nodup)
    (deg : ∀ x, (endpoints es).count x = 2*vs.count x) :
    ((circuits es).flatMap circuit).Perm es ∧ (circuits es).flatten.Perm vs ∧
      ∀ s ∈ circuits es, 3 ≤ s.length := by
  obtain ⟨perm,ne⟩ := decompose es.length es (by omega)
    (fun e h => (strict e h).le)
    (by intro x; change (endpoints es).count x % 2 = 0; simp [deg])
  change ((circuits es).flatMap circuit).Perm es at perm
  refine ⟨perm,List.perm_iff_count.mpr ?_,?_⟩
  · intro x
    have := (covers_degree (circuits es) x).symm.trans (dperm perm x)
    change _ = (endpoints es).count x at this
    rw [deg] at this
    omega
  · intro s hs
    have nodup : (circuit s).Nodup := by
      exact (List.nodup_flatMap.mp (perm.nodup_iff.mpr unique)).1 s hs
    have ordered : ∀ e ∈ circuit s, e.1 < e.2 := fun e he =>
      strict e (perm.mem_iff.mp (List.mem_flatMap.mpr ⟨s,hs,he⟩))
    cases s with
    | nil => exact False.elim (ne [] hs rfl)
    | cons a xs =>
      cases xs with
      | nil =>
        have bad := ordered (edge a a) (by simp [circuit,walkEdges])
        simp [edge] at bad
      | cons b ys =>
        cases ys with
        | nil =>
          have eq : edge b a = edge a b := by simp [edge,Nat.min_comm,Nat.max_comm]
          simp [circuit,walkEdges,eq] at nodup
        | cons => simp

end OrdinaryInitialOptimization

#print axioms OrdinaryInitialOptimization.circuits_spec
