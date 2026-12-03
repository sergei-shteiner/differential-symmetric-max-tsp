import OrdinaryRainbowCut
import Mathlib.Algebra.BigOperators.Group.Finset

/-! Initial bicoloring of the triangle quotient. Process each link once,
merging the components and flipping one component's sides when needed.
A redundant link produces a nonempty Eulerian subset of edge IDs. All trace
lists used to prove existence of that subset are proof data; the executable
state stores the component labels and colors only. -/
namespace OrdinaryRainbowComponents
open OrdinaryRainbowCut Finset
open scoped BigOperators
variable {C E : Type*} [DecidableEq C] [DecidableEq E] (G : Network C E)

private def tick (u v : C) : Nat := if u=v then 1 else 0
def incidence (i : C) (e : E) := tick (G.left e) i + tick (G.right e) i
omit [DecidableEq E] in
theorem incidence_eq (i : C) (e : E) : incidence G i e =
    (if G.left e=i then 1 else 0) + (if G.right e=i then 1 else 0) := rfl
def degree (i : C) (X : Finset E) := ∑ e∈X, incidence G i e
def Eulerian (es : List E) : Prop :=
  ∃ X : Finset E, X.Nonempty ∧ (∀ e∈X, e∈es) ∧ ∀ i, degree G i X % 2 = 0

def oddSet : List E → Finset E
  | [] => ∅
  | e::es => let t := oddSet es; if e∈t then t.erase e else insert e t

private theorem odd_mem {es : List E} {e : E} (h : e∈oddSet es) : e∈es := by
  induction es with
  | nil => simp [oddSet] at h
  | cons k ks ih =>
    simp only [oddSet] at h
    split at h
    · exact List.mem_cons_of_mem _ (ih (Finset.mem_of_mem_erase h))
    · rcases Finset.mem_insert.mp h with rfl|hs
      · simp
      · exact List.mem_cons_of_mem _ (ih hs)

private def load (i : C) : List E → Nat
  | [] => 0
  | e::es => incidence G i e + load i es

omit [DecidableEq E] in
private theorem load_append (i : C) (a b : List E) : load G i (a++b) = load G i a + load G i b := by
  induction a with
  | nil => simp [load]
  | cons e es ih => change incidence G i e + load G i (es++b) = _; rw [ih]; simp [load,Nat.add_assoc]

private theorem odd_degree (i : C) (es : List E) : degree G i (oddSet es) % 2 = load G i es % 2 := by
  induction es with
  | nil => simp [degree,oddSet,load]
  | cons e es ih =>
    simp only [oddSet,load]
    split
    · rename_i h
      have total := Finset.sum_erase_add (s:=oddSet es) (f:=incidence G i) h
      unfold degree at ih ⊢
      omega
    · rename_i h
      unfold degree at ih ⊢
      rw [Finset.sum_insert h]
      omega

private def Trace (es : List E) (a b : C) : Prop :=
  ∃ path : List E, (∀ e∈path, e∈es) ∧ ∀ i, load G i path % 2 = (tick a i + tick b i) % 2

omit [DecidableEq E] in
private theorem tracesymm {es : List E} {a b : C} (h : Trace G es a b) : Trace G es b a := by
  obtain ⟨p,hp,c⟩ := h; exact ⟨p,hp,fun i => (c i).trans (by rw [Nat.add_comm])⟩

omit [DecidableEq E] in
private theorem join_trace {es : List E} {a b c : C} (left : Trace G es a b) (right : Trace G es b c) :
    Trace G es a c := by
  obtain ⟨x,hx,cx⟩ := left; obtain ⟨y,hy,cy⟩ := right
  refine ⟨x++y,fun e he => (List.mem_append.mp he).elim (hx e) (hy e),?_⟩
  intro i
  have u := cx i; have v := cy i
  rw [load_append]; omega

omit [DecidableEq E] in
private theorem weaken {es : List E} {a b : C} (e : E) (h : Trace G es a b) : Trace G (e::es) a b := by
  obtain ⟨p,m,s⟩ := h; exact ⟨p,fun _ h => List.mem_cons_of_mem _ (m _ h),s⟩

omit [DecidableEq E] in
private theorem edge_trace (e : E) (es : List E) : Trace G (e::es) (G.left e) (G.right e) := by
  exact ⟨[e],by simp,fun _ => by simp [load,incidence]⟩

private theorem closed {es : List E} (e : E) (fresh : e∉es) (p : Trace G es (G.left e) (G.right e)) :
    Eulerian G (e::es) := by
  obtain ⟨path,mem,parity⟩ := p
  let X := oddSet (e::path)
  have no : e ∉ oddSet path := fun h => fresh (mem e (odd_mem h))
  refine ⟨X,⟨e,by simp [X,oddSet,no]⟩,?_,?_⟩
  · intro j hj
    rcases List.mem_cons.mp (odd_mem hj) with rfl|x
    · simp
    · exact List.mem_cons_of_mem _ (mem _ x)
  · intro i
    rw [odd_degree]; simp only [load,incidence]
    have := parity i; omega

structure State (C : Type*) where
  root : C → C
  side : C → Bool

/-- Look up a city's old component once; update a single component label and
possibly invert its side. Endpoint labels and the required flip are computed
once when constructing the new state. -/
def merge (e : E) (t : State C) : State C :=
  let a := t.root (G.left e)
  let b := t.root (G.right e)
  let reverse := t.side (G.left e) == t.side (G.right e)
  if a=b then t else
    ⟨fun i => let prev := t.root i; if prev=a then b else prev,
     fun i => if reverse && decide (t.root i=a) then !(t.side i) else t.side i⟩

def paint : List E → State C
  | [] => ⟨id,fun _ => false⟩
  | e::es => merge G e (paint es)

private structure Invariant (es : List E) (s : State C) : Prop where
  traced : ∀ i, Trace G es i (s.root i)
  grouped : ∀ e∈es, s.root (G.left e) = s.root (G.right e)
  proper : ∀ e∈es, s.side (G.left e) ≠ s.side (G.right e)

/-- If a merge finds coincident old labels, the new link, plus the old
component traces between its ends, yields a nonempty even subset. -/
private theorem sound (es : List E) (unique : es.Nodup) : Invariant G es (paint G es) ∨ Eulerian G es := by
  induction es with
  | nil =>
    left; refine ⟨?_,by simp,by simp⟩
    intro i; exact ⟨[],by simp,fun q => by change 0 = (tick i q + tick i q)%2; omega⟩
  | cons e es ih =>
    obtain ⟨fresh,nd⟩ := List.nodup_cons.mp unique
    rcases ih nd with old|bad
    · let t := paint G es
      change Invariant G es t at old
      let l := G.left e
      let r := G.right e
      by_cases eq : t.root l=t.root r
      · right
        apply closed G e fresh
        have h := old.traced l
        rw [eq] at h
        exact join_trace G h (tracesymm G (old.traced r))
      · left
        change Invariant G (e::es) (merge G e t)
        have eq' : t.root (G.left e) ≠ t.root (G.right e) := eq
        constructor
        · intro i
          by_cases belongs : t.root i=t.root l
          · have trace := old.traced i
            rw [belongs] at trace
            have head := join_trace G trace (tracesymm G (old.traced l))
            have line := join_trace G (weaken G e head) (edge_trace G e es)
            have finish := join_trace G line (weaken G e (old.traced r))
            simpa [merge,eq',l,r,belongs] using finish
          · simpa [merge,eq',l,belongs] using weaken G e (old.traced i)
        · intro j hj
          rcases List.mem_cons.mp hj with rfl|hm
          · simp [merge,eq',Ne.symm eq']
          · simp only [merge,eq',↓reduceIte]; rw [old.grouped j hm]
        · intro j hj
          rcases List.mem_cons.mp hj with rfl|hm
          · cases x : t.side (G.left j) <;> cases y : t.side (G.right j) <;>
              simp [merge,eq',Ne.symm eq',x,y]
          · have same := old.grouped j hm
            have ne := old.proper j hm
            simp only [merge,eq',↓reduceIte,same]
            split <;> simp_all
    · obtain ⟨X,nonempty,mem,even⟩ := bad
      exact Or.inr ⟨X,nonempty,fun _ h => List.mem_cons_of_mem _ (mem _ h),even⟩

theorem proper_or_eulerian (es : List E) (unique : es.Nodup) :
    (∀ e∈es, (paint G es).side (G.left e) ≠ (paint G es).side (G.right e)) ∨ Eulerian G es :=
  (sound G es unique).imp (·.proper) id

end OrdinaryRainbowComponents
#print axioms OrdinaryRainbowComponents.proper_or_eulerian
