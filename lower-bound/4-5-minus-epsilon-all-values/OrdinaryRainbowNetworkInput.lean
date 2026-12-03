import OrdinaryRainbowBypass
import OrdinaryRainbowCut
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.Nodup

/-! Read the cycle quotient from the actual lists of cities and matching
edges. Parallel matching edges between the same cycles keep their distinct
IDs, and a matching chord within a cycle contributes twice to its port count. -/
namespace OrdinaryRainbowNetworkInput
open OrdinaryColors
abbrev Row (cs : List (List Nat)) := Fin cs.length
abbrev ID (m : List Edge) := Fin m.length

def containsCity (cs : List (List Nat)) (x : Nat) (i : Row cs) := (cs.get i).contains x
private def search (cs : List (List Nat)) (x : Nat) := (List.finRange cs.length).find? (containsCity cs x)
private theorem found (cs : List (List Nat)) (x : Nat) (present : x∈cs.flatten) :
    (search cs x).isSome = true := by
  obtain ⟨c,hc,hx⟩ := List.mem_flatten.mp present
  obtain ⟨i,eq⟩ := List.mem_iff_get.mp hc
  cases h : search cs x with
  | some v => rfl
  | none =>
    have no := List.find?_eq_none.mp h i (by simp)
    have yes : containsCity cs x i = true := by unfold containsCity; rw [eq]; simpa using hx
    contradiction

def owner (cs : List (List Nat)) (x : Nat) (present : x∈cs.flatten) : Row cs := (search cs x).get (found cs x present)

theorem owner_mem (cs : List (List Nat)) (x : Nat) (present : x∈cs.flatten) : x∈cs.get (owner cs x present) := by
  have h := Option.some_get (found cs x present)
  have := List.find?_some (p:=containsCity cs x) h.symm
  simpa [containsCity,owner] using this

private theorem uniqueRow (cs : List (List Nat)) (ns : cs.flatten.Nodup) {x : Nat}
    {i j : Row cs} (hi : x∈cs.get i) (hj : x∈cs.get j) : i=j := by
  have dis := List.pairwise_iff_get.mp (List.nodup_flatten.mp ns).2
  rcases lt_trichotomy i.val j.val with lt|eq|gt
  · exact False.elim ((dis i j lt) hi hj)
  · exact Fin.ext eq
  · exact False.elim ((dis j i gt) hj hi)

theorem owner_iff (cs : List (List Nat)) (ns : cs.flatten.Nodup) (x : Nat) (hx : x∈cs.flatten) (i : Row cs) :
    owner cs x hx=i ↔ x∈cs.get i :=
  ⟨fun h => h ▸ owner_mem cs x hx,fun h => uniqueRow cs ns (owner_mem cs x hx) h⟩

private theorem endsIn {cs : List (List Nat)} {m : List Edge} (pm : (endpoints m).Perm cs.flatten) (e : ID m) :
    (m.get e).1 ∈ cs.flatten ∧ (m.get e).2 ∈ cs.flatten := by
  constructor <;> apply pm.mem_iff.mp <;> apply List.mem_flatMap.mpr <;>
    exact ⟨m.get e,List.get_mem _ e.val e.isLt,by simp⟩

def left {cs : List (List Nat)} {m : List Edge} (pm : (endpoints m).Perm cs.flatten) (e : ID m) :=
  owner cs (m.get e).1 (endsIn pm e).1
def right {cs : List (List Nat)} {m : List Edge} (pm : (endpoints m).Perm cs.flatten) (e : ID m) :=
  owner cs (m.get e).2 (endsIn pm e).2

def incident {cs : List (List Nat)} {m : List Edge} (pm : (endpoints m).Perm cs.flatten) (i : Row cs) (e : ID m) := decide (left pm e=i ∨ right pm e=i)
def internal {cs : List (List Nat)} {m : List Edge} (pm : (endpoints m).Perm cs.flatten) (i : Row cs) (e : ID m) := decide (left pm e=i ∧ right pm e=i)

theorem visited {cs : List (List Nat)} {m : List Edge} (pm : (endpoints m).Perm cs.flatten)
    (i : Row cs) (e : ID m) (touches : incident pm i e = true) :
    ∃ x ∈ cs.get i, x=(m.get e).1 ∨ x=(m.get e).2 := by
  rcases of_decide_eq_true touches with hi|hi
  · exact ⟨_,hi ▸ owner_mem _ _ (endsIn pm e).1,Or.inl rfl⟩
  · exact ⟨_,hi ▸ owner_mem _ _ (endsIn pm e).2,Or.inr rfl⟩

private theorem ports_on (p : Nat → Bool) (es : List Edge) :
    ((endpoints es).filter p).length = (es.filter (fun e => p e.1 || p e.2)).length +
      (es.filter (fun e => p e.1 && p e.2)).length := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    change (([e.1,e.2] ++ endpoints es).filter p).length = _
    cases a : p e.1 <;> cases b : p e.2 <;> simp [List.filter_append,List.filter_cons,a,b,ih] <;> omega

private theorem addresses (m : List Edge) : (List.finRange m.length).map m.get = m := by
  apply List.ext_getElem <;> simp

private theorem pull_filter {A B : Type} (ls : List A) (f : A → B) (p : B → Bool) :
    ((ls.map f).filter p).length = (ls.filter (fun x => p (f x))).length := by
  induction ls with
  | nil => rfl
  | cons x ls ih => cases h : p (f x) <;> simp [List.filter_cons,h,ih]

/-- The matching quotient counts exactly one port for each actual city in
its cycle. An internal matching edge accounts for an extra incidence. -/
theorem ports_eq {cs : List (List Nat)} {m : List Edge} (ns : cs.flatten.Nodup)
    (pm : (endpoints m).Perm cs.flatten) (i : Row cs) :
    ((List.finRange m.length).filter (incident pm i)).length +
    ((List.finRange m.length).filter (internal pm i)).length = (cs.get i).length := by
  let p := (cs.get i).contains
  have sub (x : Nat) (hx : x∈cs.get i) : x∈cs.flatten := List.mem_flatten.mpr ⟨_,List.get_mem _ i.val i.isLt,hx⟩
  have dn := (List.nodup_flatten.mp ns).1 _ (List.get_mem _ i.val i.isLt)
  have same : (cs.flatten.filter p).Perm (cs.get i) :=
    (List.perm_ext_iff_of_nodup (ns.filter _) dn).mpr (by
      intro x; rw [List.mem_filter]; change (_ ∧ (cs.get i).contains x=true) ↔ _
      exact ⟨fun h => by simpa using h.2,fun h => ⟨sub x h,by simpa using h⟩⟩)
  have all := ((pm.filter p).trans same).length_eq
  rw [ports_on] at all
  let es := List.finRange m.length
  have transfer (f : Edge → Bool) : (m.filter f).length = (es.filter (fun e => f (m.get e))).length := by
    exact (congrArg (fun l : List Edge => (l.filter f).length) (addresses m).symm).trans (pull_filter es m.get f)
  rw [transfer,transfer] at all
  have tag (x : Nat) (hx : x∈cs.flatten) : decide (owner cs x hx = i) = p x := by
    have h := owner_iff cs ns x hx i
    by_cases mem : x∈cs.get i
    · have eq := h.mpr mem; rw [eq,decide_eq_true rfl]; exact (by simpa [p] using mem : p x = true).symm
    · have neq : owner cs x hx ≠ i := fun e => mem (h.mp e)
      simp only [decide_eq_false neq]; symm; simpa [p] using mem
  have le (e : ID m) : decide (left pm e = i) = p (m.get e).1 := tag _ _
  have ri (e : ID m) : decide (right pm e = i) = p (m.get e).2 := tag _ _
  have inc : incident pm i = fun e => p (m.get e).1 || p (m.get e).2 := by funext e; simp [incident,le,ri]
  have both : internal pm i = fun e => p (m.get e).1 && p (m.get e).2 := by funext e; simp [internal,le,ri]
  simpa only [inc,both] using all

/-- The vertex and edge types of this network are positions in the two
input lists. In particular two parallel links have different identifiers. -/
def network {cs : List (List Nat)} {m : List Edge} (pm : (endpoints m).Perm cs.flatten) :
    OrdinaryRainbowCut.Network (Row cs) (ID m) := ⟨left pm,right pm⟩

def frozen (cs : List (List Nat)) (i : Row cs) := decide ((cs.get i).length=3)

def sideWith {cs : List (List Nat)} {m : List Edge} (pm : (endpoints m).Perm cs.flatten) (fixed start : Row cs → Bool) :=
  OrdinaryRainbowCut.balance (network pm) (List.finRange cs.length) (List.finRange m.length) fixed start

def reservedWith {cs : List (List Nat)} {m : List Edge} (pm : (endpoints m).Perm cs.flatten) (fixed start : Row cs → Bool) :=
  OrdinaryRainbowCut.witnesses (network pm) fixed (sideWith pm fixed start) (List.finRange m.length)

def side {cs : List (List Nat)} {m : List Edge} (pm : (endpoints m).Perm cs.flatten) := sideWith pm (frozen cs)
def reserved {cs : List (List Nat)} {m : List Edge} (pm : (endpoints m).Perm cs.flatten) := reservedWith pm (frozen cs)

private theorem extract {cs : List (List Nat)} {m : List Edge} (pm : (endpoints m).Perm cs.flatten)
    (fixed start : Row cs → Bool)
    (small : ∀ i, fixed i=true → 3≤((List.finRange m.length).filter (incident pm i)).length)
    (big : ∀ i, fixed i=false → 5≤OrdinaryRainbowCut.ports (network pm) i (List.finRange m.length))
    (labels : ∀ e : ID m, left pm e≠right pm e → fixed (left pm e)=true → fixed (right pm e)=true →
      start (left pm e)≠start (right pm e)) :
    (∀ i j e, e∈reservedWith pm fixed start i → e∈reservedWith pm fixed start j →
      sideWith pm fixed start i=sideWith pm fixed start j → i=j) ∧
    (∀ i, (reservedWith pm fixed start i).card=3) ∧
    (∀ i e, e∈reservedWith pm fixed start i → (m.get e).1∈cs.get i ∨ (m.get e).2∈cs.get i) := by
  obtain ⟨sizes,hit,different⟩ := OrdinaryRainbowCut.witnesses_spec (network pm)
    (List.finRange cs.length) (List.finRange m.length) (List.nodup_finRange _) fixed start
    (fun i _ h => small i h) (fun i _ h => big i h) (fun e _ h => labels e h)
  refine ⟨fun i j e hi hj eq => by by_contra ne; exact different i j e ne hi hj eq,
    fun i => sizes i (by simp),?_⟩
  intro i e he
  have h : incident pm i e=true := (hit i e he).2
  rcases of_decide_eq_true h with l|r
  · exact Or.inl (l ▸ owner_mem _ _ (endsIn pm e).1)
  · exact Or.inr (r ▸ owner_mem _ _ (endsIn pm e).2)

/-- The properness test uses city membership in the original triangle rows.
Only matching links between *two triangles* constrain the initial labels. -/
def TriangleSides (cs : List (List Nat)) (m : List Edge) (start : Row cs → Bool) :=
  ∀ (i j : Row cs) (e : ID m), i≠j → (cs.get i).length=3 → (cs.get j).length=3 →
    (m.get e).1∈cs.get i → (m.get e).2∈cs.get j → start i≠start j

/-- Concrete city extraction for covers of external triangles and cycles
of length at least five. Each row reserves three matching IDs with a real
city on the row, and rows sharing a reserved ID have different final sides. -/
theorem reserves {cs : List (List Nat)} {m : List Edge} (ns : cs.flatten.Nodup)
    (pm : (endpoints m).Perm cs.flatten) (start : Row cs → Bool)
    (lengths : ∀ i : Row cs, (cs.get i).length=3 ∨ 5≤(cs.get i).length)
    (external : ∀ i : Row cs, (cs.get i).length=3 → ∀ e : ID m,
      (m.get e).1∈cs.get i → (m.get e).2∉cs.get i) (proper : TriangleSides cs m start) :
    (∀ i j e, e∈reserved pm start i → e∈reserved pm start j → side pm start i=side pm start j → i=j) ∧
    (∀ i, (reserved pm start i).card=3) ∧
    (∀ i e, e∈reserved pm start i → (m.get e).1∈cs.get i ∨ (m.get e).2∈cs.get i) := by
  let es := List.finRange m.length
  have short (i : Row cs) (tri : frozen cs i=true) : 3≤(es.filter (incident pm i)).length := by
    have len : (cs.get i).length=3 := of_decide_eq_true tri
    have none : es.filter (internal pm i) = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro e _ yes
      obtain ⟨a,b⟩ := of_decide_eq_true yes
      exact external i len e (a ▸ owner_mem _ _ (endsIn pm e).1) (b ▸ owner_mem _ _ (endsIn pm e).2)
    have eq := ports_eq ns pm i
    change (es.filter (incident pm i)).length + (es.filter (internal pm i)).length = _ at eq
    rw [none,len] at eq; simpa using eq.ge
  have long (i : Row cs) (no : frozen cs i=false) : 5≤ OrdinaryRainbowCut.ports (network pm) i es := by
    rw [show OrdinaryRainbowCut.ports (network pm) i es = (cs.get i).length from ports_eq ns pm i]
    rcases lengths i with h|h
    · unfold frozen at no; rw [h] at no; contradiction
    · exact h
  exact extract pm (frozen cs) start short long fun e diff hi hj =>
    proper _ _ e diff (of_decide_eq_true hi) (of_decide_eq_true hj)
      (owner_mem _ _ (endsIn pm e).1) (owner_mem _ _ (endsIn pm e).2)

/-- Freeze triangles and squares. A square with at most one matching chord
has at least three distinct incident edge IDs. -/
def shortRow (cs : List (List Nat)) (i : Row cs) := decide ((cs.get i).length<5)
def touches (cs : List (List Nat)) (m : List Edge) (i : Row cs) (e : ID m) :=
  decide ((m.get e).1∈cs.get i ∨ (m.get e).2∈cs.get i)
def ShortSides (cs : List (List Nat)) (m : List Edge) (start : Row cs → Bool) :=
  ∀ (i j : Row cs) (e : ID m), i≠j → (cs.get i).length<5 → (cs.get j).length<5 →
    (m.get e).1∈cs.get i → (m.get e).2∈cs.get j → start i≠start j

def chord (cs : List (List Nat)) (m : List Edge) (i : Row cs) (e : ID m) :=
  decide ((m.get e).1∈cs.get i ∧ (m.get e).2∈cs.get i)

/-- Three distinct IDs are available exactly when at most `length−3`
matching edges are chords. This permits zero chords in a triangle, or up
to one chord in a square. -/
theorem three_ids_iff {cs : List (List Nat)} {m : List Edge} (ns : cs.flatten.Nodup)
    (pm : (endpoints m).Perm cs.flatten) (i : Row cs) :
    3 ≤ ((List.finRange m.length).filter (touches cs m i)).length ↔
    3 + ((List.finRange m.length).filter (chord cs m i)).length ≤ (cs.get i).length := by
  have touchEq : incident pm i = touches cs m i := by
    funext e
    exact decide_eq_decide.mpr (or_congr (owner_iff cs ns _ (endsIn pm e).1 i)
      (owner_iff cs ns _ (endsIn pm e).2 i))
  have chordEq : internal pm i = chord cs m i := by
    funext e
    exact decide_eq_decide.mpr (and_congr (owner_iff cs ns _ (endsIn pm e).1 i)
      (owner_iff cs ns _ (endsIn pm e).2 i))
  have eq := ports_eq ns pm i
  rw [touchEq,chordEq] at eq; omega

/-- A supplied bipartition need only colour matching edges joining two
short cycles. Each short cycle must touch three distinct IDs. All remaining
rows acquire suitable sides automatically by the bounded flip algorithm. -/
theorem reserves_short {cs : List (List Nat)} {m : List Edge} (ns : cs.flatten.Nodup)
    (pm : (endpoints m).Perm cs.flatten) (start : Row cs → Bool)
    (enough : ∀ i : Row cs, (cs.get i).length<5 → 3≤((List.finRange m.length).filter (touches cs m i)).length)
    (proper : ShortSides cs m start) :
    let fixed := shortRow cs
    (∀ i j e, e∈reservedWith pm fixed start i → e∈reservedWith pm fixed start j →
      sideWith pm fixed start i=sideWith pm fixed start j → i=j) ∧
    (∀ i, (reservedWith pm fixed start i).card=3) ∧
    (∀ i e, e∈reservedWith pm fixed start i → (m.get e).1∈cs.get i ∨ (m.get e).2∈cs.get i) := by
  apply extract
  · intro i fixed
    have eq : incident pm i = touches cs m i := by
      funext e
      exact decide_eq_decide.mpr (or_congr (owner_iff cs ns _ (endsIn pm e).1 i)
        (owner_iff cs ns _ (endsIn pm e).2 i))
    rw [eq]; exact enough i (of_decide_eq_true fixed)
  · intro i fixed
    rw [show OrdinaryRainbowCut.ports (network pm) i (List.finRange m.length) = (cs.get i).length from ports_eq ns pm i]
    exact Nat.le_of_not_gt (of_decide_eq_false fixed)
  · intro e diff hi hj
    exact proper _ _ e diff (of_decide_eq_true hi) (of_decide_eq_true hj)
      (owner_mem _ _ (endsIn pm e).1) (owner_mem _ _ (endsIn pm e).2)

end OrdinaryRainbowNetworkInput
#print axioms OrdinaryRainbowNetworkInput.ports_eq
#print axioms OrdinaryRainbowNetworkInput.visited

#print axioms OrdinaryRainbowNetworkInput.reserves

#print axioms OrdinaryRainbowNetworkInput.reserves_short

#print axioms OrdinaryRainbowNetworkInput.three_ids_iff
