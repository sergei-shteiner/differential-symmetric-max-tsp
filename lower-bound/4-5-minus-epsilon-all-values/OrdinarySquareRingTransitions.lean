import Mathlib.Data.Finset.Sort
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Nodup

/-! Exact boundary-color test for a ring traversing square blocks. In a
three-forest coloring of nine internal edge copies on four cities, each
color spans a path through the square. A monochromatic ring is therefore
forbidden. At each block the two incident ring links may share a color,
change color, or allow either behavior. -/
namespace OrdinarySquareRingTransitions

abbrev Color := Fin 3

structure Modes where
  same : Bool
  change : Bool
  deriving DecidableEq

def changes (rows : List Modes) := (rows.filter Modes.change).length

inductive Fits : Color → List Modes → List Color → Color → Nat → Prop where
  | done (a) : Fits a [] [] a 0
  | stay {a z r rs cs k} (h : r.same=true) (tail : Fits a rs cs z k) :
      Fits a (r::rs) (a::cs) z k
  | turn {a b z r rs cs k} (h : r.change=true) (different : a≠b) (tail : Fits b rs cs z k) :
      Fits a (r::rs) (b::cs) z (k+1)

private theorem facts {a rs cs z k} (h : Fits a rs cs z k) :
    (∀ r∈rs, r.same=true ∨ r.change=true) ∧ k≤changes rs ∧
    (k=0 → a=z) ∧ (k=1 → a≠z) := by
  induction h with
  | done => exact ⟨by simp,by simp [changes],by simp,by simp⟩
  | @stay a z r rs cs k h tail ih =>
    refine ⟨?_,?_,ih.2.2.1,ih.2.2.2⟩
    · simpa only [List.forall_mem_cons] using And.intro (Or.inl h : r.same=true ∨ r.change=true) ih.1
    · have le := ih.2.1
      cases b : r.change <;> simp_all [changes]
      omega
  | @turn a b z r rs cs k h diff tail ih =>
    refine ⟨?_,?_,by omega,?_⟩
    · simpa only [List.forall_mem_cons] using And.intro (Or.inr h : r.same=true ∨ r.change=true) ih.1
    · simpa [changes,h] using ih.2.1
    · intro one eq
      have bz := ih.2.2.1 (by omega)
      exact diff (eq.trans bz.symm)

-- The last interior color uses the third color when the number of turns
-- is odd. This also covers the two-link cycle in a multigraph.
private def tone (m j : Nat) : Color :=
  if j=0 ∨ j=m then 0 else if j%2=1 then 1 else if j+1=m then 2 else 0

private theorem adjacent (m j : Nat) (two : 2≤m) (before : j<m) : tone m j≠tone m (j+1) := by
  unfold tone
  split_ifs <;> try decide
  all_goals simp_all <;> try omega

def colors (m j : Nat) : List Modes → List Color
  | [] => []
  | r::rs => let next := if r.change then j+1 else j
             tone m next :: colors m next rs

private theorem constructed (rows : List Modes) (m j : Nat) (two : 2≤m)
    (live : ∀ r∈rows,r.same=true ∨ r.change=true) (remains : j+changes rows=m) :
    Fits (tone m j) rows (colors m j rows) (tone m m) (changes rows) := by
  induction rows generalizing j with
  | nil =>
    have eq : j=m := by simpa [changes] using remains
    subst j; exact .done _
  | cons r rs ih =>
    have tail := fun s (hs : s∈rs) => live s (List.mem_cons_of_mem _ hs)
    cases h : r.change with
    | false =>
      have same := (live r (List.mem_cons_self ..)).resolve_right (by simp [h])
      have num : changes (r::rs)=changes rs := by simp [changes,h]
      rw [num] at remains ⊢
      simpa only [colors,h,Bool.false_eq_true,if_false] using Fits.stay same (ih j tail remains)
    | true =>
      have num : changes (r::rs)=changes rs+1 := by simp [changes,h]
      rw [num] at remains ⊢
      simpa only [colors,h,if_true] using Fits.turn h (adjacent m j two (by omega)) (ih (j+1) tail (by omega))

/-- The nonmonochromatic closed colors exist precisely when all local
constraints are feasible and at least two blocks can change color.
The accepting assignment is computed in a single traversal after counting. -/
theorem ring_iff (rows : List Modes) :
    (∃ start cs k, Fits start rows cs start k ∧ 0<k) ↔
      (∀ r∈rows, r.same=true ∨ r.change=true) ∧ 2≤changes rows := by
  constructor
  · rintro ⟨a,cs,k,run,positive⟩
    obtain ⟨live,cap,_,one⟩ := facts run
    have ne : k≠1 := fun h => one h rfl
    exact ⟨live,by omega⟩
  · rintro ⟨live,two⟩
    let m := changes rows
    have run := constructed rows m 0 two live (by simp [m])
    refine ⟨0,colors m 0 rows,m,?_,by omega⟩
    simpa [tone,m] using run

/-- Fill the other ports at one corner after fixing the colors of the
ring links. Every unused color may be assigned to any remaining incidence
at that corner. Each of the three internal paths has at most one free
endpoint slot there. -/
def completePorts (available : Finset Color) (fixed : List Color) (extra : Nat) :=
  fixed ++ ((available \ fixed.toFinset).sort (·≤·)).take extra

theorem completePorts_spec (available : Finset Color) (fixed : List Color) (extra : Nat)
    (nd : fixed.Nodup) (ok : fixed.toFinset⊆available) (room : fixed.length+extra≤available.card) :
    (completePorts available fixed extra).Nodup ∧ (completePorts available fixed extra).length=fixed.length+extra ∧
    ∀ c∈completePorts available fixed extra, c∈available := by
  let spare := (available \ fixed.toFinset).sort (·≤·)
  have size : extra≤spare.length := by
    simp only [spare,Finset.length_sort,Finset.card_sdiff ok,List.toFinset_card_of_nodup nd]
    omega
  have mem (c) (h : c∈spare.take extra) : c∈available ∧ c∉fixed := by
    have h' := (List.take_sublist extra spare).subset h
    simpa [spare] using h'
  refine ⟨List.nodup_append.mpr ⟨nd,(List.take_sublist extra spare).nodup (Finset.sort_nodup ..),?_⟩,?_,?_⟩
  · exact List.disjoint_left.mpr (fun f g h => (mem f h).2 g)
  · change (fixed++spare.take extra).length=_
    simp [List.length_take,size]
  · intro c h
    rcases List.mem_append.mp h with l|r
    · exact ok (List.mem_toFinset.mpr l)
    · exact (mem c r).1

end OrdinarySquareRingTransitions
#print axioms OrdinarySquareRingTransitions.ring_iff
#print axioms OrdinarySquareRingTransitions.completePorts_spec
