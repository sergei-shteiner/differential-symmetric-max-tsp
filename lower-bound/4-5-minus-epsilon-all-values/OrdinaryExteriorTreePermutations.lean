import OrdinaryColors
import Mathlib.Data.List.Permutation
import Mathlib.Data.List.FinRange
import Mathlib.Data.Fintype.Card
import Mathlib.Logic.Equiv.Basic
import Mathlib.Tactic.FinCases

/-! Independent local colorings agree on a forest of blocks after a separate
permutation of the five colors at every block. Parallel occurrences between
a child and its parent retain their distinct IDs and local endpoint colors. -/
namespace OrdinaryExteriorTreePermutations
open OrdinaryColors
abbrev Color := Fin 5
abbrev Pairs := List (Color × Color)

/-- Entries in the table are the five global colors of local colors 0 through 4. -/
def lookup (r : List Color) (c : Color) : Color := r[c.val]?.getD c

def candidates := (List.finRange 5).permutations

theorem candidate_count : candidates.length=120 := by rw [candidates,List.length_permutations,List.length_finRange]; decide

private def extend : Pairs → Equiv.Perm Color
  | [] => Equiv.refl _
  | (a,b)::xs => let f := extend xs; f.trans (Equiv.swap (f a) b)

private theorem extend_spec (xs : Pairs) (left : (xs.map Prod.fst).Nodup) (right : (xs.map Prod.snd).Nodup) :
    ∀e∈xs,extend xs e.1=e.2 := by
  induction xs with
  | nil => simp
  | cons e xs ih =>
    obtain ⟨a,b⟩ := e
    have hl := List.nodup_cons.mp left
    have hr := List.nodup_cons.mp right
    intro d hd
    rcases List.mem_cons.mp hd with rfl|mem
    · exact Equiv.swap_apply_left _ _
    · have prev := ih hl.2 hr.2 d mem
      have da : d.1∈xs.map Prod.fst := List.mem_map_of_mem Prod.fst mem
      have db : d.2∈xs.map Prod.snd := List.mem_map_of_mem Prod.snd mem
      have na : d.1≠a := fun eq => hl.1 (eq ▸ da)
      have nb : d.2≠b := fun eq => hr.1 (eq ▸ db)
      change Equiv.swap (extend xs a) b (extend xs d.1)=d.2
      rw [Equiv.swap_apply_of_ne_of_ne ((extend xs).injective.ne na) (prev ▸ nb),prev]

private theorem available (f : Equiv.Perm Color) : List.ofFn (fun c => f c)∈candidates := by
  apply List.mem_permutations.mpr
  rw [List.ofFn_eq_map]
  apply (List.perm_ext_iff_of_nodup ((List.nodup_finRange _).map f.injective) (List.nodup_finRange _)).mpr
  intro c; simp [f.surjective c]

private theorem read_ofFn (f : Color → Color) (i : Color) : lookup (List.ofFn f) i=f i := by
  fin_cases i <;> rfl

private def accepts (xs : Pairs) (r : List Color) := xs.all (fun e => decide (lookup r e.1=e.2))

def choose (xs : Pairs) : List Color := (candidates.find? (accepts xs)).getD (List.finRange 5)

private theorem choose_mem (xs : Pairs) : choose xs∈candidates := by
  cases h : candidates.find? (accepts xs) with
  | none => rw [choose,h,Option.getD_none]; exact List.mem_permutations.mpr (.refl _)
  | some r => simpa [choose,h] using List.mem_of_find?_eq_some h

theorem choose_agrees (xs : Pairs) (left : (xs.map Prod.fst).Nodup) (right : (xs.map Prod.snd).Nodup) :
    ∀e∈xs, lookup (choose xs) e.1=e.2 := by
  let f := extend xs
  have works : accepts xs (List.ofFn (fun c => f c))=true := by
    apply List.all_eq_true.mpr
    intro e he; exact decide_eq_true ((read_ofFn _ _).trans (extend_spec xs left right e he))
  have found := List.find?_isSome.mpr ⟨_,available f,works⟩
  obtain ⟨r,hr⟩ := Option.isSome_iff_exists.mp found
  have valid := List.find?_some hr
  intro e he
  simpa only [choose,hr,Option.getD_some] using of_decide_eq_true (List.all_eq_true.mp valid e he)

/-- Roots have no bundle. All other bundles list exactly the occurrence IDs
shared with the specified strictly earlier parent. -/
abbrev Tree (I : Type) (n : Nat) := (v : Fin n) → Option (Fin v.val × List I)

def parentIndex {n : Nat} (v : Fin n) (p : Fin v.val) : Fin n := ⟨p.val,p.isLt.trans v.isLt⟩

/-- At each ancestor the search scans at most 5! permutations. -/
def table {I : Type} {n : Nat} (tree : Tree I n) (localColor : Fin n → I → Color) (v : Fin n) : List Color :=
  match tree v with
  | none => List.finRange 5
  | some (p,ids) =>
    let parent := parentIndex v p
    let before := table tree localColor parent
    choose (ids.map (fun i => (localColor v i,lookup before (localColor parent i))))
termination_by v.val
decreasing_by exact p.isLt

theorem table_perm {I : Type} {n : Nat} (tree : Tree I n) (localColor : Fin n → I → Color) (v : Fin n) :
    (table tree localColor v).Perm (List.finRange 5) := by
  rw [table]
  split
  · exact .refl _
  · exact List.mem_permutations.mp (choose_mem _)

theorem table_injective {I : Type} {n : Nat} (tree : Tree I n) (localColor : Fin n → I → Color) (v : Fin n) :
    Function.Injective (lookup (table tree localColor v)) := by
  let r := table tree localColor v
  have perm := table_perm tree localColor v
  have nd : r.Nodup := perm.nodup_iff.mpr (List.nodup_finRange _)
  have len : r.length=5 := perm.length_eq.trans (List.length_finRange _)
  intro a b eq
  change (r[a.val]?).getD a=(r[b.val]?).getD b at eq
  have ha : a.val<r.length := by rw [len]; exact a.isLt
  have hb : b.val<r.length := by rw [len]; exact b.isLt
  simp only [List.getElem?_eq_getElem ha,List.getElem?_eq_getElem hb,Option.getD_some] at eq
  exact Fin.ext (nd.getElem_inj_iff.mp eq)

/-- Both sides of a single parent bundle use pairwise distinct local colors. -/
def Distinct {I : Type} {n : Nat} (tree : Tree I n) (localColor : Fin n → I → Color) :=
  ∀v p ids, tree v=some (p,ids) →
    (ids.map (localColor v)).Nodup ∧ (ids.map (localColor (parentIndex v p))).Nodup

theorem agree {I : Type} {n : Nat} (tree : Tree I n) (localColor : Fin n → I → Color) (distinct : Distinct tree localColor)
    (v : Fin n) (p : Fin v.val) (ids : List I) (atChild : tree v=some (p,ids)) (e : I) (he : e∈ids) :
    lookup (table tree localColor v) (localColor v e)=
      lookup (table tree localColor (parentIndex v p)) (localColor (parentIndex v p) e) := by
  let parent := parentIndex v p
  let before := lookup (table tree localColor parent)
  let pair := fun i => (localColor v i,before (localColor parent i))
  obtain ⟨l,r⟩ := distinct v p ids atChild
  have left : ((ids.map pair).map Prod.fst).Nodup := by simpa [pair,List.map_map,Function.comp_def] using l
  have right : ((ids.map pair).map Prod.snd).Nodup := by
    simpa [pair,List.map_map,Function.comp_def,parent,before] using r.map (table_injective tree localColor parent)
  have h := choose_agrees (ids.map pair) left right (pair e) (List.mem_map_of_mem pair he)
  rw [table,atChild]; exact h

/-- Bundles are emitted in decreasing order of child blocks. -/
def bundle {I : Type} {n : Nat} (tree : Tree I n) (v : Fin n) : List I :=
  ((tree v).map Prod.snd).getD []

def occurrences {I : Type} {n : Nat} (tree : Tree I n) := (List.finRange n).reverse.flatMap (bundle tree)

def tags {I : Type} {n : Nat} (tree : Tree I n) (localColor : Fin n → I → Color) : List (Color × I) :=
  (List.finRange n).reverse.flatMap (fun v => let t := table tree localColor v
    (bundle tree v).map (fun i => (lookup t (localColor v i),i)))

theorem tags_ids {I : Type} {n : Nat} (tree : Tree I n) (localColor : Fin n → I → Color) :
    (tags tree localColor).map Prod.snd=occurrences tree := by
  simp [tags,occurrences,List.map_flatMap,List.map_map,Function.comp_def]

/-- The actual two cities of each numbered occurrence must belong to its
child and its parent. Either orientation of the stored edge is accepted. -/
def EndsMatch {n : Nat} (es : List Edge) (owner : Nat → Fin n) (tree : Tree (Fin es.length) n) :=
  ∀v p ids, tree v=some (p,ids) → ∀i∈ids,
    (owner es[i].1=v ∧ owner es[i].2=parentIndex v p) ∨ (owner es[i].2=v ∧ owner es[i].1=parentIndex v p)

/-- Every input edge occurrence is retained and both of its real endpoint
blocks assign its emitted color, including when several occurrences share a city pair. -/
theorem physical {n : Nat} (es : List Edge) (owner : Nat → Fin n) (tree : Tree (Fin es.length) n)
    (localColor : Fin n → Fin es.length → Color) (distinct : Distinct tree localColor)
    (cover : (occurrences tree).Perm (List.finRange es.length)) (ends : EndsMatch es owner tree) :
    ((tags tree localColor).map (fun t => es[t.2])).Perm es ∧
    ∀t∈tags tree localColor,
      lookup (table tree localColor (owner es[t.2].1)) (localColor (owner es[t.2].1) t.2)=t.1 ∧
      lookup (table tree localColor (owner es[t.2].2)) (localColor (owner es[t.2].2) t.2)=t.1 := by
  refine ⟨?_,?_⟩
  · have ids : ((tags tree localColor).map Prod.snd).Perm (List.finRange es.length) := (tags_ids tree localColor).symm ▸ cover
    have actual := ids.map es.get
    rw [List.finRange_map_get,List.map_map] at actual; exact actual
  · intro t ht
    obtain ⟨v,_,hit⟩ := List.mem_flatMap.mp ht
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hit
    cases eq : tree v with
    | none => simp [bundle,eq] at hi
    | some info =>
      obtain ⟨p,ids⟩ := info
      have mem : i∈ids := by simpa [bundle,eq] using hi
      have join := agree tree localColor distinct v p ids eq i mem
      rcases ends v p ids eq i mem with h|h <;> simp only [h.1,h.2,join,and_self]

/-- Color indexed by the original occurrence, independent of how it was
oriented when entered into the child bundle. -/
def edgeColor {n : Nat} (es : List Edge) (owner : Nat → Fin n) (tree : Tree (Fin es.length) n)
    (localColor : Fin n → Fin es.length → Color) (i : Fin es.length) :=
  lookup (table tree localColor (owner es[i].1)) (localColor (owner es[i].1) i)

section Incident
variable {n : Nat} (es : List Edge) (owner : Nat → Fin n) (tree : Tree (Fin es.length) n)
    (localColor : Fin n → Fin es.length → Color) (distinct : Distinct tree localColor)
    (cover : (occurrences tree).Perm (List.finRange es.length)) (ends : EndsMatch es owner tree)

include distinct cover ends

theorem at_incident (i : Fin es.length) (v : Fin n) (here : v=owner es[i].1 ∨ v=owner es[i].2) :
    edgeColor es owner tree localColor i=lookup (table tree localColor v) (localColor v i) := by
  have mem : i∈(tags tree localColor).map Prod.snd := by rw [tags_ids]; exact cover.mem_iff.mpr (List.mem_finRange i)
  obtain ⟨⟨col,j⟩,ht,eq⟩ := List.mem_map.mp mem
  change j=i at eq; subst j
  have both := (physical es owner tree localColor distinct cover ends).2 _ ht
  rcases here with rfl|rfl
  · rfl
  · exact both.1.trans both.2.symm

/-- On any incident list, the occurrence sequence is preserved exactly
when the local color is changed to its global name. -/
theorem incident_filter (v : Fin n) (ii : List (Fin es.length))
    (here : ∀e∈ii,v=owner es[e].1 ∨ v=owner es[e].2) (c : Color) :
    ii.filter (fun e => decide (edgeColor es owner tree localColor e=lookup (table tree localColor v) c))=
      ii.filter (fun e => decide (localColor v e=c)) := by
  apply List.filter_congr
  intro i hi
  rw [at_incident es owner tree localColor distinct cover ends i v (here i hi)]
  simp only [(table_injective tree localColor v).eq_iff]

theorem incident_limit (v : Fin n) (ii : List (Fin es.length))
    (here : ∀e∈ii,v=owner es[e].1 ∨ v=owner es[e].2) (bound : Nat)
    (cap : ∀c : Color,(ii.filter (fun e => decide (localColor v e=c))).length≤bound) (g : Color) :
    (ii.filter (fun e => decide (edgeColor es owner tree localColor e=g))).length≤bound := by
  obtain ⟨c,rfl⟩ := (Finite.injective_iff_surjective.mp (table_injective tree localColor v)) g
  rw [incident_filter es owner tree localColor distinct cover ends v ii here c]; exact cap c

/-- Translate from tree order back to the original ID order in one color. -/
theorem color_ids_perm (c : Color) :
    (((tags tree localColor).filter (fun t => decide (t.1=c))).map Prod.snd).Perm
      ((List.finRange es.length).filter (fun i => decide (edgeColor es owner tree localColor i=c))) := by
  have ids : ((tags tree localColor).map Prod.snd).Perm (List.finRange es.length) := (tags_ids tree localColor).symm ▸ cover
  let pred := fun i => decide (edgeColor es owner tree localColor i=c)
  have bill := ids.filter pred
  rw [List.filter_map] at bill
  have correct := (physical es owner tree localColor distinct cover ends).2
  have same : (tags tree localColor).filter (pred ∘ Prod.snd)=
      (tags tree localColor).filter (fun t=>decide (t.1=c)) := by
    apply List.filter_congr
    intro t ht
    simp only [Function.comp_apply,pred,edgeColor,(correct t ht).1]
  rw [same] at bill; exact bill
end Incident

end OrdinaryExteriorTreePermutations
#print axioms OrdinaryExteriorTreePermutations.choose_agrees
#print axioms OrdinaryExteriorTreePermutations.table_injective
#print axioms OrdinaryExteriorTreePermutations.agree

#print axioms OrdinaryExteriorTreePermutations.physical

#print axioms OrdinaryExteriorTreePermutations.incident_filter
#print axioms OrdinaryExteriorTreePermutations.incident_limit
#print axioms OrdinaryExteriorTreePermutations.color_ids_perm
