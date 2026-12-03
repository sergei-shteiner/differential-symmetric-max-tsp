import OrdinaryExteriorLinearPalette

/-! Colour each physical crossing on insertion. Its projected endpoints must
permit the next edge of a linear forest, and both actual city ports must be
unused in its colour. The same test charges an occupied city twice. -/
namespace OrdinaryExteriorCityPalette
open OrdinaryColors OrdinaryTriangleQuotient Finset
open OrdinaryExteriorLinearPalette (Tags pressure)
open OrdinaryTightRainbowExternal (links)
open private total pressure_at from OrdinaryExteriorLinearPalette
open private fits extend from OrdinaryTriangleQuotient
open scoped BigOperators

/-- Sum of the two block degrees and the two physical city degrees. -/
def load (owner : Nat → Nat) (es : List Edge) (e : Edge) : Nat :=
  degree (owner e.1) (es.map (project owner)) + degree (owner e.2) (es.map (project owner)) +
    degree e.1 es + degree e.2 es

def used (owner : Nat → Nat) (e : Edge) (ts : Tags) (i : Fin 5) : Nat :=
  pressure (project owner) (project owner e) ts i + pressure id e ts i

private def pick (owner : Nat → Nat) (e : Edge) (ts : Tags) : Fin 5 :=
  ((List.finRange 5).find? (fun i => decide (used owner e ts i≤1))).getD 0

def paint (owner : Nat → Nat) : List Edge → Tags
  | [] => []
  | e::es => let ts := paint owner es; (pick owner e ts,e)::ts

def color (owner : Nat → Nat) (es : List Edge) := links (paint owner es)

theorem exact_tags (owner : Nat → Nat) (es : List Edge) : (paint owner es).map Prod.snd=es := by
  induction es with
  | nil => rfl
  | cons e es ih => exact congrArg (e::·) ih

private theorem degrees (owner : Nat → Nat) (ts : Tags) (e : Edge) :
    ∑ i,used owner e ts i=load owner (ts.map Prod.snd) e := by
  simp only [used,sum_add_distrib,total,List.map_id_fun,List.map_id,load,project]
  omega

private theorem city_le_block (owner : Nat → Nat) (v : Nat) (es : List Edge) :
    degree v es ≤ degree (owner v) (es.map (project owner)) := by
  have cmp (u : Nat) : (if u=v then 1 else 0 : Nat) ≤ (if owner u=owner v then 1 else 0) := by
    by_cases h : u=v <;> simp [h]
  induction es with
  | nil => rfl
  | cons e es ih => exact Nat.add_le_add (Nat.add_le_add (cmp e.1) (cmp e.2)) ih

private theorem fresh (v : Nat) (es : List Edge) (zero : degree v es=0) : v∉endpoints es := by
  induction es with
  | nil => simp [endpoints]
  | cons e es ih =>
    change incidence v e+degree v es=0 at zero
    have ne (u : Nat) (atEnd : u=e.1 ∨ u=e.2) : v≠u := by
      rintro rfl
      rcases atEnd with h|h <;> simp [incidence,←h] at zero
    have tail := ih (by omega)
    simp only [endpoints,List.flatMap_cons,List.cons_append,List.nil_append,List.mem_cons] at tail ⊢
    exact fun h => h.elim (ne e.1 (.inl rfl)) (fun ht => ht.elim (ne e.2 (.inr rfl)) tail)

private theorem fit_pick (owner : Nat → Nat) (e : Edge) (ts : Tags)
    (room : load owner (ts.map Prod.snd) e≤9) : used owner e ts (pick owner e ts)≤1 := by
  have good : ∃i : Fin 5,used owner e ts i≤1 := by
    by_contra no
    have all (i : Fin 5) (_ : i∈univ) : 2≤used owner e ts i := by
      by_contra small
      exact no ⟨i,by omega⟩
    have bound := sum_le_sum all
    rw [degrees] at bound
    simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at bound
    omega
  obtain ⟨i,hi⟩ := good
  let pred (j : Fin 5) := decide (used owner e ts j≤1)
  have has : ((List.finRange 5).find? pred).isSome := List.find?_isSome.mpr
    ⟨i,List.mem_finRange i,decide_eq_true hi⟩
  obtain ⟨j,hj⟩ := Option.isSome_iff_exists.mp has
  have chosen := List.find?_some hj
  simpa only [pick,show (List.finRange 5).find? (fun j => decide (used owner e ts j≤1))=some j from hj,
    Option.getD_some] using of_decide_eq_true chosen

/-- All crossings are retained. The projection of each colour is a
linear forest in peeling order, and all its city endpoints are distinct. -/
theorem correct (owner : Nat → Nat) (es : List Edge)
    (loopless : ∀e∈es,owner e.1≠owner e.2) (bound : ∀e∈es,load owner es e≤13) :
    ((List.finRange 5).flatMap (color owner es)).Perm es ∧
      (∀i,OrderedForest ((color owner es i).map (project owner))) ∧
      (∀i,(endpoints (color owner es i)).Nodup) := by
  refine ⟨?_,?_⟩
  · have all := OrdinaryTightRainbowExternal.partition (paint owner es)
    simpa only [exact_tags] using all
  · induction es with
    | nil =>
      exact ⟨fun _ => ⟨⟨fun _ => Nat.zero_le _,fun _ sub ne => False.elim (ne (List.sublist_nil.mp sub))⟩,.nil⟩,
        fun _ => .nil⟩
    | cons e es ih =>
      have tail (f : Edge) (hf : f∈es) : load owner es f≤13 := by
        have lim := bound f (.tail _ hf)
        simp only [load,List.map_cons,degree] at lim ⊢
        omega
      obtain ⟨forest,nd⟩ := ih (fun f hf => loopless f (.tail _ hf)) tail
      let ts := paint owner es
      let j := pick owner e ts
      have neq := loopless e (.head _)
      have distinct : e.1≠e.2 := fun h => neq (congrArg owner h)
      have ready : used owner e ts j≤1 := by
        apply fit_pick
        rw [show ts.map Prod.snd=es from exact_tags ..]
        have lim := bound e (.head _)
        simp [load,degree,incidence,project,neq,Ne.symm neq,distinct,Ne.symm distinct] at lim
        unfold load; omega
      have paid := ready
      simp only [used,pressure_at,List.map_id_fun,List.map_id,project] at paid
      have first := city_le_block owner e.1 (links ts j)
      have last := city_le_block owner e.2 (links ts j)
      have zeroA : degree e.1 (links ts j)=0 := by omega
      have zeroB : degree e.2 (links ts j)=0 := by omega
      have yes : color owner (e::es) j=e::links ts j := by simp [color,paint,links,j,ts]
      have no (i : Fin 5) (ne : j≠i) : color owner (e::es) i=links ts i := by
        change links ((j,e)::ts) i=links ts i
        simp [links,ne]
      constructor
      · intro i
        by_cases same : j=i
        · subst i
          rw [yes,List.map_cons]
          apply extend (forest j) neq
          change fits (degree (owner e.1) ((links ts j).map (project owner))) (degree (owner e.2) ((links ts j).map (project owner)))
          unfold fits
          omega
        · rw [no i same]; exact forest i
      · intro i
        by_cases same : j=i
        · subst i
          rw [yes]
          change (e.1::e.2::endpoints (links ts j)).Nodup
          exact .cons (by simpa only [List.mem_cons,not_or] using And.intro distinct (fresh _ _ zeroA))
            (.cons (fresh _ _ zeroB) (nd j))
        · rw [no i same]; exact nd i

theorem bounded (owner : Nat → Nat) (es : List Edge) (loopless : ∀e∈es,owner e.1≠owner e.2)
    (blocks : ∀v,degree v (es.map (project owner))≤4) (cities : ∀v,degree v es≤2) :
    ((List.finRange 5).flatMap (color owner es)).Perm es ∧
      (∀i,OrderedForest ((color owner es i).map (project owner))) ∧
      (∀i,(endpoints (color owner es i)).Nodup) := by
  apply correct owner es loopless
  intro e _
  unfold load
  have := blocks (owner e.1); have := blocks (owner e.2)
  have := cities e.1; have := cities e.2
  omega

end OrdinaryExteriorCityPalette
#print axioms OrdinaryExteriorCityPalette.correct
#print axioms OrdinaryExteriorCityPalette.bounded
