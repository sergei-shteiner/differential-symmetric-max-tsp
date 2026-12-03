import OrdinaryExteriorCityPalette

/-! Colour the crossings after merging city ports into groups. The group
labels live on a second edge list. Its colours are transferred back by
position, preserving every physical occurrence and its two ordered ends. -/
namespace OrdinaryExteriorGroupPalette
open OrdinaryColors OrdinaryTriangleQuotient
open OrdinaryExteriorLinearPalette (Tags)
open OrdinaryTightRainbowExternal (links)

private def attach : Tags → List Edge → Tags
  | (i,_)::ts,e::es => (i,e)::attach ts es
  | _,_ => []

private def virtualTag (group : Nat → Nat) (t : Fin 5 × Edge) := (t.1,project group t.2)

private theorem paired (group : Nat → Nat) (ts : Tags) (es : List Edge)
    (source : ts.map Prod.snd=es.map (project group)) :
    (attach ts es).map Prod.snd=es ∧ (attach ts es).map (virtualTag group)=ts := by
  induction ts generalizing es with
  | nil => cases es <;> simp_all [attach]
  | cons t ts ih =>
    obtain ⟨i,z⟩ := t
    cases es with
    | nil => simp at source
    | cons e es =>
      obtain ⟨h,hs⟩ := List.cons.inj source
      obtain ⟨record,tagged⟩ := ih es hs
      simp only [attach,List.map_cons,virtualTag,record,tagged]
      exact ⟨trivial,congrArg (fun z => (i,z)::ts) h.symm⟩

def paint (group boss : Nat → Nat) (es : List Edge) : Tags :=
  attach (OrdinaryExteriorCityPalette.paint boss (es.map (project group))) es

def color (group boss : Nat → Nat) (es : List Edge) := links (paint group boss es)

theorem exact_tags (group boss : Nat → Nat) (es : List Edge) : (paint group boss es).map Prod.snd=es :=
  (paired group _ es (OrdinaryExteriorCityPalette.exact_tags ..)).1

private theorem group_tags (group boss : Nat → Nat) (es : List Edge) :
    (paint group boss es).map (virtualTag group)=OrdinaryExteriorCityPalette.paint boss (es.map (project group)) :=
  (paired group _ es (OrdinaryExteriorCityPalette.exact_tags ..)).2

private theorem project_links (group : Nat → Nat) (ts : Tags) (i : Fin 5) :
    (links ts i).map (project group)=links (ts.map (virtualTag group)) i := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    rcases t with ⟨j,e⟩
    by_cases same : j=i <;> simp [links,List.filter_cons,same,virtualTag] at ih ⊢ <;> exact ih

theorem virtual_color (group boss : Nat → Nat) (es : List Edge) (i : Fin 5) :
    (color group boss es i).map (project group)=OrdinaryExteriorCityPalette.color boss (es.map (project group)) i := by
  rw [color,project_links,group_tags]
  rfl

theorem color_sublist (group boss : Nat → Nat) (es : List Edge) (i : Fin 5) :
    (color group boss es i).Sublist es := by
  have sub := (List.filter_sublist (l:=paint group boss es) (p:=fun t => decide (t.1=i))).map Prod.snd
  rw [exact_tags] at sub
  exact sub

theorem group_endpoints (group : Nat → Nat) (es : List Edge) :
    (endpoints es).map group=endpoints (es.map (project group)) := by
  induction es with
  | nil => rfl
  | cons e es ih => exact congrArg (fun xs => group e.1::group e.2::xs) ih

private theorem transfer (group boss owner : Nat → Nat) (es : List Edge)
    (coherent : ∀u,boss (group u)=owner u)
    (forests : ∀i,OrderedForest ((OrdinaryExteriorCityPalette.color boss (es.map (project group)) i).map (project boss)))
    (fresh : ∀i,(endpoints (OrdinaryExteriorCityPalette.color boss (es.map (project group)) i)).Nodup) :
    ((List.finRange 5).flatMap (color group boss es)).Perm es ∧
      (∀i,OrderedForest ((color group boss es i).map (project owner))) ∧
      (∀i,((endpoints (color group boss es i)).map group).Nodup) := by
  have same : project boss ∘ project group=project owner := funext (fun e => by simp [project,coherent])
  refine ⟨?_,?_,?_⟩
  · have all := OrdinaryTightRainbowExternal.partition (paint group boss es)
    simpa only [exact_tags] using all
  · intro i
    have old := forests i
    rw [←virtual_color group boss es i,List.map_map,same] at old
    exact old
  · intro i
    rw [group_endpoints,virtual_color]
    exact fresh i

/-- All the crossing occurrences retain their physical endpoints.
The quotient for the forest is the original block quotient. A colour
uses any given virtual port group at most once. -/
theorem correct (group boss owner : Nat → Nat) (es : List Edge)
    (coherent : ∀u,boss (group u)=owner u) (loopless : ∀e∈es,owner e.1≠owner e.2)
    (bound : ∀e∈es,OrdinaryExteriorCityPalette.load boss (es.map (project group)) (project group e)≤13) :
    ((List.finRange 5).flatMap (color group boss es)).Perm es ∧
      (∀i,OrderedForest ((color group boss es i).map (project owner))) ∧
      (∀i,((endpoints (color group boss es i)).map group).Nodup) := by
  let gs := es.map (project group)
  have simple (g : Edge) (hg : g∈gs) : boss g.1≠boss g.2 := by
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hg
    simpa only [project,coherent] using loopless e he
  have room (g : Edge) (hg : g∈gs) : OrdinaryExteriorCityPalette.load boss gs g≤13 := by
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hg
    exact bound e he
  obtain ⟨_,forests,fresh⟩ := OrdinaryExteriorCityPalette.correct boss gs simple room
  exact transfer group boss owner es coherent forests fresh

theorem physical_ports (group boss owner : Nat → Nat) (es : List Edge)
    (coherent : ∀u,boss (group u)=owner u) (loopless : ∀e∈es,owner e.1≠owner e.2)
    (bound : ∀e∈es,OrdinaryExteriorCityPalette.load boss (es.map (project group)) (project group e)≤13)
    (i : Fin 5) : (endpoints (color group boss es i)).Nodup :=
  List.Nodup.of_map group ((correct group boss owner es coherent loopless bound).2.2 i)

/-- Parallel virtual copies are counted in either orientation. -/
def copies (e : Edge) : List Edge → Nat
  | [] => 0
  | f::es => (if f=e ∨ f=e.swap then 1 else 0)+copies e es

private def units (owner : Nat → Nat) (e f : Edge) :=
  incidence (owner e.1) (project owner f)+incidence (owner e.2) (project owner f)+incidence e.1 f+incidence e.2 f

private theorem units_four (owner : Nat → Nat) (e f : Edge) :
    4*(if f=e ∨ f=e.swap then 1 else 0 : Nat)≤units owner e f := by
  by_cases same : f=e ∨ f=e.swap
  · rw [if_pos same]
    rcases same with rfl|rfl <;> simp [units,incidence,project] <;> omega
  · simp [same]

private theorem load_cons (owner : Nat → Nat) (e f : Edge) (es : List Edge) :
    OrdinaryExteriorCityPalette.load owner (f::es) e=units owner e f+OrdinaryExteriorCityPalette.load owner es e := by
  simp only [OrdinaryExteriorCityPalette.load,units,List.map_cons,degree]
  omega

private def hits (e : Edge) : Tags → Fin 5 → Nat
  | [],_ => 0
  | (j,f)::ts,i => (if j=i then (if f=e ∨ f=e.swap then 1 else 0) else 0)+hits e ts i

open private degrees pick city_le_block fresh from OrdinaryExteriorCityPalette
open private pressure_at from OrdinaryExteriorLinearPalette
open private extend fits from OrdinaryTriangleQuotient
open OrdinaryExteriorCityPalette (used load)
open scoped BigOperators

private theorem hits_total (e : Edge) (ts : Tags) : ∑i,hits e ts i=copies e (ts.map Prod.snd) := by
  induction ts with
  | nil => simp [hits,copies]
  | cons t ts ih =>
    obtain ⟨j,f⟩ := t
    simp [hits,copies,Finset.sum_add_distrib,ih]

private theorem hits_cost (owner : Nat → Nat) (e : Edge) (ts : Tags) (i : Fin 5) : 4*hits e ts i≤used owner e ts i := by
  induction ts with
  | nil => exact Nat.le_refl _
  | cons t ts ih =>
    obtain ⟨j,f⟩ := t
    have pay := units_four owner e f
    cases eq : decide (j=i) with
    | false =>
      have ne := of_decide_eq_false eq
      simpa only [hits,used,OrdinaryExteriorLinearPalette.pressure,if_neg ne,Nat.zero_add] using ih
    | true =>
      have same := of_decide_eq_true eq
      simp only [hits,used,OrdinaryExteriorLinearPalette.pressure,if_pos same,id_eq,project,Nat.mul_add] at ih ⊢
      simp only [units,project] at pay
      omega

private theorem parallel_pick (owner : Nat → Nat) (e : Edge) (ts : Tags)
    (room : load owner (ts.map Prod.snd) e≤9+2*copies e (ts.map Prod.snd)) : used owner e ts (pick owner e ts)≤1 := by
  have good : ∃i : Fin 5,used owner e ts i≤1 := by
    by_contra absent
    have each (i : Fin 5) (_ : i∈Finset.univ) : 2+2*hits e ts i≤used owner e ts i := by
      have pay := hits_cost owner e ts i
      have bad : ¬used owner e ts i≤1 := fun h => absent ⟨i,h⟩
      omega
    have limit := Finset.sum_le_sum each
    rw [Finset.sum_add_distrib,←Finset.mul_sum,hits_total,degrees] at limit
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at limit
    omega
  obtain ⟨i,hi⟩ := good
  let pred (j : Fin 5) := decide (used owner e ts j≤1)
  have has : ((List.finRange 5).find? pred).isSome := List.find?_isSome.mpr
    ⟨i,List.mem_finRange i,decide_eq_true hi⟩
  obtain ⟨j,hj⟩ := Option.isSome_iff_exists.mp has
  have chose := List.find?_some hj
  simpa only [pick,show (List.finRange 5).find? (fun j => decide (used owner e ts j≤1))=some j from hj,
    Option.getD_some] using of_decide_eq_true chose

/-- The same greedy city colouring works for a single copy up to load
thirteen, and allows two additional units for each parallel copy. -/
theorem city_parallel (owner : Nat → Nat) (es : List Edge) (loopless : ∀e∈es,owner e.1≠owner e.2)
    (bound : ∀e∈es,load owner es e≤11+2*copies e es) :
    (∀i,OrderedForest ((OrdinaryExteriorCityPalette.color owner es i).map (project owner))) ∧
    (∀i,(endpoints (OrdinaryExteriorCityPalette.color owner es i)).Nodup) := by
  induction es with
  | nil => exact ⟨fun _ => ⟨⟨fun _ => Nat.zero_le _,fun _ sub ne => False.elim (ne (List.sublist_nil.mp sub))⟩,.nil⟩,fun _ => .nil⟩
  | cons e es ih =>
    have tail (f : Edge) (hf : f∈es) : load owner es f≤11+2*copies f es := by
      have lim := bound f (.tail _ hf)
      rw [load_cons,copies] at lim
      have pay := units_four owner f e
      omega
    obtain ⟨forest,nd⟩ := ih (fun f hf => loopless f (.tail _ hf)) tail
    let ts := OrdinaryExteriorCityPalette.paint owner es
    let j := pick owner e ts
    have neq := loopless e (.head _)
    have distinct : e.1≠e.2 := fun h => neq (congrArg owner h)
    have paid : used owner e ts j≤1 := by
      apply parallel_pick
      rw [show ts.map Prod.snd=es from OrdinaryExteriorCityPalette.exact_tags ..]
      have lim := bound e (.head _)
      rw [load_cons,copies] at lim
      have pay := units_four owner e e
      simp only [true_or,if_true,eq_self_iff_true] at lim pay
      omega
    simp only [used,pressure_at,List.map_id_fun,List.map_id,project] at paid
    have first := city_le_block owner e.1 (links ts j)
    have last := city_le_block owner e.2 (links ts j)
    have yes : OrdinaryExteriorCityPalette.color owner (e::es) j=e::links ts j := by
      change links ((j,e)::ts) j=e::links ts j
      simp [links]
    have no (i : Fin 5) (ne : j≠i) : OrdinaryExteriorCityPalette.color owner (e::es) i=links ts i := by
      change links ((j,e)::ts) i=links ts i
      simp [links,ne]
    constructor
    · intro i
      by_cases ji : j=i
      · subst i
        rw [yes,List.map_cons]
        apply extend (forest j) neq
        change fits (degree (owner e.1) ((links ts j).map (project owner))) (degree (owner e.2) ((links ts j).map (project owner)))
        unfold fits
        omega
      · rw [no i ji]; exact forest i
    · intro i
      by_cases ji : j=i
      · subst i
        rw [yes]; change (e.1::e.2::endpoints (links ts j)).Nodup
        exact .cons (by simpa only [List.mem_cons,not_or] using And.intro distinct (fresh e.1 (links ts j) (by omega)))
          (.cons (fresh e.2 (links ts j) (by omega)) (nd j))
      · rw [no i ji]; exact nd i

/-- Each extra parallel copy at the virtual ports buys two additional
units of the incident-degree budget without changing the colouring. -/
theorem correct_parallel (group boss owner : Nat → Nat) (es : List Edge)
    (coherent : ∀u,boss (group u)=owner u) (loopless : ∀e∈es,owner e.1≠owner e.2)
    (bound : let gs := es.map (project group)
      ∀e∈es,load boss gs (project group e)≤11+2*copies (project group e) gs) :
    ((List.finRange 5).flatMap (color group boss es)).Perm es ∧
      (∀i,OrderedForest ((color group boss es i).map (project owner))) ∧
      (∀i,((endpoints (color group boss es i)).map group).Nodup) := by
  let gs := es.map (project group)
  have simple (g : Edge) (hg : g∈gs) : boss g.1≠boss g.2 := by
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hg
    simpa only [project,coherent] using loopless e he
  have room (g : Edge) (hg : g∈gs) : load boss gs g≤11+2*copies g gs := by
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hg
    exact bound e he
  obtain ⟨forests,fresh⟩ := city_parallel boss gs simple room
  exact transfer group boss owner es coherent forests fresh

end OrdinaryExteriorGroupPalette
#print axioms OrdinaryExteriorGroupPalette.correct
#print axioms OrdinaryExteriorGroupPalette.physical_ports
#print axioms OrdinaryExteriorGroupPalette.correct_parallel
