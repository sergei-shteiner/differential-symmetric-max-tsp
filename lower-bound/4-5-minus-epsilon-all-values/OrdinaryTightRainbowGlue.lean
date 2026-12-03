import OrdinaryTwoColors
import Mathlib.Tactic.FinCases
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.Perm.Basic

/-! Glue local paths by a matching on the blocks in each color. Original
cities and literal physical edge occurrences are preserved. -/
namespace OrdinaryTightRainbowGlue
open OrdinaryColors OrdinaryTwoColors PathSplice
variable {B : Type} [DecidableEq B]

/-- Every used block occurs exactly once in this list for a given matching. -/
def owners (owner : Nat → B) (es : List Edge) :=
  es.flatMap (fun e => [owner e.1,owner e.2])

private theorem split_unused (blocks used : List B) (nd : blocks.Nodup)
    (one : used.Nodup) (present : ∀ b∈used, b∈blocks) :
    (used++blocks.filter (·∉used)).Perm blocks := by
  have nd' : (used++blocks.filter (·∉used)).Nodup := by
    refine List.nodup_append.mpr ⟨one,nd.filter _,fun b h g => ?_⟩
    exact (by simpa only [List.mem_filter,decide_eq_true_eq] using g : b∈blocks ∧ b∉used).2 h
  apply (List.perm_ext_iff_of_nodup nd' nd).mpr
  intro b
  simp only [List.mem_append,List.mem_filter,decide_eq_true_eq]
  by_cases hb : b∈used <;> simp [hb,show b∈used → b∈blocks from present b] at *

/-- A matched pair of local paths is joined at its exposed port cities.
Unmatched block paths enter the new forest individually. -/
def glue (blocks : List B) (owner : Nat → B) (row : B → Path Nat) (es : List Edge) : Forest :=
  es.flatMap (fun e => splice e.1 e.2 (row (owner e.1)) (row (owner e.2)) []) ++
    (blocks.filter (·∉owners owner es)).map row

theorem one_color (blocks : List B) (nd : blocks.Nodup) (owner : Nat → B)
    (row : B → Path Nat) (es : List Edge) (one : (owners owner es).Nodup)
    (ready : ∀e∈es, owner e.1∈blocks ∧ owner e.2∈blocks ∧
      endpoint e.1 (row (owner e.1)) ∧ endpoint e.2 (row (owner e.2)) ∧ e.1≤e.2) :
    let f := glue blocks owner row es
    (cities f).Perm (cities (blocks.map row)) ∧
      (classEdges f).Perm (es++classEdges (blocks.map row)) := by
  let used := owners owner es
  let rest := blocks.filter (·∉used)
  let pair (e : Edge) := [owner e.1,owner e.2]
  let joined (e : Edge) := splice e.1 e.2 (row (owner e.1)) (row (owner e.2)) []
  have order : (used++rest).Perm blocks := by
    apply split_unused blocks used nd one
    intro b hb
    obtain ⟨e,he,hb⟩ := List.mem_flatMap.mp hb
    rcases (by simpa using hb : b=owner e.1 ∨ b=owner e.2) with rfl|rfl
    · exact (ready e he).1
    · exact (ready e he).2.1
  have vertex (e : Edge) (he : e∈es) : (cities (joined e)).Perm (cities ((pair e).map row)) :=
    (splice_spec e.1 e.2 _ _ [] _ (ready e he).2.2.1 (ready e he).2.2.2.1 (List.Perm.refl _)).1
  have copy (e : Edge) (he : e∈es) : (classEdges (joined e)).Perm (e :: classEdges ((pair e).map row)) := by
    have result := (splice_spec e.1 e.2 (row (owner e.1)) (row (owner e.2)) [] _ (ready e he).2.2.1
      (ready e he).2.2.2.1 (List.Perm.refl _)).2.1
    have ordered : edge e.1 e.2=e := by simp [edge,Nat.min_eq_left (ready e he).2.2.2.2,Nat.max_eq_right (ready e he).2.2.2.2]
    rw [ordered] at result
    exact result
  have sum (f : Path Nat → List Nat) :
      es.flatMap (fun e => ((pair e).map row).flatMap f)++(rest.map row).flatMap f =
        ((used++rest).map row).flatMap f := by
    simp [used,owners,pair,List.flatMap_map,List.flatMap_assoc,Function.comp_def]
  have sumE :
      es.flatMap (fun e => classEdges ((pair e).map row))++classEdges (rest.map row) =
        classEdges ((used++rest).map row) := by
    simp [used,owners,pair,classEdges,List.flatMap_map,List.flatMap_assoc,Function.comp_def]
  constructor
  · have a := (List.Perm.flatMap_left es vertex).append_right (cities (rest.map row))
    have fin := (order.map row).flatMap_right Path.vertices
    apply List.Perm.trans _ fin
    rw [← sum Path.vertices]
    simpa [glue,joined,rest,used,cities,List.flatMap_assoc] using a
  · have a := (List.Perm.flatMap_left es copy).append_right (classEdges (rest.map row))
    have group : (es.flatMap (fun e => e::classEdges ((pair e).map row))).Perm
        (es ++ es.flatMap (fun e => classEdges ((pair e).map row))) := by
      simpa using (List.map_append_flatMap_perm es id (fun e => classEdges ((pair e).map row))).symm
    have b := a.trans (group.append_right _)
    have fin := ((order.map row).flatMap_right pathEdges).append_left es
    apply List.Perm.trans _ fin
    change (classEdges (glue blocks owner row es)).Perm (es++classEdges ((used++rest).map row))
    rw [← sumE, ← List.append_assoc]
    simpa [glue,joined,rest,used,classEdges,List.flatMap_assoc] using b

private theorem transpose {α β γ : Type} (bs : List α) (cs : List β) (f : α → β → List γ) :
    (cs.flatMap (fun i => bs.flatMap (fun U => f U i))).Perm (bs.flatMap (fun U => cs.flatMap (f U))) := by
  induction bs with
  | nil => simp
  | cons b bs ih =>
    simp only [List.flatMap_cons]
    exact (List.flatMap_append_perm cs (f b) (fun i => bs.flatMap (fun U => f U i))).symm.trans (ih.append_left _)

/-- The five forest lists produced by the actual matching splices. -/
def forests (blocks : List B) (owner : Nat → B) (row : B → Fin 5 → Path Nat) (ext : Fin 5 → List Edge) :
    List Forest := List.ofFn (fun i => glue blocks owner (fun b => row b i) (ext i))

/-- Per-color and total copy certificates for these computed forests. -/
theorem glued_spec (blocks : List B) (nd : blocks.Nodup) (owner : Nat → B)
    (row : B → Fin 5 → Path Nat) (ext : Fin 5 → List Edge) (vs : List Nat)
    (span : ∀i,(cities (blocks.map (fun b => row b i))).Perm vs)
    (one : ∀i,((ext i).flatMap (fun e => [owner e.1,owner e.2])).Nodup)
    (ready : ∀i,∀e∈ext i, owner e.1∈blocks ∧ owner e.2∈blocks ∧
      endpoint e.1 (row (owner e.1) i) ∧ endpoint e.2 (row (owner e.2) i) ∧ e.1≤e.2) :
    let fs i := glue blocks owner (fun b => row b i) (ext i)
    (∀i,(cities (fs i)).Perm vs) ∧
      (∀i,(classEdges (fs i)).Perm (ext i++classEdges (blocks.map (fun b => row b i)))) ∧
      ((forests blocks owner row ext).flatMap classEdges).Perm
        ((List.finRange 5).flatMap ext ++ blocks.flatMap (fun b => (List.finRange 5).flatMap (fun i => pathEdges (row b i)))) := by
  have each i := one_color blocks nd owner (fun b => row b i) (ext i) (one i) (ready i)
  refine ⟨fun i => (each i).1.trans (span i),fun i => (each i).2,?_⟩
  let ids := List.finRange 5
  let localEdges i := classEdges (blocks.map (fun b => row b i))
  have a := List.Perm.flatMap_left ids (fun i _ => (each i).2)
  have b := (List.flatMap_append_perm ids ext localEdges).symm
  have c := transpose blocks ids (fun b i => pathEdges (row b i))
  rw [forests,List.ofFn_eq_map,List.flatMap_map]
  apply (a.trans b).trans
  exact (by simpa [localEdges,classEdges,List.flatMap_map,Function.comp_def] using c.append_left (ids.flatMap ext))

/-- Five global spanning linear forests, with an exact copy certificate for
each color, and a second certificate in external-plus-block order. -/
theorem assemble (blocks : List B) (nd : blocks.Nodup) (owner : Nat → B)
    (row : B → Fin 5 → Path Nat) (ext : Fin 5 → List Edge) (vs : List Nat)
    (span : ∀i,(cities (blocks.map (fun b => row b i))).Perm vs)
    (one : ∀i,((ext i).flatMap (fun e => [owner e.1,owner e.2])).Nodup)
    (ready : ∀i,∀e∈ext i, owner e.1∈blocks ∧ owner e.2∈blocks ∧
      endpoint e.1 (row (owner e.1) i) ∧ endpoint e.2 (row (owner e.2) i) ∧ e.1≤e.2) :
    ∃ fs : Fin 5 → Forest, (∀i,(cities (fs i)).Perm vs) ∧
      (∀i,(classEdges (fs i)).Perm (ext i++classEdges (blocks.map (fun b => row b i)))) ∧
      ((List.ofFn fs).flatMap classEdges).Perm
        ((List.finRange 5).flatMap ext ++ blocks.flatMap (fun b => (List.finRange 5).flatMap (fun i => pathEdges (row b i)))) :=
  ⟨_,glued_spec blocks nd owner row ext vs span one ready⟩

/-- Color buckets partition the original occurrence list, even when
several occurrences have identical endpoints or carry the same color. -/
theorem by_color {E : Type} (occ : List E) (color : E → Fin 5) (port : E → Edge) :
    ((List.finRange 5).flatMap (fun i => (occ.filter (fun t => decide (color t=i))).map port)).Perm
      (occ.map port) := by
  let take (t : E) (i : Fin 5) : List Edge := if color t=i then [port t] else []
  have bucket (i : Fin 5) (xs : List E) :
      (xs.filter (fun t => decide (color t=i))).map port = xs.flatMap (fun t => take t i) := by
    induction xs with
    | nil => rfl
    | cons t xs ih => by_cases same : color t=i <;> simp [same,take,ih,List.filter_cons]
  have single (t : E) : (List.finRange 5).flatMap (take t) = [port t] := by
    change (List.finRange 5).flatMap (fun i => if color t=i then [port t] else [])=_
    generalize color t = k
    fin_cases k <;> rfl
  simp only [bucket]
  have cross := transpose occ (List.finRange 5) take
  simpa only [single,←List.map_eq_flatMap] using cross

/-- The explicit five forests for a list of individually tagged occurrences.
The edge certificate retains the occurrence multiplicities in that list. -/
theorem glue_tagged_spec {E : Type} (blocks : List B) (nd : blocks.Nodup) (owner : Nat → B)
    (row : B → Fin 5 → Path Nat) (occ : List E) (color : E → Fin 5) (port : E → Edge) (vs : List Nat)
    (span : ∀i,(cities (blocks.map (fun b => row b i))).Perm vs)
    (one : ∀i,(((occ.filter (fun t => decide (color t=i))).map port).flatMap (fun e => [owner e.1,owner e.2])).Nodup)
    (ready : ∀ t∈occ, let e := port t; let i := color t
      owner e.1∈blocks ∧ owner e.2∈blocks ∧ endpoint e.1 (row (owner e.1) i) ∧
        endpoint e.2 (row (owner e.2) i) ∧ e.1≤e.2) :
    let ext i := (occ.filter (fun t => decide (color t=i))).map port
    let out := forests blocks owner row ext
    out.length=5 ∧ (∀f∈out,(cities f).Perm vs) ∧ (out.flatMap classEdges).Perm
      (occ.map port ++ blocks.flatMap (fun b => (List.finRange 5).flatMap (fun i => pathEdges (row b i)))) := by
  let ext i := (occ.filter (fun t => decide (color t=i))).map port
  have ok i (e : Edge) (he : e∈ext i) : owner e.1∈blocks ∧ owner e.2∈blocks ∧
      endpoint e.1 (row (owner e.1) i) ∧ endpoint e.2 (row (owner e.2) i) ∧ e.1≤e.2 := by
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp he
    obtain ⟨hm,hc⟩ := List.mem_filter.mp ht
    obtain rfl := decide_eq_true_eq.mp hc
    exact ready t hm
  obtain ⟨spans,_,bag⟩ := glued_spec blocks nd owner row ext vs span one ok
  refine ⟨by simp [forests],?_,bag.trans ((by_color occ color port).append_right _)⟩
  exact List.forall_mem_ofFn_iff.mpr spans

/-- Assemble directly from the colored occurrences, keeping the final
certificate in their original order up to permutation. -/
theorem assemble_tagged {E : Type} (blocks : List B) (nd : blocks.Nodup) (owner : Nat → B)
    (row : B → Fin 5 → Path Nat) (occ : List E) (color : E → Fin 5) (port : E → Edge) (vs : List Nat)
    (span : ∀i,(cities (blocks.map (fun b => row b i))).Perm vs)
    (one : ∀i,(((occ.filter (fun t => decide (color t=i))).map port).flatMap (fun e => [owner e.1,owner e.2])).Nodup)
    (ready : ∀ t∈occ, let e := port t; let i := color t
      owner e.1∈blocks ∧ owner e.2∈blocks ∧ endpoint e.1 (row (owner e.1) i) ∧
        endpoint e.2 (row (owner e.2) i) ∧ e.1≤e.2) :
    ∃ fs : Fin 5 → Forest, (∀i,(cities (fs i)).Perm vs) ∧
      ((List.ofFn fs).flatMap classEdges).Perm
        (occ.map port ++ blocks.flatMap (fun b => (List.finRange 5).flatMap (fun i => pathEdges (row b i)))) := by
  let ext i := (occ.filter (fun t => decide (color t=i))).map port
  obtain ⟨_,spans,bag⟩ := glue_tagged_spec blocks nd owner row occ color port vs span one ready
  refine ⟨fun i => glue blocks owner (fun b => row b i) (ext i),?_,bag⟩
  exact List.forall_mem_ofFn_iff.mp spans

end OrdinaryTightRainbowGlue
#print axioms OrdinaryTightRainbowGlue.assemble
#print axioms OrdinaryTightRainbowGlue.assemble_tagged

#print axioms OrdinaryTightRainbowGlue.glued_spec
#print axioms OrdinaryTightRainbowGlue.glue_tagged_spec
