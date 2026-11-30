import WheelHybrid
import TourReduction
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.OfFn

/-! Label the three positions in every XOR equation by the contact copies.
A regular source formula provides the labelling by independently enumerating
the positions belonging to each source variable. -/
namespace WheelCopies
open Finset WheelProofCuts WheelProofMatching HybridRounding TourReduction
variable {I : Type} [Fintype I] [DecidableEq I] {n X E : ℕ}
abbrev markType (a : Arcs I n) := ↥a.marks
abbrev slot (E : ℕ) := Fin E × Fin 3
abbrev node (X : ℕ) (I : Type) (n : ℕ) := Fin X × WheelHybrid.Node I n

noncomputable def layout (a : Arcs I n) (owner : slot E → Fin X)
    (regular : ∀ x, Fintype.card {s : slot E // owner s=x} = a.marks.card) :
    slot E ≃ Fin X × markType a :=
  (Equiv.sigmaFiberEquiv owner).symm.trans
    ((Equiv.sigmaCongrRight (fun x =>
      Fintype.equivOfCardEq (show Fintype.card {s : slot E // owner s=x} =
        Fintype.card (markType a) by rw [regular]; simp [markType]))).trans
      (Equiv.sigmaEquivProd (Fin X) (markType a)))

theorem layout_owner (a : Arcs I n) (owner : slot E → Fin X) (h) (s : slot E) :
    (layout a owner h s).1=owner s := rfl

def tagWheel (w : Wheel V) (x : Fin X) : Wheel (Fin X × V) :=
  ⟨w.contacts.map (fun t => (x,t)), w.edges.map (fun e => ((x,e.1),(x,e.2)))⟩

theorem tag_expands (w : Wheel V) (x : Fin X) (hw : Expands w) : Expands (tagWheel w x) := by
  intro v
  simpa [tagWheel, changedTo,disagreements,count, List.map_map,Function.comp_def] using hw (fun u => v (x,u))

def label (a : Arcs I n) (s : Fin X × markType a) : node X I n := (s.1,.inr s.2.val)

theorem label_inj (a : Arcs I n) : Function.Injective (label (X := X) a) := by
  rintro ⟨x,i⟩ ⟨y,j⟩ h
  simpa [label, Subtype.ext_iff] using h

def clauseOf (v : slot E → V) (rhs : Fin E → Bool) (i : Fin E) : Clause V :=
  ⟨v (i,0),v (i,1),v (i,2),rhs i⟩

noncomputable def each (E : ℕ) := (univ : Finset (Fin E)).toList

private theorem triples (v : slot E → V) (rhs : Fin E → Bool) (i : Fin E) :
    occurrences (clauseOf v rhs i) = (List.ofFn (fun j : Fin 3 => v (i,j))) := rfl

private theorem flatten_nodup {A B : Type} [Fintype A] [DecidableEq A]
    (f : A → List B) (hf : ∀ x, (f x).Nodup) (hd : ∀ x y, x≠y → List.Disjoint (f x) (f y)) :
    (univ.toList.flatMap f).Nodup := by
  rw [List.nodup_flatMap]
  exact ⟨fun a _ => hf a, (Finset.nodup_toList (univ : Finset A)).imp (fun {x y} ne => hd x y ne)⟩

private theorem all_layout (a : Arcs I n) (l : slot E ≃ Fin X × markType a) (rhs : Fin E → Bool)
    (π : Equiv.Perm (Slots n)) :
    (((each E).map (clauseOf (label a ∘ l) rhs)).flatMap occurrences).Perm
      (((each X).map (tagWheel (WheelHybrid.wheel a π))).flatMap Wheel.contacts) := by
  classical
  simp only [List.flatMap_map,Function.comp_def,triples]
  let f := label a ∘ l
  have inj : Function.Injective f := (label_inj a).comp l.injective
  apply List.perm_of_nodup_nodup_toFinset_eq
  · apply flatten_nodup
    · intro i
      apply List.nodup_ofFn_ofInjective
      intro j k h
      exact congrArg Prod.snd (inj h)
    · intro x y ne v hx hy
      obtain ⟨i,hi⟩ := (List.mem_ofFn _ _).mp hx
      obtain ⟨j,hj⟩ := (List.mem_ofFn _ _).mp hy
      exact ne (congrArg Prod.fst (inj (hi.trans hj.symm)))
  · apply flatten_nodup
    · intro x
      simp only [tagWheel,WheelHybrid.wheel,List.map_map]
      apply List.Nodup.map _ (Finset.nodup_toList _)
      exact fun i j h => Sum.inr.inj (congrArg Prod.snd h)
    · intro x y ne v hx hy
      obtain ⟨u,_,rfl⟩ := List.mem_map.mp hx
      obtain ⟨_,_,eq⟩ := List.mem_map.mp hy
      exact ne (congrArg Prod.fst eq).symm
  · ext v
    simp only [List.mem_toFinset]
    simp only [each,List.mem_flatMap,Finset.mem_toList,Finset.mem_univ,true_and,List.mem_ofFn,
      tagWheel, WheelHybrid.wheel, List.mem_map]
    constructor
    · rintro ⟨x,i,hi⟩
      let u := l (x,i)
      exact ⟨u.1,.inr u.2.val,⟨u.2.val,u.2.property,rfl⟩,hi⟩
    · rintro ⟨x,u,⟨j,hj,rfl⟩,rfl⟩
      let s := l.symm (x,⟨j,hj⟩)
      exact ⟨s.1,s.2,congrArg (label a) (l.apply_symm_apply _)⟩
/-- Every regular source layout has disjoint expanding copies and exactly one
ternary occurrence per marked contact. -/
noncomputable def hybrid (a : Arcs I n) (π : Equiv.Perm (Slots n))
    (hw : Expands (WheelHybrid.wheel a π)) (owner : slot E → Fin X)
    (regular : ∀ x, Fintype.card {s : slot E // owner s=x}=a.marks.card)
    (rhs : Fin E → Bool) : Hybrid (node X I n) (Fin X) where
  clauses := (each E).map (clauseOf (label a ∘ layout a owner regular) rhs)
  vars := each X
  owner := Prod.fst
  wheel := tagWheel (WheelHybrid.wheel a π)
  sameOwner := by intro x hx e he; obtain ⟨i,_,rfl⟩ := List.mem_map.mp he; rfl
  contactOwner := by intro x hx v hv; obtain ⟨i,_,rfl⟩ := List.mem_map.mp hv; rfl
  occurrencesOnce := all_layout a _ rhs π
  expands := fun x _ => tag_expands _ x hw

theorem source_eq (a : Arcs I n) (π : Equiv.Perm (Slots n)) (hw) (owner : slot E → Fin X)
    (reg : ∀ x, Fintype.card {s : slot E // owner s=x}=a.marks.card) (rhs) (v : Fin X → Bool) :
    faults (hybrid a π hw owner reg rhs) v =
      count (unsat v) ((each E).map (clauseOf owner rhs)) := by
  simp only [faults, hybrid,List.map_map]
  rfl

theorem occurrence_count (a : Arcs I n) (owner : slot E → Fin X)
    (reg : ∀ x, Fintype.card {s : slot E // owner s=x}=a.marks.card) :
    a.marks.card*X=3*E := by
  have h := Fintype.card_congr (layout a owner reg)
  simpa [slot, markType,Nat.mul_comm] using h.symm

theorem wheel_edges (a : Arcs I n) (π : Equiv.Perm (Slots n)) :
    (WheelHybrid.wheel a π).edges.length = Fintype.card I + a.marks.card + n := by
  classical
  have lengths (i : I) : (WheelHybrid.edgesAt a i).length = 1 + (if i ∈ a.marks then 1 else 0) := by
    by_cases m : i ∈ a.marks <;> simp [WheelHybrid.edgesAt,m]
  have flat : ∀ xs : List I, (xs.flatMap (WheelHybrid.edgesAt a)).length =
      (xs.map (fun i => 1 + (if i ∈ a.marks then 1 else 0))).sum := by
    intro xs
    induction xs with
    | nil => rfl
    | cons i xs ih => simp [ih,lengths,Nat.add_assoc]
  have sumlengths : (univ.toList.map (fun i : I => 1 + (if i ∈ a.marks then 1 else 0))).sum =
      Fintype.card I + a.marks.card := by
    rw [Finset.sum_to_list,Finset.sum_add_distrib]
    simp
  simp [WheelHybrid.wheel,flat,sumlengths]

end WheelCopies
