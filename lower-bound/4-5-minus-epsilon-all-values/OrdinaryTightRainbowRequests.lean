import OrdinarySourceTightQuotient
import OrdinarySourceTightPacking
import OrdinarySourceTightBoundary

/-! Port requests read from the actual colored connecting edge copies.
Only one edge of a color may meet a block. Each request is charged to
one of its physical occurrences in the external bag. -/
namespace OrdinaryTightRainbowRequests
open OrdinarySourceTightPacking OrdinarySourceTightQuotient OrdinarySourceForestDensity
  OrdinarySourceTightSets OrdinarySourceOrientation OrdinaryColors Finset
variable {n : Nat}
abbrev Palette := Fin 5 → List Edge

def around (U : Finset (Fin n)) (es : List Edge) :=
  es.filter (fun e => decide (e.1∈labels U ∨ e.2∈labels U))

def requests (U : Finset (Fin n)) (ext : Palette) :=
  univ.filter (fun i => (around U (ext i)).length≠0)

def site (U : Finset (Fin n)) (ext : Palette) (i : Fin 5) :=
  let e := (around U (ext i)).headD (0,0)
  if e.1∈labels U then e.1 else e.2

private theorem first_mem {α} (es : List α) (fallback : α) (pos : es.length≠0) : es.headD fallback∈es := by
  cases es with
  | nil => contradiction
  | cons a t => exact List.mem_cons_self ..

private theorem chosen {U : Finset (Fin n)} {ext : Palette} {i} (hi : i∈requests U ext) :
    let e := (around U (ext i)).headD (0,0)
    e∈ext i ∧ (e.1∈labels U ∨ e.2∈labels U) :=
  let h := List.mem_filter.mp (first_mem _ _ (mem_filter.mp hi).2)
  ⟨h.1,of_decide_eq_true h.2⟩

theorem at_block {U : Finset (Fin n)} {ext : Palette} {i} (hi : i∈requests U ext) :
    site U ext i∈towns U := by
  apply (towns_mem ..).mpr
  have ends := (chosen hi).2
  unfold site; dsimp only; split <;> tauto

theorem read_port {U : Finset (Fin n)} {ext : Palette} {i : Fin 5} {e : Edge} {v : Nat}
    (one : (around U (ext i)).length≤1) (he : e∈ext i) (onBlock : v∈labels U)
    (endp : v=e.1 ∨ v=e.2) (external : ¬(e.1∈labels U ∧ e.2∈labels U)) :
    i∈requests U ext ∧ site U ext i=v := by
  have inside : e.1∈labels U ∨ e.2∈labels U := by rcases endp with rfl|rfl <;> tauto
  have has : e∈around U (ext i) := List.mem_filter.mpr ⟨he,decide_eq_true inside⟩
  have eq : around U (ext i)=[e] := by
    cases t : around U (ext i) with
    | nil => simp [t] at has
    | cons a tl =>
      cases tl with
      | nil => simp [t] at has; rw [has]
      | cons b tl => simp [t] at one
  constructor
  · exact mem_filter.mpr ⟨mem_univ _,by simp [eq]⟩
  · unfold site; rw [eq]; dsimp only [List.headD]
    rcases endp with rfl|rfl <;> split <;> tauto

private theorem sum_bound (s : Finset (Fin 5)) (f : Fin 5 → Nat) (pay : ∀i∈s,1≤f i) :
    s.card≤((List.finRange 5).map f).sum := by
  rw [←List.ofFn_eq_map,List.sum_ofFn]
  calc
    _ = ∑ _i∈s,(1:Nat) := by simp
    _ ≤ ∑i∈s,f i := sum_le_sum pay
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.zero_le _)

private theorem counts (U : Finset (Fin n)) (ext : Palette) (v : Nat) :
    ((requests U ext).filter (fun i => site U ext i=v)).card ≤
    (endpoints ((List.finRange 5).flatMap ext)).count v := by
  let f := fun i => (endpoints (ext i)).count v
  have val (xs : List (Fin 5)) : (endpoints (xs.flatMap ext)).count v=(xs.map f).sum := by
    induction xs with
    | nil => rfl
    | cons i xs ih => simpa only [List.flatMap_cons,endpoints,List.flatMap_append,List.count_append,List.map_cons,List.sum_cons] using congrArg (f i+·) ih
  rw [val]
  apply sum_bound
  intro i hi
  obtain ⟨req,same⟩ := mem_filter.mp hi
  let e := (around U (ext i)).headD (0,0)
  have he : e∈ext i := (chosen req).1
  have either : v=e.1 ∨ v=e.2 := by rw [←same]; unfold site; dsimp only; split <;> simp [e]
  apply List.count_pos_iff.mpr
  exact List.mem_flatMap.mpr ⟨e,he,by simpa using either⟩

private theorem outside (U : Finset (Fin n)) (B : Family n) (hu : U∈B) (e : Edge) (yes : crosses B e) :
    ¬(e.1∈labels U ∧ e.2∈labels U) := fun both => yes.2 ⟨U,hu,both⟩

private theorem mono_filter {α} (es : List α) (p q : α → Bool) (imp : ∀e,p e=true → q e=true) :
    (es.filter p).length≤(es.filter q).length := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    cases a : p e <;> cases b : q e <;> simp [List.filter_cons,a,b] <;> first | omega | have h := imp e a; simp [b] at h

theorem slots (U : Finset (Fin n)) (B : Family n) (hu : U∈B) (H : List Edge) (ext : Palette)
    (bill : ((List.finRange 5).flatMap ext).Perm (connecting B H)) :
    (requests U ext).card≤boundary (labels U) H := by
  let f := fun i => (around U (ext i)).length
  have room := sum_bound (requests U ext) f (fun i hi => Nat.pos_of_ne_zero (mem_filter.mp hi).2)
  have val (xs : List (Fin 5)) : (around U (xs.flatMap ext)).length=(xs.map f).sum := by
    induction xs with
    | nil => rfl
    | cons i xs ih => simpa only [List.flatMap_cons,around,List.filter_append,List.length_append,List.map_cons,List.sum_cons] using congrArg (f i+·) ih
  rw [←val] at room
  have hit := room.trans_eq ((bill.filter _).length_eq : (around U _).length=(around U (connecting B H)).length)
  apply hit.trans
  unfold connecting boundary; rw [List.filter_filter]
  apply mono_filter
  intro e he
  simp only [Bool.and_eq_true,decide_eq_true_eq] at he ⊢
  have no := outside U B hu e he.2
  tauto

/-- Adding the number of external requests at v to the inside degree
never exceeds v's original degree in H, with each parallel copy counted. -/
theorem charge (U : Finset (Fin n)) (B : Family n) (hu : U∈B) (v : Nat)
    (H : List Edge) (ext : Palette) (bill : ((List.finRange 5).flatMap ext).Perm (connecting B H)) :
    ((requests U ext).filter (fun i => site U ext i=v)).card+
      (endpoints (H.filter (OrdinarySourceTightPacking.inside U))).count v ≤ (endpoints H).count v := by
  let p := fun e => decide (crosses B e)
  let q := OrdinarySourceTightPacking.inside U
  have dis (e : Edge) (he : p e=true) : q e=false :=
    decide_eq_false (outside U B hu e (of_decide_eq_true he))
  have order := (filters_union H p q dis).flatMap_right (fun e => [e.1,e.2])
  have all := ((List.filter_append_perm (fun e => p e || q e) H).flatMap_right (fun e => [e.1,e.2])).count_eq v
  rw [List.flatMap_append,List.count_append] at all
  have bound := (order.count_eq v).le.trans ((Nat.le_add_right _ _).trans all.le)
  have out := (bill.flatMap_right (fun e => [e.1,e.2])).count_eq v
  change (endpoints ((List.finRange 5).flatMap ext)).count v=(endpoints (connecting B H)).count v at out
  have charged := (counts U ext v).trans_eq out
  simp only [List.flatMap_append,List.count_append] at bound
  change (endpoints (connecting B H)).count v + (endpoints (H.filter q)).count v ≤ (endpoints H).count v at bound
  exact (Nat.add_le_add_right charged _).trans bound

end OrdinaryTightRainbowRequests
#print axioms OrdinaryTightRainbowRequests.read_port
#print axioms OrdinaryTightRainbowRequests.slots
#print axioms OrdinaryTightRainbowRequests.charge
