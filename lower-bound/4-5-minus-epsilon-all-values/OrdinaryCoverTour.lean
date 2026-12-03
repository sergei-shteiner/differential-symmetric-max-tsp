import CenterDistances
import OrdinaryColors
import OrdinaryCoverGadgets

namespace OrdinaryCoverTour
open OrdinaryColors OrdinaryCoverGadgets PathSplice

/-- Position in a tour cut at a city outside the kite. -/
def position (i : Nat) : List Nat → Nat
  | [] => 0
  | x :: xs => if i = x then 0 else position i xs + 1

private theorem index_injective (xs : List Nat) (i j : Nat) (hi : i ∈ xs) (hj : j ∈ xs)
    (eq : position i xs = position j xs) : i = j := by
  induction xs with
  | nil => simp at hi
  | cons a xs ih =>
    by_cases ia : i = a <;> by_cases ja : j = a <;> simp [position,ia,ja] at eq
    · exact ia.trans ja.symm
    · exact ih ((List.mem_cons.mp hi).resolve_left ia) ((List.mem_cons.mp hj).resolve_left ja) eq

private theorem unordered {i j a b : Nat} (h : edge i j = edge a b) :
    (i=a ∧ j=b) ∨ (i=b ∧ j=a) := by
  have x := congrArg Prod.fst h
  have y := congrArg Prod.snd h
  dsimp only [edge] at x y
  by_cases ij : i ≤ j <;> by_cases ab : a ≤ b <;>
    simp [Nat.min_def,Nat.max_def,ij,ab] at x y <;> omega

private theorem membership (a : Nat) (xs : List Nat) (endCity i j : Nat)
    (outside : i ≠ endCity ∧ j ≠ endCity) (h : edge i j ∈ walkEdges a xs endCity) :
    i ∈ a :: xs ∧ j ∈ a :: xs := by
  induction xs generalizing a with
  | nil =>
    have eq := unordered (List.mem_singleton.mp h)
    rcases eq with ⟨_,e⟩ | ⟨e,_⟩
    · exact False.elim (outside.2 e)
    · exact False.elim (outside.1 e)
  | cons b xs ih =>
    rcases List.mem_cons.mp h with e|e
    · rcases unordered e with ⟨qi,qj⟩ | ⟨qi,qj⟩ <;> simp [qi,qj]
    · obtain ⟨x,y⟩ := ih b e
      exact ⟨List.mem_cons_of_mem _ x,List.mem_cons_of_mem _ y⟩

theorem ranked_edge (a : Nat) (xs : List Nat) (endCity i j : Nat)
    (distinct : (a :: xs).Nodup) (outside : i ≠ endCity ∧ j ≠ endCity)
    (hit : edge i j ∈ walkEdges a xs endCity) :
    consecutive (position i (a :: xs)) (position j (a :: xs)) := by
  induction xs generalizing a with
  | nil =>
    rcases unordered (List.mem_singleton.mp hit) with ⟨_,h⟩|⟨h,_⟩
    · exact False.elim (outside.2 h)
    · exact False.elim (outside.1 h)
  | cons b xs ih =>
    obtain ⟨away,tail⟩ := List.nodup_cons.mp distinct
    rcases List.mem_cons.mp hit with e|e
    · have ab : a ≠ b := fun eq => away (by simp [eq])
      rcases unordered e with ⟨qi,qj⟩ | ⟨qi,qj⟩ <;> simp [consecutive,position,qi,qj,Ne.symm ab]
    · have t := ih b tail e
      obtain ⟨x,y⟩ := membership b xs endCity i j outside e
      have ia : i ≠ a := by intro q; exact away (q ▸ x)
      have ja : j ≠ a := by intro q; exact away (q ▸ y)
      change consecutive (if i=a then 0 else position i (b::xs)+1) (if j=a then 0 else position j (b::xs)+1)
      rw [if_neg ia,if_neg ja]
      unfold consecutive at t ⊢
      omega

/-- Rotating a cyclic list preserves its undirected edge multiplicities.
This equality is used to cut a Hamiltonian tour at an outside city. -/
private theorem arc_split (a b z : Nat) (xs ys : List Nat) :
    walkEdges a (xs ++ b :: ys) z = walkEdges a xs b ++ walkEdges b ys z := by
  induction xs generalizing a with
  | nil => rfl
  | cons x xs ih => exact congrArg (List.cons (edge a x)) (ih x)

def cycleEdges : List Nat → List Edge
  | [] => []
  | a :: xs => walkEdges a xs a

theorem cut_at (tour : List Nat) (anchor : Nat) (inside : anchor ∈ tour) :
    ∃ tail, (anchor :: tail).Perm tour ∧ (walkEdges anchor tail anchor).Perm (cycleEdges tour) := by
  obtain ⟨l,r,eq⟩ := List.append_of_mem inside
  refine ⟨r++l,?_,?_⟩
  · rw [eq]; exact List.perm_append_comm (l₁ := anchor :: r) (l₂ := l)
  · rw [eq]; cases l with
    | nil => simp [cycleEdges]
    | cons a l =>
      change (walkEdges anchor (r ++ a :: l) anchor).Perm (walkEdges a (l ++ anchor :: r) a)
      rw [arc_split,arc_split]; exact List.perm_append_comm

/-- Any proper city subset admits one rank order in which every tour edge
induced by the subset is a pair of adjacent ranks. -/
theorem ranks_outside (tour : List Nat) (nodup : tour.Nodup) (anchor : Nat) (mem : anchor ∈ tour) :
    ∃ rank : Nat → Nat,
      (∀ i ∈ tour, ∀ j ∈ tour, rank i = rank j → i = j) ∧
      (∀ i j, i ≠ anchor → j ≠ anchor → edge i j ∈ cycleEdges tour →
        consecutive (rank i) (rank j)) := by
  obtain ⟨tail,perm,arcPerm⟩ := cut_at tour anchor mem
  exact ⟨fun i => position i (anchor :: tail),
    fun i hi j hj eq => index_injective _ _ _ (perm.mem_iff.mpr hi) (perm.mem_iff.mpr hj) eq,
    fun i j ia ja h => ranked_edge anchor tail anchor i j (perm.nodup_iff.mpr nodup)
      ⟨ia,ja⟩ (arcPerm.mem_iff.mpr h)⟩

def used (tour : List Nat) (i j : Nat) : Bool :=
  (cycleEdges tour).any (fun e => e == edge i j)

theorem used_iff (tour : List Nat) (i j : Nat) : used tour i j = true ↔ edge i j ∈ cycleEdges tour := by
  simp [used,List.any_eq_true]

private theorem outside (tour localCities : List Nat) (simple : tour.Nodup)
    (lt : localCities.length < tour.length) : ∃ v ∈ tour, v ∉ localCities := by
  by_cases h : ∀ i ∈ tour, i ∈ localCities
  · have := CenterDistances.fits tour localCities simple h; omega
  · classical
    by_cases found : ∃ v ∈ tour, v ∉ localCities
    · exact found
    · exact False.elim (h (fun v hv => by
        by_cases present : v ∈ localCities
        · exact present
        · exact False.elim (found ⟨v,hv,present⟩)))


def triangleSelection (tour : List Nat) (a b c : Nat) :=
  triangleMask (used tour a b) (used tour a c) (used tour b c)

/-- A Hamiltonian tour on a strictly larger vertex set lifts on this triangle gadget. -/
theorem triangle_linear (tour : List Nat) (simple : tour.Nodup) (size : 3 < tour.length)
    (a b c : Nat) :
    let mask := triangleSelection tour a b c
    mask < 2^(edges .triangle).length ∧ linear .triangle mask = true := by
  obtain ⟨v,hv,out⟩ := outside tour [a,b,c] simple size
  obtain ⟨r,inject,adj⟩ := ranks_outside tour simple v hv
  have off (i) (hi : i ∈ [a,b,c]) : i ≠ v := fun eq => out (eq ▸ hi)
  have h := triangle_from_order (r a) (r b) (r c)
    (used tour a b) (used tour a c) (used tour b c)
    (fun taken => adj a b (off _ (by simp)) (off _ (by simp)) ((used_iff ..).mp taken))
    (fun taken => adj a c (off _ (by simp)) (off _ (by simp)) ((used_iff ..).mp taken))
    (fun taken => adj b c (off _ (by simp)) (off _ (by simp)) ((used_iff ..).mp taken))
  exact h

theorem triangle_lift (tour : List Nat) (simple : tour.Nodup) (size : 3 < tour.length)
    (a b c : Nat) :
    let mask := triangleSelection tour a b c
    check .triangle (extend .triangle mask) = true := by
  have h := triangle_linear tour simple size a b c
  exact extend_valid .triangle _ h.1 h.2

def squareSelection (tour : List Nat) (a b c d : Nat) :=
  squareMask (used tour a b) (used tour b c) (used tour c d) (used tour d a) (used tour a c) (used tour b d)

/-- A Hamiltonian tour on a strictly larger vertex set lifts on this square gadget. -/
theorem square_linear (tour : List Nat) (simple : tour.Nodup) (size : 4 < tour.length)
    (a b c d : Nat) (members : ∀ v ∈ [a,b,c,d], v ∈ tour) (distinct : [a,b,c,d].Nodup) :
    let mask := squareSelection tour a b c d
    mask < 2^(edges .square).length ∧ linear .square mask = true := by
  obtain ⟨v,hv,out⟩ := outside tour [a,b,c,d] simple size
  obtain ⟨r,inject,adj⟩ := ranks_outside tour simple v hv
  have off (i) (hi : i ∈ [a,b,c,d]) : i ≠ v := fun eq => out (eq ▸ hi)
  have sep (i) (hi : i ∈ [a,b,c,d]) (j) (hj : j ∈ [a,b,c,d]) (ne : i ≠ j) : r i ≠ r j :=
    fun eq => ne (inject i (members i hi) j (members j hj) eq)
  simp only [List.nodup_cons,List.mem_cons,List.mem_singleton,List.not_mem_nil] at distinct
  have h := square_from_order (r a) (r b) (r c) (r d)
    (used tour a b) (used tour b c) (used tour c d) (used tour d a) (used tour a c) (used tour b d)
    (sep a (by simp) b (by simp) (by omega)) (sep a (by simp) c (by simp) (by omega)) (sep a (by simp) d (by simp) (by omega)) (sep b (by simp) c (by simp) (by omega)) (sep b (by simp) d (by simp) (by omega)) (sep c (by simp) d (by simp) (by omega))
    (fun taken => adj a b (off _ (by simp)) (off _ (by simp)) ((used_iff ..).mp taken))
    (fun taken => adj b c (off _ (by simp)) (off _ (by simp)) ((used_iff ..).mp taken))
    (fun taken => adj c d (off _ (by simp)) (off _ (by simp)) ((used_iff ..).mp taken))
    (fun taken => adj d a (off _ (by simp)) (off _ (by simp)) ((used_iff ..).mp taken))
    (fun taken => adj a c (off _ (by simp)) (off _ (by simp)) ((used_iff ..).mp taken))
    (fun taken => adj b d (off _ (by simp)) (off _ (by simp)) ((used_iff ..).mp taken))
  exact h

theorem square_lift (tour : List Nat) (simple : tour.Nodup) (size : 4 < tour.length)
    (a b c d : Nat) (members : ∀ v ∈ [a,b,c,d], v ∈ tour) (distinct : [a,b,c,d].Nodup) :
    let mask := squareSelection tour a b c d
    check .square (extend .square mask) = true := by
  have h := square_linear tour simple size a b c d members distinct
  exact extend_valid .square _ h.1 h.2

private theorem support (x : Nat) (xs : List Nat) (last i j : Nat)
    (h : edge i j ∈ walkEdges x xs last) :
    i ∈ x :: xs ++ [last] ∧ j ∈ x :: xs ++ [last] := by
  induction xs generalizing x with
  | nil => rcases unordered (List.mem_singleton.mp h) with ⟨a,b⟩|⟨a,b⟩ <;> simp [a,b]
  | cons y ys ih =>
    rcases List.mem_cons.mp h with e|e
    · rcases unordered e with ⟨a,b⟩|⟨a,b⟩ <;> simp [a,b]
    · obtain ⟨a,b⟩ := ih y e
      exact ⟨List.mem_cons_of_mem _ a,List.mem_cons_of_mem _ b⟩

private theorem simple_walk (x : Nat) (xs : List Nat) (z : Nat)
    (nd : (x :: xs ++ [z]).Nodup) : (walkEdges x xs z).Nodup := by
  induction xs generalizing x with
  | nil => simp [walkEdges]
  | cons y ys ih =>
    obtain ⟨head,tail⟩ := List.nodup_cons.mp nd
    exact List.nodup_cons.mpr ⟨fun h => head (support y ys z x y h).1,ih y tail⟩

/-- On at least three distinct cities, each undirected edge occurs only once,
including the closing edge. -/
theorem simple_cycle (tour : List Nat) (nd : tour.Nodup) (size : 3 ≤ tour.length) :
    (cycleEdges tour).Nodup := by
  match tour with
  | [] | [_] | [_,_] => simp at size
  | a :: b :: c :: rest =>
    have tail := (List.nodup_cons.mp nd).2
    have nd' : ((b::c::rest) ++ [a]).Nodup := (List.perm_append_comm (l₁ := [a])
      (l₂ := b::c::rest)).nodup_iff.mp nd
    have ba := (List.nodup_cons.mp nd').1
    have ac : a ≠ c := fun h => (List.nodup_cons.mp nd).1 (by simp [h])
    have ab : a ≠ b := fun h => (List.nodup_cons.mp nd).1 (by simp [h])
    refine List.nodup_cons.mpr ⟨?_,simple_walk b (c::rest) a nd'⟩
    intro hit
    rcases List.mem_cons.mp hit with first|other
    · have h := unordered first; omega
    · exact ba (support c rest a a b other).2

end OrdinaryCoverTour

#print axioms OrdinaryCoverTour.ranked_edge
#print axioms OrdinaryCoverTour.cut_at
#print axioms OrdinaryCoverTour.ranks_outside

#print axioms OrdinaryCoverTour.used_iff
#print axioms OrdinaryCoverTour.triangle_lift
#print axioms OrdinaryCoverTour.square_lift

#print axioms OrdinaryCoverTour.simple_cycle
#print axioms OrdinaryCoverTour.triangle_linear
#print axioms OrdinaryCoverTour.square_linear
