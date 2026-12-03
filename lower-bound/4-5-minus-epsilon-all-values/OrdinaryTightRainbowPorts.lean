import OrdinaryTwoColors
import Mathlib.Combinatorics.Hall.Finite

/-! Arrange five local Hamiltonian paths on a triangle or square so every
requested color exposes its prescribed city. At most one city is requested
per color; different colors may request the same city. -/
namespace OrdinaryTightRainbowPorts
open Finset PathSplice OrdinaryColors OrdinaryTwoColors

private instance decEnd (v : Nat) (p : Path Nat) : Decidable (endpoint v p) :=
  inferInstanceAs (Decidable (v=p.first ∨ v=p.last))

private theorem counted_edge (a b v : Nat) :
    [(edge a b).1,(edge a b).2].count v = [a,b].count v := by
  rcases Nat.le_total a b with h|h
  · simp [edge,Nat.min_eq_left h,Nat.max_eq_right h]
  · simpa only [edge,Nat.min_eq_right h,Nat.max_eq_left h] using
      (List.Perm.swap a b []).count_eq (a:=v)

private theorem walked (a : Nat) (xs : List Nat) (z v : Nat) :
    (endpoints (walkEdges a xs z)).count v=[a,z].count v+2*xs.count v := by
  induction xs generalizing a with
  | nil => simpa [walkEdges,endpoints] using counted_edge a z v
  | cons x xs ih =>
    change ([(edge a x).1,(edge a x).2]++endpoints (walkEdges x xs z)).count v = _
    rw [List.count_append,counted_edge,ih]
    simp only [List.count_cons,List.count_nil,beq_iff_eq]
    omega

private theorem path_count (p : Path Nat) (v : Nat) (span : p.vertices.Nodup)
    (len : 2≤p.vertices.length) (mem : v∈p.vertices) :
    (endpoints (pathEdges p)).count v + (if endpoint v p then 1 else 0) = 2 := by
  have one := List.count_eq_one_of_mem span mem
  cases p with
  | single a => simp [Path.vertices,Path.first,Path.tail] at len
  | chain a xs z =>
    change (a::(xs++[z])).Nodup at span
    have ne : a≠z := by intro eq; exact (List.nodup_cons.mp span).1 (by simp [eq])
    change (a::(xs++[z])).count v = 1 at one
    simp only [List.count_cons,List.count_append,List.count_nil,beq_iff_eq] at one
    change (endpoints (walkEdges a xs z)).count v + (if v=a ∨ v=z then 1 else 0) = 2
    rw [walked]
    have flip : (v=a ∨ v=z) ↔ (a=v ∨ z=v) := or_congr eq_comm eq_comm
    simp only [flip,List.count_cons,List.count_nil,beq_iff_eq]
    by_cases av : a=v <;> by_cases zv : z=v <;>
      simp only [av,zv,if_true,if_false,true_or,false_or,or_true,or_false] at one ⊢ <;> omega

private def choices (row : Fin 5 → Path Nat) (v : Nat) : Finset (Fin 5) :=
  univ.filter (fun i => endpoint v (row i))

private theorem degree_colors (row : Fin 5 → Path Nat) (vs : List Nat) (nd : vs.Nodup)
    (len : 2≤vs.length) (span : ∀j,(row j).vertices.Perm vs) (v : Nat) (mem : v∈vs) :
    (endpoints ((List.finRange 5).flatMap (fun j => pathEdges (row j)))).count v+
      (choices row v).card=10 := by
  have each (j : Fin 5) := path_count (row j) v ((span j).nodup_iff.mpr nd)
    (by simpa only [(span j).length_eq] using len) ((span j).mem_iff.mpr mem)
  have count (js : List (Fin 5)) :
      (endpoints (js.flatMap (fun j => pathEdges (row j)))).count v+
        (js.filter (fun j => decide (endpoint v (row j)))).length=2*js.length := by
    induction js with
    | nil => rfl
    | cons j js ih =>
      have one := each j
      simp only [List.flatMap_cons,endpoints,List.flatMap_append,List.count_append,List.length_cons] at *
      by_cases e : endpoint v (row j) <;> simp [e] at * <;> omega
  have same : ((List.finRange 5).filter (fun j => decide (endpoint v (row j)))).toFinset=choices row v := by
    ext j; simp [choices]
  rw [←same,List.toFinset_card_of_nodup ((List.nodup_finRange _).filter _)]
  simpa using count (List.finRange 5)

private theorem triangle_two (p : Path Nat) (v w : Nat) (v_mem : v∈p.vertices)
    (w_mem : w∈p.vertices) (ne : v≠w) (len : p.vertices.length=3) :
    endpoint v p ∨ endpoint w p := by
  cases p with
  | single a => simp [Path.vertices,Path.first,Path.tail] at len
  | chain a xs b =>
    have l : xs.length=1 := by simp [Path.vertices,Path.first,Path.tail] at len; omega
    cases xs with
    | nil => simp at l
    | cons x xs =>
      have nils : xs=[] := List.length_eq_zero.mp (by simpa using l)
      subst xs
      simp [Path.vertices,Path.first,Path.tail] at v_mem w_mem
      simp only [endpoint,Path.first,Path.last]
      rcases v_mem with h|h|h <;> rcases w_mem with g|g|g <;> first | exact (ne (h.trans g.symm)).elim | tauto

/-- All five local paths are retained with a permutation of their colors.
The degree hypothesis counts external requests and all internal edge copies
at the same physical city. -/
theorem assign (vs : List Nat) (row : Fin 5 → Path Nat) (nd : vs.Nodup)
    (span : ∀j,(row j).vertices.Perm vs) (requested : Finset (Fin 5)) (site : Fin 5 → Nat)
    (small : vs.length=3 ∨ (vs.length=4 ∧ requested.card≤2))
    (location : ∀i∈requested,site i∈vs)
    (degree : ∀i∈requested, (requested.filter (fun j => site j=site i)).card+
      (endpoints ((List.finRange 5).flatMap (fun j => pathEdges (row j)))).count (site i)≤9) :
    ∃σ : Equiv.Perm (Fin 5), ∀i∈requested,endpoint (site i) (row (σ i)) := by
  classical
  let opt (i : Fin 5) := if i∈requested then choices row (site i) else univ
  have av (i : Fin 5) (ri : i∈requested) :
      (requested.filter (fun j => site j=site i)).card < (choices row (site i)).card := by
    have ten := degree_colors row vs nd (by rcases small with h|⟨h,_⟩ <;> omega) span (site i) (location i ri)
    have cap := degree i ri
    omega
  have hall (s : Finset (Fin 5)) : s.card ≤ (s.biUnion opt).card := by
    by_cases empty : s=∅
    · simp [empty]
    obtain ⟨i,hi⟩ := Finset.nonempty_iff_ne_empty.mpr empty
    have full (u : univ ⊆ s.biUnion opt) := (card_le_card (subset_univ s)).trans (card_le_card u)
    by_cases sub : s⊆requested
    · have available (j : Fin 5) (hj : j∈s) : choices row (site j) ⊆ s.biUnion opt := by
        intro k hk; exact mem_biUnion.mpr ⟨j,hj,by simpa [opt,sub hj] using hk⟩
      by_cases same : ∀j∈s,site j=site i
      · have SS : s⊆requested.filter (fun j => site j=site i) :=
          fun j hj => mem_filter.mpr ⟨sub hj,same j hj⟩
        exact (card_le_card SS).trans ((av i (sub hi)).le.trans (card_le_card (available i hi)))
      · push_neg at same
        obtain ⟨j,hj,diff⟩ := same
        rcases small with tri | sq
        · apply full
          intro k _
          have tr := triangle_two (row k) (site j) (site i)
            ((span k).mem_iff.mpr (location j (sub hj))) ((span k).mem_iff.mpr (location i (sub hi)))
            diff ((span k).length_eq.trans tri)
          rcases tr with h|h
          · exact available j hj (mem_filter.mpr ⟨mem_univ _,h⟩)
          · exact available i hi (mem_filter.mpr ⟨mem_univ _,h⟩)
        · have pos : 0<(requested.filter (fun j => site j=site i)).card :=
            card_pos.mpr ⟨i,mem_filter.mpr ⟨sub hi,rfl⟩⟩
          have cap := av i (sub hi)
          exact (card_le_card sub).trans (sq.2.trans ((by omega : 2≤(choices row (site i)).card).trans
            (card_le_card (available i hi))))
    · obtain ⟨j,hj,out⟩ := Finset.not_subset.mp sub
      apply full
      intro k _
      exact mem_biUnion.mpr ⟨j,hj,by simp [opt,out]⟩
  obtain ⟨f,inj,hit⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' opt).mp hall
  let σ : Equiv.Perm (Fin 5) := Equiv.ofBijective f ((Finite.injective_iff_bijective).mp inj)
  refine ⟨σ,?_⟩
  intro i hi
  have avail : f i∈choices row (site i) := by simpa [opt,hi] using hit i
  exact (mem_filter.mp avail).2

end OrdinaryTightRainbowPorts
#print axioms OrdinaryTightRainbowPorts.assign
