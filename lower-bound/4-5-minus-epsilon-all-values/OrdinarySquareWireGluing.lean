import OrdinaryTwoColors
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.List.OfFn

/-! Simultaneous gluing of arbitrarily many square blocks with two exterior
incidences each. A successor permutation lists the external wires and allows
two-wire rings. Every colour joins disjoint pairs of local Hamiltonian paths.
The global edge identity retains parallel copies and the city identity
ensures that each resulting class is a spanning path forest. -/

namespace OrdinarySquareWireGluing
open OrdinaryColors OrdinaryTwoColors PathSplice CappedShortLayers
open scoped BigOperators

private def third (a b : Fin 3) : Fin 3 :=
  if a ≠ 0 ∧ b ≠ 0 then 0 else if a ≠ 1 ∧ b ≠ 1 then 1 else 2
private theorem third_ne : ∀ a b, third a b ≠ a ∧ third a b ≠ b := by decide

/-- At each wire only its predecessor and successor can forbid colours.
This is a fixed three-colour greedy rule, including for odd rings. -/
def paint {n : Nat} (s : Equiv.Perm (Fin n)) : List (Fin n) → Fin n → Fin 3
  | [] => fun _ => 0
  | i::xs =>
    let old := paint s xs
    let fresh := third (old (s i)) (old (s.symm i))
    fun j => if i=j then fresh else old j

private theorem paint_ne {n : Nat} (s : Equiv.Perm (Fin n)) (fixed : ∀ i, s i ≠ i)
    (xs : List (Fin n)) {i : Fin n} (hi : i ∈ xs) (hj : s i ∈ xs) :
    paint s xs i ≠ paint s xs (s i) := by
  induction xs with
  | nil => simp at hi
  | cons q qs ih =>
    by_cases q1 : q=i
    · subst q
      simp only [paint, if_pos rfl, if_neg (Ne.symm (fixed i))]
      exact (third_ne _ _).1
    · by_cases q2 : q=s i
      · subst q
        simp only [paint,if_neg (fixed i), if_pos rfl, s.symm_apply_apply]
        exact Ne.symm (third_ne _ _).2
      · simp only [paint,if_neg q1,if_neg q2]
        exact ih ((List.mem_cons.mp hi).resolve_left (Ne.symm q1))
          ((List.mem_cons.mp hj).resolve_left (Ne.symm q2))

def wireColor {n : Nat} (s : Equiv.Perm (Fin n)) : Fin n → Fin 3 :=
  paint s (List.ofFn id)

theorem wireColor_ne {n : Nat} (s : Equiv.Perm (Fin n)) (fixed : ∀ i, s i ≠ i)
    (i : Fin n) : wireColor s (s.symm i) ≠ wireColor s i := by
  have full (j : Fin n) : j ∈ List.ofFn (id : Fin n → Fin n) :=
    (List.mem_ofFn _ _).mpr ⟨j,rfl⟩
  have h := paint_ne s fixed _ (full (s.symm i)) (full (s (s.symm i)))
  simpa [wireColor] using h

-- The two other colours have no exterior wires.
def label {n : Nat} (s : Equiv.Perm (Fin n)) (i : Fin n) : Fin 5 :=
  ⟨(wireColor s i).val,by have := (wireColor s i).isLt; omega⟩

theorem label_ne {n : Nat} (s : Equiv.Perm (Fin n)) (fixed : ∀ i, s i ≠ i)
    (i : Fin n) : label s (s.symm i) ≠ label s i := by
  intro eq
  exact wireColor_ne s fixed i (Fin.ext (congrArg (fun x : Fin 5 => x.val) eq))

private def ns (p : Path Nat) : Multiset Nat := ↑p.vertices
private def es (p : Path Nat) : Multiset Edge := ↑(pathEdges p)
private def wire (u v : Nat) : Multiset Edge := {edge u v}

private theorem nodes_join (p q : Path Nat) : ns (join p q) = ns p + ns q := by
  simp [ns,join_vertices]
private theorem edges_join (p q : Path Nat) :
    es (join p q) = es p + wire p.last q.first + es q := by
  unfold es wire
  rw [pathEdges_join, ←Multiset.coe_add,
    show (↑(edge p.last q.first :: pathEdges q) : Multiset Edge) = {edge p.last q.first} + ↑(pathEdges q) from rfl,
    add_assoc]

/-- Orient the path of a transmitting square toward its outgoing wire.
Orient the path of a receiving square away from its incoming wire. -/
def orient (p : Path Nat) (port : Nat) (outgoing : Bool) : Path Nat :=
  if (if outgoing then p.last else p.first) = port then p else p.reverse

private theorem orient_ns (p : Path Nat) (port : Nat) (x : Bool) :
    ns (orient p port x) = ns p := by
  cases x <;> simp only [orient,Bool.false_eq_true,if_false,if_true] <;> split <;> first | rfl | (unfold ns; rw [reverse_vertices]; exact Multiset.coe_eq_coe.mpr (List.reverse_perm _))

private theorem orient_es (p : Path Nat) (port : Nat) (x : Bool) :
    es (orient p port x) = es p := by
  cases x <;> simp only [orient,Bool.false_eq_true,if_false,if_true] <;> split <;> first | rfl | (unfold es; rw [pathEdges_reverse]; exact Multiset.coe_eq_coe.mpr (List.reverse_perm _))

private theorem orient_end {p : Path Nat} {port : Nat} (hp : p.first = port ∨ p.last = port) :
    (orient p port true).last = port ∧ (orient p port false).first = port := by
  rcases hp with h|h <;> simp [orient,h,reverse_first,reverse_last] <;> split <;> simp_all [reverse_first,reverse_last]

def contribution {n : Nat} (s : Equiv.Perm (Fin n)) (c : Fin n → Fin 5) (k : Fin 5)
    (p : Fin n → Path Nat) (a b : Fin n → Nat) (i : Fin n) : Forest :=
  if c i=k then [join (orient (p i) (b i) true) (orient (p (s i)) (a (s i)) false)]
  else if c (s.symm i)=k then [] else [p i]

def assembled {n : Nat} (s : Equiv.Perm (Fin n)) (c : Fin n → Fin 5) (k : Fin 5)
    (p : Fin n → Path Nat) (a b : Fin n → Nat) : Forest :=
  (List.ofFn (contribution s c k p a b)).flatten

private theorem flatten_bag {α β : Type} (f : α → List β) {n : Nat} (v : Fin n → List α) :
    (↑((List.ofFn v).flatten.flatMap f) : Multiset β) = ∑ i, ↑((v i).flatMap f) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ, Fin.sum_univ_succ]
    simp only [List.flatten_cons,List.flatMap_append,←Multiset.coe_add,ih]

private theorem regroup {n : Nat} {B : Type} [AddCommMonoid B] (s : Equiv.Perm (Fin n))
    (c : Fin n → Fin 5) (k : Fin 5) (v w : Fin n → B) (sep : ∀ i, c (s.symm i) ≠ c i) :
    (∑ i, (if c i=k then v i + w i + v (s i) else if c (s.symm i)=k then 0 else v i)) =
    (∑ i, v i) + ∑ i, (if c i=k then w i else 0) := by
  let receive := fun i => if c (s.symm i)=k then v i else 0
  have perm := Equiv.sum_comp s receive
  have point (i : Fin n) :
      (if c i=k then v i + w i + v (s i) else if c (s.symm i)=k then 0 else v i) =
      (if c (s.symm i)=k then 0 else v i) + (if c i=k then w i else 0) + receive (s i) := by
    by_cases hi : c i=k
    · have hp : c (s.symm i) ≠ k := fun eq => sep i (eq.trans hi.symm)
      simp [hi,hp,receive]
    · simp [hi,receive]
  simp_rw [point]
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,perm,add_right_comm,←Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  by_cases hp : c (s.symm i)=k <;> simp [hp,receive]

theorem assembled_nodes {n : Nat} (s : Equiv.Perm (Fin n)) (c : Fin n → Fin 5) (k : Fin 5)
    (p : Fin n → Path Nat) (a b : Fin n → Nat) (sep : ∀ i, c (s.symm i) ≠ c i) :
    (↑(cities (assembled s c k p a b)) : Multiset Nat) = ∑ i, ↑(p i).vertices := by
  unfold cities assembled
  rw [flatten_bag]
  have h := regroup s c k (fun i => ns (p i)) (fun _ => 0) sep
  simp only [ite_self,Finset.sum_const_zero,add_zero] at h
  refine Eq.trans (Finset.sum_congr rfl ?_) h
  intro i _
  by_cases hi : c i=k
  · simp [contribution,hi]; change ns (join _ _) = _; rw [nodes_join,orient_ns,orient_ns]
  · by_cases hp : c (s.symm i)=k <;> simp [contribution,hi,hp,ns]

theorem assembled_edges {n : Nat} (s : Equiv.Perm (Fin n)) (c : Fin n → Fin 5) (k : Fin 5)
    (p : Fin n → Path Nat) (a b : Fin n → Nat) (sep : ∀ i, c (s.symm i) ≠ c i)
    (receive : ∀ i, c (s.symm i)=k → (p i).first=a i ∨ (p i).last=a i)
    (send : ∀ i, c i=k → (p i).first=b i ∨ (p i).last=b i) :
    (↑(classEdges (assembled s c k p a b)) : Multiset Edge) =
      (∑ i, ↑(pathEdges (p i))) + ∑ i, if c i=k then wire (b i) (a (s i)) else 0 := by
  change (↑((List.ofFn _).flatten.flatMap pathEdges) : Multiset Edge) = _
  rw [flatten_bag]
  refine Eq.trans (Finset.sum_congr rfl ?_) (regroup s c k (fun i => es (p i)) (fun i => wire (b i) (a (s i))) sep)
  intro i _
  by_cases hi : c i=k
  · have rightEnd := (orient_end (send i hi)).1
    have leftEnd := (orient_end (receive (s i) (by simpa using hi))).2
    simp [contribution,hi]; change es (join _ _) = _; rw [edges_join,orient_es,orient_es,rightEnd,leftEnd]
  · by_cases hp : c (s.symm i)=k <;> simp [contribution,hi,hp,es]

end OrdinarySquareWireGluing

#print axioms OrdinarySquareWireGluing.assembled_nodes
#print axioms OrdinarySquareWireGluing.assembled_edges
