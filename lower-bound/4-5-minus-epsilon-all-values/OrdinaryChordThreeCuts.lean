import OrdinaryTightKiteSearch
import Mathlib.Data.List.Sublists

/-! Cut a cyclic list immediately before three different cities. Join the
three nonempty arcs in any order and orientation. The final arc wraps from
the end of the displayed list to its beginning. -/
namespace OrdinaryChordThreeCuts
open PathSplice
open private decode roundtrip from OrdinaryTightKiteSearch

/-- The three consecutive arcs for sorted cut positions. -/
def arcs (r : List Nat) (i j k : Nat) : List (List Nat) :=
  [(r.take j).drop i,(r.take k).drop j,r.drop k ++ r.take i]

private def stitch (bits : Nat) : List (List Nat) → List Nat
  | [] => []
  | p::ps => (if bits.testBit 0 then p.reverse else p) ++ stitch (bits/2) ps

/-- Bits 0, 1, and 2 independently reverse the first, second, and third
arc in the chosen order. -/
def route (order : List (List Nat)) (bits : Fin 8) : Path Nat := decode (stitch bits.val order)

private def rows (r : List Nat) : List Nat → List (Path Nat)
  | [i,j,k] => (arcs r i j k).permutations.flatMap (fun ps => (List.finRange 8).map (route ps))
  | _ => []

def menu (r : List Nat) : List (Path Nat) :=
  (List.sublistsLen 3 (List.range r.length)).flatMap (rows r)

private theorem positions (i j k n : Nat) (ij : i<j) (jk : j<k) (kn : k<n) :
    [i,j,k]∈List.sublistsLen 3 (List.range n) := by
  have sub : [i,j,k]⊆List.range n := by
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    exact List.mem_range.mpr (by rcases hx with rfl|rfl|rfl <;> omega)
  have simple : [i,j,k].Nodup := by simp; omega
  have sort : [i,j,k].Sorted (·≤·) := by
    simp [List.Sorted]; omega
  exact List.mem_sublistsLen.mpr ⟨List.sublist_of_subperm_of_sorted (simple.subperm sub) sort (List.sorted_le_range n),rfl⟩

/-- Completeness for any three cut positions, ordering of their arcs, and
choice of direction for each arc. -/
theorem listed (r : List Nat) (i j k : Nat) (ij : i<j) (jk : j<k) (kn : k<r.length)
    (order : List (List Nat)) (perm : order.Perm (arcs r i j k)) (bits : Fin 8) :
    route order bits∈menu r := by
  apply List.mem_flatMap.mpr
  refine ⟨[i,j,k],positions i j k _ ij jk kn,?_⟩
  exact List.mem_flatMap.mpr ⟨order,List.mem_permutations.mpr perm,List.mem_map_of_mem _ (List.mem_finRange bits)⟩

private theorem flat_length {A D : Type} (ls : List A) (f : A → List D) (n : Nat)
    (h : ∀a∈ls,(f a).length=n) : (ls.flatMap f).length=ls.length*n := by
  induction ls with
  | nil => simp
  | cons a t ih =>
    simp only [List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul,h a (.head _),ih (fun b hb => h b (.tail _ hb)),Nat.add_comm n]

/-- Candidate occurrences, with duplicates retained when an arc has one
city. The formula counts only sorted triples of cut positions. -/
theorem menu_length (r : List Nat) : (menu r).length=r.length.choose 3 * 48 := by
  unfold menu
  rw [flat_length _ _ 48, List.length_sublistsLen,List.length_range]
  intro t ht
  have size := (List.mem_sublistsLen.mp ht).2
  rcases t with _|⟨a,_|⟨b,_|⟨c,_|⟨d,tail⟩⟩⟩⟩ <;> simp only [List.length_nil,List.length_cons] at size
  all_goals try omega
  change ((arcs r a b c).permutations.flatMap _).length=48
  rw [flat_length _ _ 8,List.length_permutations]
  · rfl
  · intro order _; simp

end OrdinaryChordThreeCuts
#print axioms OrdinaryChordThreeCuts.listed
#print axioms OrdinaryChordThreeCuts.menu_length
