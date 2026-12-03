import OrdinaryTightKiteRows
import Mathlib.Data.List.Permutation

/-! Deterministic local search for the five paths inside a tight block.
Enumerate city orders, discard paths missing a requested endpoint, then
assign the colors in order. A branch is rejected as soon as its fixed
paths use more copies of an edge than the physical block supplies. -/
namespace OrdinaryTightKiteSearch
open OrdinaryFactor OrdinaryInitialOptimization OrdinaryInitialPipeline OrdinaryRelaxedCover
  OrdinarySourceTightQuotient OrdinarySourceForestDensity OrdinarySourceTightSets OrdinarySourceOrientation
  OrdinaryTightRainbowRequests OrdinaryColors OrdinaryTwoColors TourAlgorithm Finset
open OrdinarySourceTightPacking (towns)
open PathSplice (Path)
variable {n : Nat}
set_option maxHeartbeats 1500000

abbrev Table := Fin 5 → Path Nat

def ports (U : Finset (Fin n)) (ext : Palette) (i : Fin 5) (p : Path Nat) :=
  ∀e∈ext i,∀v∈labels U,(v=e.1 ∨ v=e.2) → endpoint v p

instance (U : Finset (Fin n)) (ext : Palette) (i : Fin 5) (p : Path Nat) : Decidable (ports U ext i p) := by
  unfold ports endpoint
  infer_instance

def innerBag (U : Finset (Fin n)) (H : List Edge) := H.filter (OrdinarySourceTightPacking.inside U)
def fullBag (f : Table) := (List.finRange 5).flatMap (fun i => pathEdges (f i))

def Good (U : Finset (Fin n)) (H : List Edge) (ext : Palette) (f : Table) :=
  (∀i,(f i).vertices.Perm (towns U)) ∧ (fullBag f).Perm (innerBag U H) ∧ ∀i,ports U ext i (f i)

instance (U : Finset (Fin n)) (H : List Edge) (ext : Palette) (f : Table) : Decidable (Good U H ext f) := by
  unfold Good
  infer_instance

private def decode : List Nat → Path Nat
  | [] => .single 0
  | a::xs => if xs.isEmpty then .single a else .chain a xs.dropLast (xs.getLastD 0)

private theorem roundtrip (p : Path Nat) : decode p.vertices=p := by
  cases p with
  | single a => rfl
  | chain a xs z =>
    simp [Path.vertices,Path.first,Path.tail,decode,List.dropLast_append_cons,List.getLastD_concat]

def candidates (U : Finset (Fin n)) (ext : Palette) (i : Fin 5) : List (Path Nat) :=
  ((towns U).permutations.map decode).filter (fun p => decide (ports U ext i p))

private theorem listed (U : Finset (Fin n)) (ext : Palette) (i : Fin 5) (p : Path Nat)
    (span : p.vertices.Perm (towns U)) (port : ports U ext i p) : p∈candidates U ext i :=
  List.mem_filter.mpr ⟨List.mem_map.mpr ⟨p.vertices,List.mem_permutations.mpr span,roundtrip p⟩,decide_eq_true port⟩

private def fixed (todo : List (Fin 5)) (f : Table) :=
  ((List.finRange 5).filter (fun i => decide (i∉todo))).flatMap (fun i => pathEdges (f i))

private def room (bag : List Edge) (todo : List (Fin 5)) (f : Table) :=
  let assigned := fixed todo f
  assigned.all (fun e => decide (assigned.countP (fun q => decide (q=e)) ≤ bag.countP (fun q => decide (q=e))))

private theorem filtered_count {ι : Type} (ls : List ι) (keep : ι→Bool) (part : ι→List Edge) (p : Edge→Bool) :
    ((ls.filter keep).flatMap part).countP p ≤ (ls.flatMap part).countP p := by
  induction ls with
  | nil => simp
  | cons i is ih =>
    cases hk : keep i <;> simp only [List.filter_cons,hk,List.flatMap_cons,List.countP_append,Bool.false_eq_true,if_false,if_true] <;> omega

private theorem agrees_room (bag : List Edge) (f g : Table) (todo : List (Fin 5))
    (exactBag : (fullBag f).Perm bag) (agree : ∀j,j∉todo → g j=f j) : room bag todo g=true := by
  have eq : fixed todo g=fixed todo f := by
    apply List.flatMap_congr; intro i hi
    rw [agree i (of_decide_eq_true (List.mem_filter.mp hi).2)]
  apply List.all_eq_true.mpr
  intro e _; apply decide_eq_true; rw [eq]
  exact (filtered_count _ _ _ _).trans_eq (exactBag.countP_eq (fun q => decide (q=e)))

private def put (g : Table) (i : Fin 5) (p : Path Nat) : Table := fun j => if j=i then p else g j

/-- Depth-first search. The option result distinguishes the infeasible
case from any actual five-path certificate. -/
private def dfs (cs : Fin 5 → List (Path Nat)) (test : Table → Bool)
    (allowed : List (Fin 5) → Table → Bool) : List (Fin 5) → Table → Option Table
  | [],g => if test g then some g else none
  | i::is,g => if allowed (i::is) g then
      (cs i).findSome? (fun p => dfs cs test allowed is (put g i p))
    else none

private theorem sound (cs : Fin 5 → List (Path Nat)) (test : Table → Bool)
    (allowed : List (Fin 5) → Table → Bool) (todo : List (Fin 5)) (g out : Table)
    (selected : dfs cs test allowed todo g=some out) : test out=true := by
  induction todo generalizing g with
  | nil => simp only [dfs] at selected; split at selected <;> simp_all
  | cons i is ih =>
    rw [dfs] at selected; split at selected
    · obtain ⟨p,_,found⟩ := List.exists_of_findSome?_eq_some selected
      exact ih (put g i p) found
    · contradiction

private theorem complete (cs : Fin 5 → List (Path Nat)) (test : Table → Bool)
    (allowed : List (Fin 5) → Table → Bool) (f : Table)
    (valid : test f=true) (live : ∀i,f i∈cs i)
    (permit : ∀todo g,(∀j,j∉todo → g j=f j) → allowed todo g=true)
    (todo : List (Fin 5)) (g : Table) (agree : ∀j,j∉todo → g j=f j) :
    (dfs cs test allowed todo g).isSome=true := by
  induction todo generalizing g with
  | nil =>
    have eq : g=f := funext (fun j => agree j (by simp))
    simp [dfs,eq,valid]
  | cons i is ih =>
    rw [dfs,if_pos (permit (i::is) g agree)]
    apply List.findSome?_isSome_iff.mpr
    refine ⟨f i,live i,ih _ ?_⟩
    intro j absent
    by_cases same : j=i
    · simp [put,same]
    · simp [put,same,agree j (by simp [same,absent])]

private def fallback : Table := fun _ => .single 0

def search (U : Finset (Fin n)) (H : List Edge) (ext : Palette) : Option Table :=
  dfs (candidates U ext) (fun f => decide (Good U H ext f)) (room (innerBag U H)) (List.finRange 5) fallback

def row (U : Finset (Fin n)) (H : List Edge) (ext : Palette) : Table :=
  (search U H ext).getD fallback

theorem search_sound (U : Finset (Fin n)) (H : List Edge) (ext : Palette) (f : Table)
    (sel : search U H ext=some f) : Good U H ext f := of_decide_eq_true (sound _ _ _ _ _ _ sel)

/-- A local existence proof guarantees the success of the deterministic
search. Its result has the exact physical edge bag and exposes all ports. -/
theorem spec (U : Finset (Fin n)) (H : List Edge) (ext : Palette)
    (witness : ∃ f,Good U H ext f) : Good U H ext (row U H ext) := by
  obtain ⟨f,ok⟩ := witness
  have found : (search U H ext).isSome=true := complete _ _ _ f (decide_eq_true ok)
    (fun i => listed U ext i (f i) (ok.1 i) (ok.2.2 i))
    (fun todo g yes => agrees_room _ f g todo ok.2.1 yes) _ _ (by intro j absent; simp at absent)
  cases eq : search U H ext with
  | none => simp [eq] at found
  | some g => simpa [row,eq] using search_sound U H ext g eq

theorem physical (h : 5≤n) (c : First n 2) (m : First n 1)
    (x : Perfect (network (relaxed h c m)) (required (relaxed h c m))) (w : Weights)
    (B : Family n) (U : Finset (Fin n)) (hu : U∈B) (tight : Tight (physicalBag h c m x w) U)
    (large : 3≤U.card) (ext : Palette)
    (bill : ((List.finRange 5).flatMap ext).Perm (connecting B (physicalBag h c m x w)))
    (one : ∀i,(around U (ext i)).length≤1) :
    Good U (physicalBag h c m x w) ext (row U (physicalBag h c m x w) ext) :=
  spec U _ ext (OrdinaryTightKiteRows.physical h c m x w B U hu tight large ext bill one)

/-- The number of tuples before multiplicity pruning, accounting already
for the per-color endpoint filters. The search visits a prefix of this
space and stops at the first successful tuple. -/
def frontier (U : Finset (Fin n)) (ext : Palette) :=
  ((List.finRange 5).map (fun i => (candidates U ext i).length)).prod

theorem frontier_bound (U : Finset (Fin n)) (ext : Palette) (small : U.card≤4) :
    frontier U ext ≤ 24^5 := by
  have cap (i : Fin 5) : (candidates U ext i).length≤24 := by
    have est := List.length_filter_le (fun p => decide (ports U ext i p)) ((towns U).permutations.map decode)
    rw [List.length_map,List.length_permutations] at est
    have nodes : (towns U).length≤4 := by simpa [towns] using small
    exact est.trans ((Nat.factorial_le nodes).trans_eq (by decide))
  have bound (ls : List (Fin 5)) : (ls.map (fun i => (candidates U ext i).length)).prod≤24^ls.length := by
    induction ls with
    | nil => simp
    | cons i is ih => simpa [Nat.pow_succ,Nat.mul_comm] using Nat.mul_le_mul (cap i) ih
  simpa [frontier] using bound (List.finRange 5)

end OrdinaryTightKiteSearch
#print axioms OrdinaryTightKiteSearch.search_sound
#print axioms OrdinaryTightKiteSearch.spec
#print axioms OrdinaryTightKiteSearch.physical
#print axioms OrdinaryTightKiteSearch.frontier_bound
