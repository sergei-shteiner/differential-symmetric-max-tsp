import ShortLayers

namespace CappedShortLaw
open CheapForest PathSplice CappedShortTour CappedShortLayers

/-- A concrete draw of the layer labels and the discrete directed matchings. -/
structure Draw (n L : Nat) (w : Nat → Nat → Int) where
  layer : Nat → Nat
  arcs : List Arc
  sources : (arcs.map Prod.fst).Nodup
  targets : (arcs.map Prod.snd).Nodup
  levels : ∀ i < n, layer i < L
  valid : ∀ e ∈ arcs, e.1 < n ∧ e.2 < n ∧ layer e.1 + 1 = layer e.2 ∧ w e.1 e.2 = 0

def boundary (L t : Nat) : Nat := if t = 0 ∨ t+1 = L then 1 else 0
def unmatched {n L w} (s : Draw n L w) (i : Nat) :=
  2 - ((s.arcs.map Prod.fst).count i + (s.arcs.map Prod.snd).count i)
def missing {n L w} (s : Draw n L w) (i : Nat) :=
  unmatched s i - boundary L (s.layer i)

private theorem nd_count {xs : List Nat} (h : xs.Nodup) (i : Nat) : xs.count i ≤ 1 := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have nd := List.nodup_cons.mp h
    by_cases e : x = i
    · subst x; simp [List.count_cons,List.count_eq_zero_of_not_mem nd.1]
    · have h' := ih nd.2
      simpa [List.count_cons,e] using h'

private theorem boundary_le {n L w} (s : Draw n L w) (i : Nat) :
    boundary L (s.layer i) ≤ unmatched s i := by
  have oneIn := nd_count s.targets i
  have oneOut := nd_count s.sources i
  unfold boundary unmatched
  split
  · rename_i h
    rcases h with first | last
    · have absent : i ∉ s.arcs.map Prod.snd := by
        intro mem
        obtain ⟨e,he,eq⟩ := List.mem_map.mp mem
        have h := (s.valid e he).2.2.1
        rw [eq,first] at h; omega
      rw [List.count_eq_zero_of_not_mem absent]; omega
    · have absent : i ∉ s.arcs.map Prod.fst := by
        intro mem
        obtain ⟨e,he,eq⟩ := List.mem_map.mp mem
        obtain ⟨_,hr,layerStep,_⟩ := s.valid e he
        have z := s.levels _ hr
        rw [eq,last] at layerStep
        omega
      rw [List.count_eq_zero_of_not_mem absent]; omega
  · omega

/-- At each city the two possible incidences are accounted for by its layer
boundary, absent required matches, and the actual incoming/outgoing arcs. -/
theorem incidence_account {n L w} (s : Draw n L w) (i : Nat) :
    missing s i + boundary L (s.layer i) + (s.arcs.map Prod.fst).count i +
      (s.arcs.map Prod.snd).count i = 2 := by
  have b := boundary_le s i
  have o := nd_count s.sources i
  have a := nd_count s.targets i
  dsimp only [missing,unmatched] at b ⊢
  omega

private theorem cast_sum {A : Type} (fs : List A) (v : A → Nat) :
    (fs.map (fun x => (v x : Int))).sum = ((fs.map v).sum : Int) := by
  induction fs <;> simp_all

private theorem pair_moment {n L w} (ss : List (Draw n L w)) (i j : Nat)
    (boundaries : L^2*(ss.map (fun s => boundary L (s.layer i) * boundary L (s.layer j))).sum
      ≤ 4*ss.length)
    (di : L^2*(ss.map (fun s => missing s i)).sum ≤ 2*ss.length)
    (dj : L^2*(ss.map (fun s => missing s j)).sum ≤ 2*ss.length) :
    L^2*(ss.map (fun s => unmatched s i * unmatched s j)).sum ≤ 12*ss.length := by
  let B (i : Nat) (s : Draw n L w) : Int := boundary L (s.layer i)
  let E (i : Nat) (s : Draw n L w) : Int := missing s i
  let Q (i : Nat) (s : Draw n L w) : Int := unmatched s i
  have splitQ (s : Draw n L w) (u : Nat) : Q u s = B u s + E u s := by
    have hu := boundary_le s u
    dsimp [Q,B,E,missing]
    omega
  have mass := CappedCostTransfer.endpoint_moment ss (B i) (B j) (E i) (E j) (Q i) (Q j)
    (L^2 : Nat) (by omega)
    (fun s _ => ⟨splitQ s i,splitQ s j,by dsimp [B,boundary]; split <;> decide,
      by dsimp [Q,unmatched]; omega,by dsimp [E]; omega,by dsimp [E]; omega⟩)
  have products (f g : Draw n L w → Nat) :
      (ss.map (fun s => (f s : Int)*(g s : Int))).sum =
        ((ss.map (fun s => f s * g s)).sum : Int) := by
    simpa only [Int.natCast_mul] using cast_sum ss (fun s => f s * g s)
  have bb : (L^2 : Nat)*(ss.map (fun t => B i t*B j t)).sum ≤ 4*(ss.length:Int) := by
    dsimp [B]; rw [products]; exact_mod_cast boundaries
  have ee (k) (hk : L^2*(ss.map (fun s => missing s k)).sum ≤ 2*ss.length) :
      (L^2 : Nat)*(ss.map (E k)).sum ≤ 2*(ss.length:Int) := by
    dsimp [E]; rw [cast_sum]; exact_mod_cast hk
  have m := mass bb (ee i di) (ee j dj)
  dsimp only [Q] at m
  rw [products] at m
  exact_mod_cast m

/-- Only one-vertex missing-match expectations and the two boundary labels
are needed from the law. Each actual Hamiltonian listing is built using the
arcs; their correlations across adjacent matchings are unrestricted. -/
theorem short_tour_of_matchings {n L : Nat} (edges : List (WeightedEdge n))
    (ss : List (Draw n L (price edges))) (live : ss ≠ []) (hL : 0 < L) (large : 2*L ≤ n)
    (boundaries : ∀ i < n, ∀ j < n, i ≠ j →
      L^2*(ss.map (fun s => boundary L (s.layer i) * boundary L (s.layer j))).sum ≤ 4*ss.length)
    (deficit : ∀ i < n, L^2*(ss.map (fun s => missing s i)).sum ≤ 2*ss.length)
    (H : Nat) (maximum : ∀ t : List Nat, t.Perm (List.range n) → cycleCost (price edges) t ≤ (H:Int)) :
    ∃ t : List Nat, t.Perm (List.range n) ∧ (L:Int)*cycleCost (price edges) t ≤ 6*(H:Int) := by
  classical
  have existsF (s : Draw n L (price edges)) := realize_matchings s.layer (price edges)
    s.arcs s.sources s.targets s.levels s.valid
  let forest (s : Draw n L (price edges)) := Classical.choose (existsF s)
  have hs (s : Draw n L (price edges)) := Classical.choose_spec (existsF s)
  have number (s : Draw n L (price edges)) (i : Fin n) : slots (forest s) i = unmatched s i := by
    have exactCount := (hs s).2.2.2 i i.isLt
    change slots (forest s) i + _ + _ = 2 at exactCount
    unfold unmatched
    omega
  apply short_tour_of_pair_moments edges (ss.map forest) (by simpa using live) hL large
    (fun f mem => by obtain ⟨s,_,rfl⟩ := List.mem_map.mp mem; exact (hs s).1)
    (fun f mem => by obtain ⟨s,_,rfl⟩ := List.mem_map.mp mem; exact (hs s).2.1)
    (fun f mem => by obtain ⟨s,_,rfl⟩ := List.mem_map.mp mem; exact (hs s).2.2.1) _ H maximum
  intro e _
  have bound := pair_moment ss e.u e.v
    (boundaries e.u e.u.isLt e.v e.v.isLt (fun h => e.different (Fin.ext h)))
    (deficit e.u e.u.isLt) (deficit e.v e.v.isLt)
  simpa only [List.map_map,Function.comp_def,number,List.length_map] using bound

end CappedShortLaw
#print axioms CappedShortLaw.incidence_account
#print axioms CappedShortLaw.short_tour_of_matchings
