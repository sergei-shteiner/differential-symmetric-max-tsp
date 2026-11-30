import Std

/-! A path-block tour visits actual vertices. Vertices at which a block begins
and ends may coincide for singleton blocks. All exact rational edge prices,
scores and probabilities used in finite comparisons can be jointly scaled to
integers and integer masses respectively. -/
namespace PathSplice

universe u
variable {V : Type u}

inductive Path (V : Type u) where
  | single (vertex : V)
  | chain (first : V) (middle : List V) (last : V)
  deriving Repr

def Path.first : Path V → V
  | .single a | .chain a _ _ => a

def Path.last : Path V → V
  | .single a | .chain _ _ a => a

def Path.tail : Path V → List V
  | .single _ => []
  | .chain _ xs y => xs ++ [y]

def Path.vertices (p : Path V) : List V := p.first :: p.tail

def Path.reverse : Path V → Path V
  | .single a => .single a
  | .chain a xs b => .chain b xs.reverse a

def orient (x : Path V × Bool) : Path V := if x.2 then x.1.reverse else x.1

def cities (ps : List (Path V)) := ps.flatMap Path.vertices

theorem reverse_vertices (p : Path V) :
    p.reverse.vertices = p.vertices.reverse := by
  cases p <;> simp [Path.reverse, Path.vertices, Path.first, Path.tail,
    List.reverse_cons, List.reverse_append]

theorem orient_vertices_perm (x : Path V × Bool) :
    (orient x).vertices.Perm x.1.vertices := by
  rcases x with ⟨p, b⟩
  cases b
  · exact List.Perm.refl _
  · simp [orient, reverse_vertices]

theorem orient_blocks_perm (choices : List (Path V × Bool)) :
    (cities (choices.map orient)).Perm (cities (choices.map Prod.fst)) := by
  induction choices with
  | nil => exact .nil
  | cons x xs ih =>
    simpa only [cities, List.map_cons, List.flatMap_cons] using
      (orient_vertices_perm x).append ih

/-- A permutation of blocks with independent path orientations visits each city
exactly once whenever the input paths partition the given distinct cities. -/
theorem hamiltonian {blocks : List (Path V)} {all : List V}
    {choices : List (Path V × Bool)}
    (reorder : (choices.map Prod.fst).Perm blocks)
    (forest : (cities blocks).Perm all) (distinct : all.Nodup) :
    (cities (choices.map orient)).Perm all ∧ (cities (choices.map orient)).Nodup := by
  have h := (orient_blocks_perm choices).trans
    ((reorder.flatMap_right Path.vertices).trans forest)
  exact ⟨h, h.symm.nodup distinct⟩

/-- Walk from a named vertex through the listed intermediate cities to a final
vertex. Closing a nonempty listing simply uses its first city as final vertex. -/
def walk (w : V → V → Int) (a : V) : List V → V → Int
  | [], b => w a b
  | x :: xs, b => w a x + walk w x xs b

def cycleCost (w : V → V → Int) : List V → Int
  | [] => 0
  | a :: xs => walk w a xs a

def inside (w : V → V → Int) : Path V → Int
  | .single _ => 0
  | .chain a xs b => walk w a xs b

theorem walk_split (w : V → V → Int) (a b c : V) (xs ys : List V) :
    walk w a (xs ++ b :: ys) c = walk w a xs b + walk w b ys c := by
  induction xs generalizing a with
  | nil => rfl
  | cons x xs ih => simp [walk, ih, Int.add_assoc]

theorem walk_reverse (w : V → V → Int) (sym : ∀ a b, w a b = w b a)
    (a b : V) (xs : List V) : walk w b xs.reverse a = walk w a xs b := by
  induction xs generalizing a with
  | nil => exact sym b a
  | cons x xs ih =>
    rw [List.reverse_cons, walk_split, ih]
    simp only [walk]
    rw [sym x a, Int.add_comm]

theorem inside_orient (w : V → V → Int) (sym : ∀ a b, w a b = w b a)
    (x : Path V × Bool) : inside w (orient x) = inside w x.1 := by
  rcases x with ⟨p, b⟩
  cases b
  · rfl
  · cases p with
    | single _ => rfl
    | chain a xs b => exact walk_reverse w sym a b xs

theorem walk_through (w : V → V → Int) (p : Path V) (ys : List V) (z : V) :
    walk w p.first (p.tail ++ ys) z = inside w p + walk w p.last ys z := by
  cases p with
  | single _ => simp [Path.first, Path.last, Path.tail, inside]
  | chain a xs b => simpa [Path.first, Path.tail, Path.last, inside,
      List.append_assoc] using walk_split w a b z xs ys

def insides (w : V → V → Int) : List (Path V) → Int
  | [] => 0
  | p :: rest => inside w p + insides w rest

/-- The connectors from the preceding endpoint, through every subsequent
block, followed by the closing edge to the first vertex of the tour. -/
def connectors (w : V → V → Int) (a : V) : List (Path V) → V → Int
  | [], z => w a z
  | p :: rest, z => w a p.first + connectors w p.last rest z

theorem walk_blocks (w : V → V → Int) (ps : List (Path V)) (a z : V) :
    walk w a (cities ps) z = insides w ps + connectors w a ps z := by
  induction ps generalizing a with
  | nil => simp [cities, walk, insides, connectors]
  | cons p ps ih =>
    change walk w a (p.vertices ++ cities ps) z = _
    rw [Path.vertices, List.cons_append, walk, walk_through, ih]
    simp [insides, connectors, Int.add_assoc, Int.add_left_comm, Int.add_comm]

theorem cycle_decomposition (w : V → V → Int) (p : Path V) (rest : List (Path V)) :
    cycleCost w (cities (p :: rest)) =
      insides w (p :: rest) + connectors w p.last rest p.first := by
  change walk w p.first (p.tail ++ cities rest) p.first = _
  rw [walk_through, walk_blocks]
  simp [insides, Int.add_assoc]

theorem oriented_insides (w : V → V → Int) (sym : ∀ a b, w a b = w b a)
    (xs : List (Path V × Bool)) :
    insides w (xs.map orient) = insides w (xs.map Prod.fst) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons, insides, inside_orient w sym, ih]

theorem insides_perm (w : V → V → Int) {xs ys : List (Path V)} (h : xs.Perm ys) :
    insides w xs = insides w ys := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp only [insides, ih]
  | swap => simp [insides, Int.add_assoc, Int.add_left_comm]
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- The original (unoriented) forest contributes its entire weight even
after arbitrary permutation and reversal of its paths. -/
theorem splice_cost (w : V → V → Int) (sym : ∀ a b, w a b = w b a)
    (p : Path V × Bool) (xs : List (Path V × Bool)) (blocks : List (Path V))
    (reorder : ((p :: xs).map Prod.fst).Perm blocks) :
    cycleCost w (cities ((p :: xs).map orient)) = insides w blocks +
      connectors w (orient p).last (xs.map orient) (orient p).first := by
  have h := (oriented_insides w sym (p :: xs)).trans (insides_perm w reorder)
  exact (cycle_decomposition w (orient p) (xs.map orient)).trans (by rw [← h]; rfl)

section FiniteAverage
variable {S : Type u}

/-- Deterministic maximizer of a nonempty finite list. Ties keep the first. -/
def best (score : S → Int) (x : S) : List S → S
  | [] => x
  | y :: ys =>
    let z := best score y ys
    if score z ≤ score x then x else z

theorem best_spec (score : S → Int) (x : S) (xs : List S) :
    best score x xs ∈ x :: xs ∧
    ∀ y ∈ x :: xs, score y ≤ score (best score x xs) := by
  induction xs generalizing x with
  | nil => simp [best]
  | cons y ys ih =>
    obtain ⟨hmem, hmax⟩ := ih y
    by_cases h : score (best score y ys) ≤ score x
    · simp only [best, if_pos h]
      refine ⟨List.mem_cons_self .., ?_⟩
      intro a ha
      rcases List.mem_cons.mp ha with rfl | ha
      · exact Int.le_refl _
      · exact Int.le_trans (hmax a ha) h
    · simp only [best, if_neg h]
      refine ⟨List.mem_cons_of_mem _ hmem, ?_⟩
      intro a ha
      rcases List.mem_cons.mp ha with rfl | ha
      · omega
      · exact hmax a ha

def totalMass (mass : S → Nat) : List S → Int
  | [] => 0
  | x :: xs => (mass x : Int) + totalMass mass xs

def totalScore (mass : S → Nat) (score : S → Int) : List S → Int
  | [] => 0
  | x :: xs => (mass x : Int) * score x + totalScore mass score xs

theorem total_le (mass : S → Nat) (score : S → Int) (xs : List S) (b : Int)
    (bound : ∀ x ∈ xs, score x ≤ b) :
    totalScore mass score xs ≤ totalMass mass xs * b := by
  induction xs with
  | nil => simp [totalScore, totalMass]
  | cons x xs ih =>
    have head := Int.mul_le_mul_of_nonneg_left (bound x (List.mem_cons_self ..))
      (show 0 ≤ (mass x : Int) from Int.ofNat_zero_le _)
    have tail := ih (fun y hy => bound y (List.mem_cons_of_mem _ hy))
    simpa only [totalScore, totalMass, Int.add_mul] using Int.add_le_add head tail

/-- For choices carrying finite integer masses, this actual deterministic
list member attains the weighted mean (expressed without division).
It can be applied at each prefix using the scaled conditional expectations
as scores; only outcomes of positive probability need be listed. -/
theorem choose_at_least_mean (mass : S → Nat) (score : S → Int) (x : S) (xs : List S) :
    best score x xs ∈ x :: xs ∧
    totalScore mass score (x :: xs) ≤ totalMass mass (x :: xs) * score (best score x xs) :=
  ⟨(best_spec score x xs).1, total_le _ _ _ _ (best_spec score x xs).2⟩

end FiniteAverage

section CyclicInsertion

/-- Integer sum over a list of outcomes, with multiplicity. -/
def total {A : Type u} (f : A → Int) : List A → Int
  | [] => 0
  | x :: xs => f x + total f xs

theorem total_map {A B : Type u} (f : B → Int) (g : A → B) (xs : List A) :
    total f (xs.map g) = total (fun x => f (g x)) xs := by
  induction xs with
  | nil => rfl
  | cons _ _ ih => simp [total, ih]

theorem total_append {A : Type u} (f : A → Int) (xs ys : List A) :
    total f (xs ++ ys) = total f xs + total f ys := by
  induction xs with
  | nil => simp [total]
  | cons _ _ ih => simp [total, ih, Int.add_assoc]

theorem total_flatMap {A B : Type u} (f : B → Int) (g : A → List B) (xs : List A) :
    total f (xs.flatMap g) = total (fun x => total f (g x)) xs := by
  induction xs with
  | nil => rfl
  | cons _ _ ih => simp [total, total_append, ih]

theorem total_congr_mem {A : Type u} (f g : A → Int) (xs : List A)
    (eqv : ∀ x ∈ xs, f x = g x) : total f xs = total g xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [total]
    rw [eqv x (List.mem_cons_self ..), ih (fun y hy => eqv y (List.mem_cons_of_mem _ hy))]

theorem total_affine {A : Type u} (f : A → Int) (k b : Int) (xs : List A) :
    total (fun x => k * f x + b) xs = k * total f xs + (xs.length : Int) * b := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih =>
    simp only [total, List.length_cons, Int.natCast_add, Int.ofNat_one, ih, Int.add_mul, Int.mul_add,
      Int.one_mul]
    omega

theorem total_perm {A : Type u} (f : A → Int) {xs ys : List A} (h : xs.Perm ys) :
    total f xs = total f ys := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [total, ih]
  | swap => simp [total, Int.add_assoc, Int.add_left_comm]
  | trans _ _ h₁ h₂ => exact h₁.trans h₂

/-- Keep the distinguished first city out of the list. These are all
possible directed gaps, including the gap immediately before returning
to the distinguished city. -/
def insertions (z : V) : List V → List (List V)
  | [] => [[z]]
  | x :: xs => (z :: x :: xs) :: (insertions z xs).map (x :: ·)

theorem insertion_count (z : V) (xs : List V) :
    (insertions z xs).length = xs.length + 1 := by
  induction xs <;> simp [insertions, *]

theorem insertion_perm {z : V} {ys xs : List V} (h : ys ∈ insertions z xs) :
    ys.Perm (z :: xs) := by
  induction xs generalizing ys with
  | nil => simpa [insertions] using h
  | cons a xs ih =>
    simp only [insertions, List.mem_cons, List.mem_map] at h
    rcases h with rfl | ⟨qs, hq, rfl⟩
    · exact .refl _
    · exact ((ih hq).cons a).trans (List.Perm.swap ..)

/-- Across the actual insertions, each old directed edge survives once per
slot other than its own. Each edge from an old vertex to the new one, or
from the new one to an old vertex, is inserted in its one designated slot. -/
theorem insertion_weight (w : V → V → Int) (a b z : V) (xs : List V) :
    total (fun ys => walk w a ys b) (insertions z xs) =
      (xs.length : Int) * walk w a xs b + w a z + w z b +
      total (fun x => w x z + w z x) xs := by
  induction xs generalizing a with
  | nil => simp [total, walk, insertions]
  | cons x xs ih =>
    simp only [insertions, total, total_map, walk]
    have h := total_affine (fun ys => walk w x ys b) 1 (w a x) (insertions z xs)
    simp only [Int.one_mul] at h
    rw [show (fun ys => w a x + walk w x ys b) =
      (fun ys => walk w x ys b + w a x) by funext ys; omega, h, insertion_count, ih]
    simp only [List.length_cons, Int.natCast_add, Int.ofNat_one, Int.add_mul, Int.mul_add, Int.one_mul]
    omega

/-- Start with the two-block cycle a,b. Insert each subsequent distinct
block in every directed gap of the cycle. Every outcome remains a real
cyclic order, represented by a list with the distinguished first block omitted. -/
def orders (b : V) : List V → List (List V)
  | [] => [[b]]
  | z :: zs => (orders b zs).flatMap (insertions z)

theorem order_perm {b : V} {tail xs : List V} (h : tail ∈ orders b xs) :
    tail.Perm (xs ++ [b]) := by
  induction xs generalizing tail with
  | nil =>
    simp [orders] at h
    subst tail
    exact .refl _
  | cons z zs ih =>
    obtain ⟨prev, hp, ht⟩ := List.mem_flatMap.mp h
    exact (insertion_perm ht).trans ((ih hp).cons z)

def copies : Nat → Int
  | 0 => 1
  | n+1 => (n+1 : Nat) * copies n

theorem uniform_flatMap_length {A B : Type u} (xs : List A) (g : A → List B)
    (k : Nat) (uniform : ∀ x ∈ xs, (g x).length = k) :
    (xs.flatMap g).length = xs.length * k := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.add_mul,
      Nat.one_mul, uniform x (List.mem_cons_self ..), ih (fun y hy => uniform y
      (List.mem_cons_of_mem _ hy))]
    omega

theorem order_count (b : V) (xs : List V) :
    ((orders b xs).length : Int) = ((xs.length : Int)+1) * copies xs.length := by
  induction xs with
  | nil => simp [orders, copies]
  | cons z xs ih =>
    have lengths : ∀ t ∈ orders b xs, (insertions z t).length = xs.length + 2 := by
      intro t ht
      rw [insertion_count, (order_perm ht).length_eq]
      simp [Nat.add_assoc]
    simp only [orders, uniform_flatMap_length _ _ _ lengths, Int.natCast_mul, ih,
      List.length_cons, copies, Int.natCast_add, Int.ofNat_one]
    simp [Int.mul_comm, Int.mul_left_comm, Int.mul_assoc, Int.add_assoc]

/-- The sum of w over every ordered pair of different positions in
the vertex list a,b,xs. It counts positions even when identities repeat. -/
def directedPairs (w : V → V → Int) (a b : V) : List V → Int
  | [] => w a b + w b a
  | z :: zs => directedPairs w a b zs +
    (w a z + w z a + w b z + w z b + total (fun x => w x z + w z x) zs)

theorem sum_order_weights (w : V → V → Int) (a b : V) (xs : List V) :
    total (fun t => walk w a t a) (orders b xs) =
      copies xs.length * directedPairs w a b xs := by
  induction xs with
  | nil => simp [orders, copies, total, walk, directedPairs]
  | cons z xs ih =>
    let k := (xs.length : Int)+1
    let inc := w a z + w z a + w b z + w z b + total (fun x => w x z + w z x) xs
    have step : ∀ t ∈ orders b xs,
        total (fun s => walk w a s a) (insertions z t) = k * walk w a t a + inc := by
      intro t ht
      have perm := order_perm ht
      rw [insertion_weight, perm.length_eq, total_perm _ perm, total_append]
      simp only [k, inc, List.length_append, List.length_singleton, Int.natCast_add, Int.ofNat_one, total]
      omega
    change total _ ((orders b xs).flatMap _) = _
    rw [total_flatMap, total_congr_mem _ _ _ step, total_affine, ih, order_count]
    simp only [copies, directedPairs, List.length_cons, Int.natCast_add, Int.ofNat_one, k, inc,
      Int.mul_add, Int.mul_assoc]

/-- The exact expectation identity after multiplying by the number of
outcomes and by q−1, where q = xs.length+2. It applies in particular to
the indicator of a single directed arc and to rational connector weights
scaled to integers. The product on the right uses every ordered pair. -/
theorem directed_order_average (w : V → V → Int) (a b : V) (xs : List V) :
    ((xs.length : Int)+1) * total (fun t => walk w a t a) (orders b xs) =
    ((orders b xs).length : Int) * directedPairs w a b xs := by
  rw [sum_order_weights, order_count, Int.mul_assoc]

theorem first_insertion (z : V) (xs : List V) : z :: xs ∈ insertions z xs := by
  cases xs <;> simp [insertions]

theorem canonical_order (b : V) (xs : List V) : xs ++ [b] ∈ orders b xs := by
  induction xs with
  | nil => simp [orders]
  | cons x xs ih => exact List.mem_flatMap.mpr ⟨xs ++ [b], ih, first_insertion ..⟩

theorem nonpos_member {A : Type u} (f : A → Int) (xs : List A) (nonempty : xs ≠ [])
    (h : total f xs ≤ 0) : ∃ x ∈ xs, f x ≤ 0 := by
  induction xs with
  | nil => contradiction
  | cons a xs ih =>
    by_cases ha : f a ≤ 0
    · exact ⟨a, List.mem_cons_self .., ha⟩
    · simp only [total] at h
      have hs : xs ≠ [] := by intro e; subst xs; simp [total] at h; omega
      obtain ⟨v, hv, hcost⟩ := ih hs (by omega)
      exact ⟨v, List.mem_cons_of_mem _ hv, hcost⟩

theorem order_below_average (w : V → V → Int) (a b : V) (xs : List V) :
    ∃ t ∈ orders b xs, ((xs.length : Int)+1) * walk w a t a ≤ directedPairs w a b xs := by
  let k := (xs.length : Int)+1
  let d := directedPairs w a b xs
  have hh := canonical_order b xs
  have hn : orders b xs ≠ [] := by intro e; rw [e] at hh; contradiction
  have hz := directed_order_average w a b xs
  have h : total (fun t => k * walk w a t a + (-d)) (orders b xs) ≤ 0 := by
    rw [total_affine, Int.mul_neg]
    dsimp [k, d]
    omega
  obtain ⟨t, ht, hc⟩ := nonpos_member _ _ hn h
  exact ⟨t, ht, by change k * walk w a t a ≤ d; omega⟩

end CyclicInsertion

section Orientations

@[simp] theorem reverse_first (p : Path V) : p.reverse.first = p.last := by cases p <;> rfl
@[simp] theorem reverse_last (p : Path V) : p.reverse.last = p.first := by cases p <;> rfl

/-- The four endpoint occurrences include two copies of the same city for
an isolated path. No distinct-endpoint hypothesis is imposed. -/
def four (w : V → V → Int) (p q : Path V) : Int :=
  w p.first q.first + w p.first q.last + w p.last q.first + w p.last q.last

def remainingSlots (w : V → V → Int) (p : Path V) : List (Path V) → V → Int
  | [], z => 2 * (w p.first z + w p.last z)
  | r :: rs, z => four w p r + remainingSlots w r rs z

def scaledOpen (w : V → V → Int) (a : V) : List (Path V) → V → Int
  | [], z => 4 * w a z
  | r :: rs, z => 2 * (w a r.first + w a r.last) + remainingSlots w r rs z

/-- Exact fair-coin averaging at one undecided path, after fixing both
boundary vertices. It holds even with a single remaining path. -/
theorem split_orientation (w : V → V → Int) (a z : V) (r : Path V) (rs : List (Path V)) :
    2 * scaledOpen w a (r :: rs) z =
      (4*w a r.first + scaledOpen w r.last rs z) +
      (4*w a r.last + scaledOpen w r.first rs z) := by
  cases rs <;> simp only [scaledOpen, remainingSlots, four] <;> omega

theorem remaining_close (w : V → V → Int) (first p : Path V) (rest : List (Path V)) :
    remainingSlots w p rest first.first + remainingSlots w p rest first.last =
      2 * walk (four w) p rest first := by
  induction rest generalizing p with
  | nil => simp only [remainingSlots, walk, four]; omega
  | cons r rs ih =>
    have h := ih r
    simp only [remainingSlots, walk]
    omega

/-- Fairly choosing the first path's direction gives four times the expected
connector cost for this cyclic order. All other path directions are accounted
for by repeated application of split_orientation. -/
theorem close_orientation (w : V → V → Int) (p r : Path V) (rs : List (Path V)) :
    scaledOpen w p.last (r::rs) p.first + scaledOpen w p.first (r::rs) p.last =
      2 * walk (four w) p (r::rs) p := by
  have h := remaining_close w p r rs
  simp only [scaledOpen, walk, four]
  omega

/-- A deterministic conditional-expectation choice of every path direction.
The smaller conditional mean suffices for the minimum; negating w gives
the corresponding maximum. It needs no enumeration of direction words. -/
def openChoices (w : V → V → Int) (a z : V) : List (Path V) → List (Path V × Bool)
  | [] => []
  | p :: ps =>
    if 4*w a p.first + scaledOpen w p.last ps z ≤ 4*w a p.last + scaledOpen w p.first ps z
    then (p,false) :: openChoices w p.last z ps
    else (p,true) :: openChoices w p.first z ps

theorem openChoices_spec (w : V → V → Int) (a z : V) (ps : List (Path V)) :
    (openChoices w a z ps).map Prod.fst = ps ∧
    4 * connectors w a ((openChoices w a z ps).map orient) z ≤ scaledOpen w a ps z := by
  induction ps generalizing a with
  | nil => simp [openChoices, scaledOpen, connectors]
  | cons p ps ih =>
    have h := split_orientation w a z p ps
    obtain ⟨he₁,hc₁⟩ := ih p.last
    obtain ⟨he₂,hc₂⟩ := ih p.first
    simp only [openChoices]
    split
    · rename_i hbr
      simp only [List.map_cons, orient, Bool.false_eq_true, if_false, connectors, he₁,
        true_and]
      omega
    · rename_i hbr
      simp only [List.map_cons, orient, if_true, connectors, he₂, reverse_first, reverse_last,
        true_and]
      omega

theorem fixed_order_below (w : V → V → Int) (p r : Path V) (rs : List (Path V)) :
    ∃ (head : Path V × Bool) (tail : List (Path V × Bool)),
       (head::tail).map Prod.fst = p :: r :: rs ∧
       4 * connectors w (orient head).last (tail.map orient) (orient head).first ≤
       walk (four w) p (r::rs) p := by
  have h := close_orientation w p r rs
  let qs := r::rs
  by_cases hbr : scaledOpen w p.last qs p.first ≤ scaledOpen w p.first qs p.last
  · obtain ⟨he,hc⟩ := openChoices_spec w p.last p.first qs
    refine ⟨(p,false), openChoices w p.last p.first qs, by simp [he, qs], ?_⟩
    change 4 * connectors w p.last _ p.first ≤ _
    change scaledOpen w p.last qs p.first + scaledOpen w p.first qs p.last = _ at h
    omega
  · obtain ⟨he,hc⟩ := openChoices_spec w p.first p.last qs
    refine ⟨(p,true), openChoices w p.first p.last qs, by simp [he, qs], ?_⟩
    simp only [orient, if_true, reverse_first, reverse_last]
    change scaledOpen w p.last qs p.first + scaledOpen w p.first qs p.last = _ at h
    omega

/-- A joint statement about the actual input paths, their possible cyclic
orders and directions, and the cost of the spelled-out Hamiltonian tour.
The denominator is four times the number of other paths. -/
theorem splice_below_average (w : V → V → Int) (sym : ∀ u v, w u v = w v u)
    (a b : Path V) (xs : List (Path V)) :
    ∃ choices : List (Path V × Bool), (choices.map Prod.fst).Perm (a :: b :: xs) ∧
      (4*((xs.length : Int)+1)) *
      (cycleCost w (cities (choices.map orient)) - insides w (a::b::xs)) ≤
      directedPairs (four w) a b xs := by
  obtain ⟨t, ht, hc⟩ := order_below_average (four w) a b xs
  have perm := order_perm ht
  have rearr : t.Perm (b::xs) :=
    perm.trans (by simp)
  cases t with
  | nil =>
    have h := rearr.length_eq
    simp at h
  | cons r rest =>
    obtain ⟨head, tail, he, hcost⟩ := fixed_order_below w a r rest
    have hperm : ((head::tail).map Prod.fst).Perm (a :: b :: xs) := he ▸ rearr.cons a
    refine ⟨head :: tail, hperm, ?_⟩
    rw [splice_cost w sym head tail _ hperm]
    have hh := Int.mul_le_mul_of_nonneg_left hcost
      (show 0 ≤ (xs.length : Int)+1 by omega)
    rw [← Int.mul_assoc, Int.mul_comm ((xs.length : Int)+1) 4] at hh
    rw [show ∀ A B : Int, A+B-A = B from fun A B => by omega]
    exact Int.le_trans hh hc

end Orientations

section EndpointCounts

theorem total_neg {A : Type u} (f : A → Int) (xs : List A) :
    total (fun x => -f x) xs = - total f xs := by
  induction xs <;> simp [total, *, Int.neg_add]

theorem walk_neg (w : V → V → Int) (a : V) (xs : List V) (z : V) :
    walk (fun i j => -w i j) a xs z = -walk w a xs z := by
  induction xs generalizing a <;> simp [walk, *, Int.neg_add]

theorem cycle_neg (w : V → V → Int) (xs : List V) :
    cycleCost (fun i j => -w i j) xs = -cycleCost w xs := by
  cases xs <;> simp [cycleCost, walk_neg]

theorem inside_neg (w : V → V → Int) (p : Path V) :
    inside (fun i j => -w i j) p = -inside w p := by
  cases p <;> simp [inside, walk_neg]

theorem insides_neg (w : V → V → Int) (ps : List (Path V)) :
    insides (fun i j => -w i j) ps = -insides w ps := by
  induction ps <;> simp [insides, inside_neg, *, Int.neg_add]

theorem four_neg (w : V → V → Int) :
    four (fun i j => -w i j) = fun p q => -four w p q := by
  funext p q
  simp [four, Int.neg_add]

theorem directedPairs_neg (w : V → V → Int) (a b : V) (xs : List V) :
    directedPairs (fun i j => -w i j) a b xs = -directedPairs w a b xs := by
  induction xs with
  | nil => simp [directedPairs, Int.neg_add]
  | cons z zs ih =>
    simp only [directedPairs, ih, ← Int.neg_add, total_neg]

theorem splice_above_average (w : V → V → Int) (sym : ∀ u v, w u v = w v u)
    (a b : Path V) (xs : List (Path V)) :
    ∃ choices : List (Path V × Bool), (choices.map Prod.fst).Perm (a :: b :: xs) ∧
      directedPairs (four w) a b xs ≤ (4*((xs.length : Int)+1)) *
      (cycleCost w (cities (choices.map orient)) - insides w (a::b::xs)) := by
  obtain ⟨choices, hperm, h⟩ := splice_below_average (fun u v => -w u v)
    (fun u v => congrArg Neg.neg (sym u v)) a b xs
  refine ⟨choices,hperm,?_⟩
  rw [cycle_neg, insides_neg, four_neg, directedPairs_neg] at h
  rw [show ∀ A B : Int, -A - -B = -(A-B) from fun A B => by omega, Int.mul_neg] at h
  omega

theorem mixed_total {A : Type u} (f g : A → Int) (z : A) (xs : List A) :
    total (fun t => f t * g z + f z * g t) xs =
    total f xs * g z + f z * total g xs := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih => simp only [total, ih, Int.add_mul, Int.mul_add]; omega

theorem pairs_product {A : Type u} (f g : A → Int) (a b : A) (xs : List A) :
    directedPairs (fun p q => f p * g q) a b xs + total (fun x => f x * g x) (a::b::xs) =
    total f (a::b::xs) * total g (a::b::xs) := by
  induction xs with
  | nil => simp only [directedPairs,total,Int.add_zero,Int.mul_add,Int.add_mul]; omega
  | cons z xs ih =>
    simp only [directedPairs,mixed_total,total,Int.mul_add,Int.add_mul] at ih ⊢
    omega

theorem total_pair_add {A : Type u} (f g : A → Int) (xs : List A) :
    total (fun x => f x + g x) xs = total f xs + total g xs := by
  induction xs <;> simp [total, *, Int.add_assoc, Int.add_left_comm, Int.add_comm]

theorem directedPairs_add (w w' : V → V → Int) (a b : V) (xs : List V) :
    directedPairs (fun p q => w p q + w' p q) a b xs =
    directedPairs w a b xs + directedPairs w' a b xs := by
  induction xs with
  | nil => simp [directedPairs, Int.add_assoc, Int.add_comm, Int.add_left_comm]
  | cons z zs ih =>
    simp only [directedPairs, ih]
    rw [show (fun x => w x z + w' x z + (w z x + w' z x)) =
      (fun x => (w x z + w z x) + (w' x z + w' z x)) by funext x; omega, total_pair_add]
    omega

def flag [DecidableEq V] (city target : V) : Int := if city = target then 1 else 0

def slots [DecidableEq V] (city : V) (p : Path V) : Int :=
  flag p.first city + flag p.last city

/-- Edge test for the unordered physical pair u,v, with u ≠ v in its
probabilistic interpretation. -/
def edgeTest [DecidableEq V] (u v i j : V) : Int :=
  flag i u * flag j v + flag i v * flag j u

theorem four_edgeTest [DecidableEq V] (u v : V) :
    four (edgeTest u v) = fun p q =>
      slots u p * slots v q + slots v p * slots u q := by
  funext p q
  simp only [four, edgeTest, slots, Int.mul_add, Int.add_mul]
  omega

/-- Suppose the physical endpoints u and v are in different paths: on
every individual path their endpoint multiplicities have zero product.
The numerator for the undirected edge test is precisely twice the
product of the two endpoint multiplicities in the whole forest. With
the denominator 4(q−1) proved above this gives q_u q_v/[2(q−1)]. -/
theorem distant_pair_count [DecidableEq V] (u v : V) (a b : Path V) (xs : List (Path V))
    (diff : ∀ p ∈ a::b::xs, slots u p * slots v p = 0) :
    directedPairs (four (edgeTest u v)) a b xs =
      2 * (total (slots u) (a::b::xs) * total (slots v) (a::b::xs)) := by
  rw [four_edgeTest, directedPairs_add]
  have za : total (fun p => slots u p * slots v p) (a::b::xs) = 0 := by
    rw [total_congr_mem _ (fun _ => 0) _ diff]
    have zero (ls : List (Path V)) : total (fun _ => 0) ls = 0 := by
      induction ls <;> simp [total, *]
    exact zero _
  have zb : total (fun p => slots v p * slots u p) (a::b::xs) = 0 := by
    simpa only [Int.mul_comm] using za
  have huv := pairs_product (slots u) (slots v) a b xs
  have hvu := pairs_product (slots v) (slots u) a b xs
  rw [za, Int.add_zero] at huv
  rw [zb, Int.add_zero, Int.mul_comm (total (slots v) _)] at hvu
  rw [huv,hvu]; omega

end EndpointCounts

section JointLaw

def directions : List (Path V) → List (List (Path V × Bool))
  | [] => [[]]
  | p :: ps =>
    (directions ps).map ((p,false) :: ·) ++ (directions ps).map ((p,true) :: ·)

def directionCount : Nat → Nat
  | 0 => 1
  | n+1 => directionCount n + directionCount n

theorem direction_count (ps : List (Path V)) :
    (directions ps).length = directionCount ps.length := by
  induction ps <;> simp [directions, directionCount, *]

theorem direction_forgets {ps : List (Path V)} {out : List (Path V × Bool)}
    (h : out ∈ directions ps) : out.map Prod.fst = ps := by
  induction ps generalizing out with
  | nil =>
    simp [directions] at h
    subst out
    rfl
  | cons p ps ih =>
    simp only [directions, List.mem_append, List.mem_map] at h
    rcases h with ⟨out, ho, rfl⟩ | ⟨out, ho, rfl⟩ <;> simp [ih ho]

theorem total_shift {A : Type u} (f : A → Int) (b : Int) (xs : List A) :
    total (fun x => b + f x) xs = (xs.length : Int)*b + total f xs := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih =>
    simp only [total, ih, List.length_cons, Int.natCast_add, Int.ofNat_one, Int.add_mul,
      Int.one_mul]
    omega

theorem orientation_open_sum (w : V → V → Int) (a z : V) (ps : List (Path V)) :
    4 * total (fun ch => connectors w a (ch.map orient) z) (directions ps) =
      (directionCount ps.length : Int) * scaledOpen w a ps z := by
  induction ps generalizing a with
  | nil => simp [directions, directionCount, total, scaledOpen, connectors]
  | cons p ps ih =>
    have h₁ := ih p.last
    have h₂ := ih p.first
    let c := (directionCount ps.length : Int)
    have h := congrArg (fun t => c*t) (split_orientation w a z p ps)
    change c*(2*scaledOpen w a (p::ps) z) = _ at h
    simp only [Int.mul_add, Int.mul_left_comm c 2, Int.mul_left_comm c 4] at h
    simp only [directions, total_append, total_map, List.map_cons, orient, Bool.false_eq_true,
      if_false, if_true, connectors, reverse_last, reverse_first, total_shift, direction_count,
      directionCount, List.length_cons, Int.natCast_add, Int.add_mul]
    dsimp [c] at h
    omega

def actualConnect (w : V → V → Int) : List (Path V × Bool) → Int
  | [] => 0
  | x::xs => connectors w (orient x).last (xs.map orient) (orient x).first

theorem orientation_cycle_sum (w : V → V → Int) (p r : Path V) (rs : List (Path V)) :
    4 * total (actualConnect w) (directions (p::r::rs)) =
    (directionCount (p::r::rs).length : Int) * walk (four w) p (r::rs) p := by
  let ps := r::rs
  have h₁ := orientation_open_sum w p.last p.first ps
  have h₂ := orientation_open_sum w p.first p.last ps
  have h := congrArg (fun t => (directionCount ps.length : Int)*t)
    (close_orientation w p r rs)
  change (directionCount ps.length : Int) * (scaledOpen w p.last ps p.first +
    scaledOpen w p.first ps p.last) = _ at h
  simp only [Int.mul_add, Int.mul_left_comm (directionCount ps.length : Int) 2] at h
  change 4 * total (actualConnect w) ((directions ps).map ((p,false):: ·) ++
    (directions ps).map ((p,true):: ·)) = (directionCount (ps.length+1) : Int) * _
  rw [show (directionCount (ps.length+1) : Int) = (directionCount ps.length : Int) +
    (directionCount ps.length : Int) from Int.natCast_add ..]
  simp only [total_append, total_map, actualConnect, orient, Bool.false_eq_true, if_false,
    if_true, reverse_first, reverse_last, Int.add_mul]
  omega

/-- Every listed member is an oriented ordering of all input paths. -/
def allGlue (a b : Path V) (xs : List (Path V)) :=
  (orders b xs).flatMap (fun tail => directions (a::tail))

theorem allGlue_perm {a b : Path V} {xs : List (Path V)} {ch : List (Path V × Bool)}
    (h : ch ∈ allGlue a b xs) : (ch.map Prod.fst).Perm (a::b::xs) := by
  obtain ⟨t, ht, hc⟩ := List.mem_flatMap.mp h
  rw [direction_forgets hc]
  exact ((order_perm ht).trans (by simp)).cons a

theorem allGlue_count (a b : Path V) (xs : List (Path V)) :
    (allGlue a b xs).length = (orders b xs).length * directionCount (xs.length+2) := by
  apply uniform_flatMap_length
  intro t ht
  rw [direction_count, List.length_cons, (order_perm ht).length_eq]
  simp [Nat.add_assoc]

theorem total_scale {A : Type u} (f : A → Int) (k : Int) (xs : List A) :
    total (fun x => k * f x) xs = k * total f xs := by
  simpa only [Int.add_zero, Int.mul_zero] using total_affine f k 0 xs

/-- Exact finite joint expectation over actual cyclic arrangements of the
paths with all independent directions, valid also for two paths and
singleton paths. There are q = xs.length+2 blocks. -/
theorem actual_connector_average (w : V → V → Int) (a b : Path V) (xs : List (Path V)) :
    (4*((xs.length : Int)+1)) * total (actualConnect w) (allGlue a b xs) =
      ((allGlue a b xs).length : Int) * directedPairs (four w) a b xs := by
  let k := (xs.length : Int)+1
  let c := (directionCount (xs.length+2) : Int)
  have step (t : List (Path V)) (ht : t ∈ orders b xs) :
      4 * total (actualConnect w) (directions (a::t)) = c * walk (four w) a t a := by
    have hp := (order_perm ht).length_eq
    have len : (a::t).length = xs.length+2 := by simp at hp; simp; omega
    cases t with
    | nil => simp at hp
    | cons r rest => simpa only [len, c] using orientation_cycle_sum w a r rest
  have fourSum :
      4 * total (actualConnect w) (allGlue a b xs) =
      c * total (fun t => walk (four w) a t a) (orders b xs) := by
    rw [allGlue, total_flatMap, ← total_scale, total_congr_mem _ _ _ step, total_scale]
  have hh := congrArg (fun i => c*i) (directed_order_average (four w) a b xs)
  change (4*k) * total (actualConnect w) (allGlue a b xs) = _
  rw [Int.mul_comm 4 k, Int.mul_assoc, fourSum, Int.mul_left_comm k c]
  rw [allGlue_count, Int.natCast_mul, Int.mul_comm _ (directionCount (xs.length+2) : Int),
    Int.mul_assoc]
  exact hh

/-- Exact edge-level frequency, as a cross-multiplied expectation of the
edge's actual occurrence count. The endpoint test automatically counts
the two available slots of an isolated vertex. -/
theorem distant_edge_frequency [DecidableEq V] (u v : V) (a b : Path V) (xs : List (Path V))
    (diff : ∀ p ∈ a::b::xs, slots u p * slots v p = 0) :
    (2*((xs.length : Int)+1)) * total (actualConnect (edgeTest u v)) (allGlue a b xs) =
    ((allGlue a b xs).length : Int) *
      (total (slots u) (a::b::xs)*total (slots v) (a::b::xs)) := by
  have h := actual_connector_average (edgeTest u v) a b xs
  rw [distant_pair_count u v a b xs diff, Int.mul_left_comm _ 2] at h
  rw [show ∀ k : Int, 4*k = 2*(2*k) from fun k => by omega, Int.mul_assoc] at h
  omega

end JointLaw

section GreedyConstruction

def selectBest {A : Type u} (score : A → Int) (fallback : A) : List A → A
  | [] => fallback
  | x::xs => best score x xs

theorem total_bound {A : Type u} (f : A → Int) (xs : List A) (k : Int)
    (h : ∀ x ∈ xs, f x ≤ k) : total f xs ≤ (xs.length : Int)*k := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih =>
    have hh := h x (List.mem_cons_self ..)
    have ht := ih (fun v hv => h v (List.mem_cons_of_mem _ hv))
    simp only [total, List.length_cons, Int.natCast_add, Int.ofNat_one, Int.add_mul, Int.one_mul]
    omega

theorem select_spec {A : Type u} (score : A → Int) (fallback : A) (xs : List A)
    (hn : xs ≠ []) :
    selectBest score fallback xs ∈ xs ∧
    total score xs ≤ (xs.length : Int) * score (selectBest score fallback xs) := by
  cases xs with
  | nil => contradiction
  | cons x xs => exact ⟨(best_spec score x xs).1, total_bound _ _ _ (best_spec score x xs).2⟩

/-- Only the insertion slots of the single retained cycle are tried. -/
def greedyOrder (w : V → V → Int) (a b : V) : List V → List V
  | [] => [b]
  | z::zs =>
    let old := greedyOrder w a b zs
    selectBest (fun t => walk w a t a) (z::old) (insertions z old)

theorem greedy_spec (w : V → V → Int) (a b : V) (xs : List V) :
    (greedyOrder w a b xs).Perm (xs++[b]) ∧
    directedPairs w a b xs ≤ ((xs.length : Int)+1) * walk w a (greedyOrder w a b xs) a := by
  induction xs with
  | nil => simp [greedyOrder, directedPairs, walk]
  | cons z xs ih =>
    let old := greedyOrder w a b xs
    let cost := fun t => walk w a t a
    have hp : old.Perm (xs++[b]) := ih.1
    have hlen : old.length = xs.length+1 := by simpa using hp.length_eq
    have hh := first_insertion z old
    have hn : insertions z old ≠ [] := by intro e; rw [e] at hh; contradiction
    obtain ⟨hmem,hcost⟩ := select_spec cost (z::old) (insertions z old) hn
    refine ⟨(insertion_perm hmem).trans (hp.cons z), ?_⟩
    have htotal := insertion_weight w a a z old
    rw [hlen, total_perm _ hp, total_append] at htotal
    simp only [total, Int.add_zero, Int.natCast_add, Int.ofNat_one] at htotal
    rw [insertion_count, hlen] at hcost
    simp only [Int.natCast_add, Int.ofNat_one] at hcost
    have hold : directedPairs w a b xs ≤ ((xs.length : Int)+1) * walk w a old a := ih.2
    change directedPairs w a b xs + _ ≤ ((↑(xs.length+1) : Int)+1) *
      cost (selectBest cost (z::old) (insertions z old))
    simp only [Int.natCast_add, Int.ofNat_one]
    dsimp [cost] at hcost ⊢
    omega

def checkedSlots (w : V → V → Int) (a b : V) : List V → Nat
  | [] => 0
  | z::zs => checkedSlots w a b zs + (insertions z (greedyOrder w a b zs)).length

/-- q blocks require exactly (q−2)(q+1)/2 insertion candidates. The weight
of a trial cycle can be computed by one traversal of its vertex listing. -/
theorem checked_slots_quadratic (w : V → V → Int) (a b : V) (xs : List V) :
    2 * checkedSlots w a b xs = xs.length * (xs.length+3) := by
  induction xs with
  | nil => rfl
  | cons z xs ih =>
    simp only [checkedSlots, insertion_count, (greedy_spec w a b xs).1.length_eq,
      List.length_append, List.length_singleton, List.length_cons, List.length_nil, Nat.mul_add, Nat.add_mul,
      Nat.one_mul, Nat.mul_one] at ih ⊢
    omega

/-- Finish a prescribed cyclic order by deterministic conditional expectation
over orientations. -/
def orientCycle (w : V → V → Int) (p : Path V) (tail : List (Path V)) :
    List (Path V × Bool) :=
  if scaledOpen w p.last tail p.first ≤ scaledOpen w p.first tail p.last
  then (p,false)::openChoices w p.last p.first tail
  else (p,true)::openChoices w p.first p.last tail

theorem orientCycle_spec (w : V → V → Int) (p r : Path V) (rs : List (Path V)) :
    (orientCycle w p (r::rs)).map Prod.fst = p::r::rs ∧
    4*actualConnect w (orientCycle w p (r::rs)) ≤ walk (four w) p (r::rs) p := by
  let tail := r::rs
  have hh := close_orientation w p r rs
  change scaledOpen w p.last tail p.first + scaledOpen w p.first tail p.last = _ at hh
  change (orientCycle w p tail).map Prod.fst = p::tail ∧ _
  by_cases h : scaledOpen w p.last tail p.first ≤ scaledOpen w p.first tail p.last
  · rw [show orientCycle w p (r::rs) = (p,false)::openChoices w p.last p.first tail by
        exact if_pos h]
    obtain ⟨he,hc⟩ := openChoices_spec w p.last p.first tail
    refine ⟨by simp [orientCycle,h,he], ?_⟩
    change 4*connectors w p.last _ p.first ≤ _
    omega
  · rw [show orientCycle w p (r::rs) = (p,true)::openChoices w p.first p.last tail by
        exact if_neg h]
    obtain ⟨he,hc⟩ := openChoices_spec w p.first p.last tail
    refine ⟨by simp [orientCycle,h,he], ?_⟩
    simp only [actualConnect,orient,if_true,reverse_last,reverse_first]
    omega

/-- Computable low-reward splice; reversing the weights constructs the
high-reward splice. The algorithm itself never enumerates all cyclic orders. -/
def greedyGlue (w : V → V → Int) (a b : Path V) (xs : List (Path V)) :
    List (Path V × Bool) :=
  orientCycle w a (greedyOrder (fun p q => -four w p q) a b xs)

theorem greedy_splice_below (w : V → V → Int) (sym : ∀ u v, w u v = w v u)
    (a b : Path V) (xs : List (Path V)) :
    let choices := greedyGlue w a b xs
    (choices.map Prod.fst).Perm (a::b::xs) ∧
    (4*((xs.length : Int)+1))*(cycleCost w (cities (choices.map orient))-insides w (a::b::xs))
       ≤ directedPairs (four w) a b xs := by
  obtain ⟨hp,hs⟩ := greedy_spec (fun p q => -four w p q) a b xs
  rw [directedPairs_neg, walk_neg, Int.mul_neg] at hs
  have hp' := hp.trans (show (xs++[b]).Perm (b::xs) by simp)
  unfold greedyGlue
  cases horder : greedyOrder (fun p q => -four w p q) a b xs with
  | nil => rw [horder] at hp'; have bad := hp'.length_eq; simp at bad
  | cons r rs =>
    rw [horder] at hp' hs
    obtain ⟨he,hc⟩ := orientCycle_spec w a r rs
    have hp'' : ((orientCycle w a (r::rs)).map Prod.fst).Perm (a::b::xs) := he ▸ hp'.cons a
    refine ⟨hp'', ?_⟩
    cases hout : orientCycle w a (r::rs) with
    | nil => rw [hout] at he; simp at he
    | cons head tail =>
      rw [hout] at hp'' hc
      rw [splice_cost w sym head tail _ hp'']
      rw [show ∀ A B : Int, A+B-A = B from fun A B => by omega]
      change 4*connectors w (orient head).last (tail.map orient) (orient head).first ≤ _ at hc
      have hh := Int.mul_le_mul_of_nonneg_left hc (show 0 ≤ (xs.length : Int)+1 by omega)
      rw [← Int.mul_assoc, Int.mul_comm ((xs.length : Int)+1) 4] at hh
      exact Int.le_trans hh (by omega)

theorem greedy_splice_above (w : V → V → Int) (sym : ∀ u v, w u v = w v u)
    (a b : Path V) (xs : List (Path V)) :
    let choices := greedyGlue (fun x y => -w x y) a b xs
    (choices.map Prod.fst).Perm (a::b::xs) ∧
    directedPairs (four w) a b xs ≤ (4*((xs.length : Int)+1))*
      (cycleCost w (cities (choices.map orient))-insides w (a::b::xs)) := by
  obtain ⟨hp,h⟩ := greedy_splice_below (fun x y => -w x y)
    (fun x y => congrArg Neg.neg (sym x y)) a b xs
  refine ⟨hp,?_⟩
  rw [cycle_neg, insides_neg, four_neg, directedPairs_neg] at h
  rw [show ∀ A B : Int, -A - -B = -(A-B) from fun A B => by omega, Int.mul_neg] at h
  omega

end GreedyConstruction
end PathSplice
