import Std

namespace CheapForest

abbrev Bits := Nat → Bool

def prepend (z : Bool) (s : Bits) : Bits
  | 0 => z
  | i+1 => s i

-- An unnormalized finite expectation over independent fair signs.
def cube : Nat → (Bits → Nat) → Nat
  | 0, f => f (fun _ => false)
  | n+1, f => cube n (fun s => f (prepend false s)) +
              cube n (fun s => f (prepend true s))

theorem cube_const (n c : Nat) : cube n (fun _ => c) = 2^n*c := by
  induction n with
  | zero => simp [cube]
  | succ n ih =>
    rw [cube, ih, Nat.pow_succ, Nat.mul_comm (2^n) 2, Nat.mul_assoc]
    omega

theorem cube_add (n : Nat) (f g : Bits → Nat) :
    cube n (fun s => f s + g s) = cube n f + cube n g := by
  induction n generalizing f g with
  | zero => simp [cube]
  | succ n ih =>
    change cube n (fun s => f (prepend false s) + g (prepend false s)) +
           cube n (fun s => f (prepend true s) + g (prepend true s)) = _
    rw [ih, ih]
    simp only [cube]
    omega

theorem cube_scale (n c : Nat) (f : Bits → Nat) :
    cube n (fun s => c*f s) = c*cube n f := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih => simp only [cube, ih, Nat.mul_add]

theorem cube_mono (n : Nat) {f g : Bits → Nat} (h : ∀ s, f s ≤ g s) :
    cube n f ≤ cube n g := by
  induction n generalizing f g with
  | zero => exact h _
  | succ n ih =>
    exact Nat.add_le_add (ih (fun s => h (prepend false s))) (ih (fun s => h (prepend true s)))

def q (special : Nat → Bool) (s : Bits) (i : Nat) : Nat :=
  if special i then (if s i then 2 else 0) else 1

@[simp] theorem q_succ (special : Nat → Bool) (z : Bool) (s : Bits) (i : Nat) :
    q special (prepend z s) (i+1) = q (fun j => special (j+1)) s i := by rfl

theorem q_first (special : Nat → Bool) (n i : Nat) (hi : i < n) :
    cube n (fun s => q special s i) = 2^n := by
  induction n generalizing special i with
  | zero => omega
  | succ n ih =>
    cases i with
    | zero =>
      cases h : special 0 <;> simp [cube, q, h, prepend, cube_const, Nat.pow_succ] <;> omega
    | succ i =>
      have h : i < n := by omega
      simp only [cube, q_succ, ih _ _ h, Nat.pow_succ]
      omega

theorem q_second (special : Nat → Bool) (n i j : Nat) (hi : i < n) (hj : j < n) (hne : i ≠ j) :
    cube n (fun s => q special s i * q special s j) = 2^n := by
  induction n generalizing special i j with
  | zero => omega
  | succ n ih =>
    cases i with
    | zero =>
      cases j with
      | zero => contradiction
      | succ j =>
        have h : j < n := by omega
        cases he : special 0 <;>
          simp [cube, q_succ, show ∀ z s, q special (prepend z s) 0 =
            (if special 0 then (if z then 2 else 0) else 1) by intros; rfl, he,
            cube_const, cube_scale, q_first _ n j h, Nat.pow_succ] <;> omega
    | succ i =>
      have hi' : i < n := by omega
      cases j with
      | zero =>
        cases he : special 0 <;>
          simp [cube, q_succ, show ∀ z s, q special (prepend z s) 0 =
            (if special 0 then (if z then 2 else 0) else 1) by intros; rfl, he,
            Nat.mul_comm, cube_const, cube_scale, q_first _ n i hi', Nat.pow_succ] <;> omega
      | succ j =>
        have hj' : j < n := by omega
        have hne' : i ≠ j := by omega
        simp only [cube, q_succ, ih _ _ _ hi' hj' hne', Nat.pow_succ]
        omega

def sumTo : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | n+1, f => sumTo n f + f n

theorem cube_sum (n m : Nat) (f : Bits → Nat → Nat) :
    cube n (fun s => sumTo m (f s)) = sumTo m (fun i => cube n (fun s => f s i)) := by
  induction m with
  | zero => simp [sumTo, cube_const]
  | succ m ih => simp only [sumTo, cube_add, ih]

theorem sumTo_congr (n : Nat) {f g : Nat → Nat} (h : ∀ i, i < n → f i = g i) :
    sumTo n f = sumTo n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumTo]
    rw [ih (fun i hi => h i (by omega)), h n (by omega)]

theorem sumTo_const (n c : Nat) : sumTo n (fun _ => c) = n*c := by
  induction n with
  | zero => simp [sumTo]
  | succ n ih => simp [sumTo, ih, Nat.succ_mul]

-- A forest is sampled with mass 2(p−1), exactly the denominator of an
-- endpoint joining probability. The normalizer does not depend on n's parity.
theorem tiltNormalizer (n : Nat) (special : Nat → Bool) (mass : Bits → Nat)
    (hm : ∀ s, mass s + 2 = sumTo n (q special s)) :
    cube n mass + 2^n*2 = n*2^n := by
  have eq : (fun s => mass s + 2) = (fun s => sumTo n (q special s)) := funext hm
  have h := congrArg (cube n) eq
  rw [cube_add, cube_const, cube_sum] at h
  have sum := sumTo_congr n (g := fun _ => 2^n) (fun i hi => q_first special n i hi)
  rw [sum, sumTo_const] at h
  exact h

structure WeightedEdge (n : Nat) where
  u : Fin n
  v : Fin n
  different : u ≠ v
  weight : Nat

def edgeSum {n : Nat} (edges : List (WeightedEdge n)) (f : WeightedEdge n → Nat) : Nat :=
  match edges with
  | [] => 0
  | e :: rest => f e + edgeSum rest f

theorem endpointMoment (n : Nat) (special : Nat → Bool) (edges : List (WeightedEdge n)) :
    cube n (fun s => edgeSum edges (fun e => e.weight *
      (q special s e.u.val * q special s e.v.val))) =
      2^n * edgeSum edges WeightedEdge.weight := by
  induction edges with
  | nil => simp [edgeSum, cube_const]
  | cons e edges ih =>
    have ne : e.u.val ≠ e.v.val := fun h => e.different (Fin.ext h)
    simp only [edgeSum, cube_add, cube_scale, q_second special n _ _ e.u.isLt e.v.isLt ne,
      ih, Nat.mul_add]
    rw [Nat.mul_comm e.weight]

theorem tiltNormalizerExact (n : Nat) (hn : 2 ≤ n) (special : Nat → Bool)
    (mass : Bits → Nat) (hm : ∀ s, mass s + 2 = sumTo n (q special s)) :
    cube n mass = 2^n*(n-2) := by
  have h := tiltNormalizer n special mass hm
  have decomp : n = n-2+2 := by omega
  have rhs : n * 2^n = 2^n*(n-2)+2^n*2 := by
    calc
      n * 2^n = (n-2+2) * 2^n := congrArg (fun x => x*2^n) decomp
      _ = 2^n*(n-2)+2^n*2 := by rw [Nat.add_mul, Nat.mul_comm (n-2), Nat.mul_comm 2]
  omega

-- Probabilities have been cleared of denominators. The joining inequality
-- is a statement on each individual forest, before any choice of its sign.
theorem minimum_bound (n : Nat) (hn : 2 ≤ n) (special : Nat → Bool)
    (mass : Bits → Nat) (hm : ∀ s, mass s + 2 = sumTo n (q special s))
    (edges : List (WeightedEdge n)) (minimum : Nat)
    (joining : ∀ s, minimum * mass s ≤ edgeSum edges (fun e => e.weight *
      (q special s e.u.val * q special s e.v.val))) :
    minimum*(n-2) ≤ edgeSum edges WeightedEdge.weight := by
  have h := cube_mono n joining
  rw [cube_scale, tiltNormalizerExact n hn special mass hm, endpointMoment] at h
  rw [Nat.mul_left_comm, ← Nat.mul_assoc] at h
  have pos : 0 < 2^n := Nat.pow_pos (by decide)
  exact Nat.le_of_mul_le_mul_left (by simpa [Nat.mul_assoc] using h) pos

inductive Path where
  | single (a : Nat)
  | edge (a b : Nat)
  | triple (a b c : Nat)
  deriving DecidableEq

def Path.cities : Path → List Nat
  | .single a => [a]
  | .edge a b => [a,b]
  | .triple a b c => [a,b,c]

def Path.ends : Path → List Nat
  | .single a => [a,a]
  | .edge a b => [a,b]
  | .triple a _ c => [a,c]

def Path.cost (w : Nat → Nat → Nat) : Path → Nat
  | .single _ => 0
  | .edge a b => w a b
  | .triple a b c => w a b + w b c

abbrev Forest := List Path
def vertices (f : Forest) := f.flatMap Path.cities
def endpoints (f : Forest) := f.flatMap Path.ends

def pathPairs (l : List (Nat × Nat)) := l.map (fun p => Path.edge p.1 p.2)
def pairCities (l : List (Nat × Nat)) := l.flatMap (fun p => [p.1,p.2])

def offsetPairs (a b : Nat) : List (Nat × Nat) → Forest
  | [] => [.edge a b]
  | (u,v) :: rest => .edge a u :: offsetPairs v b rest

theorem pairs_vertices (l : List (Nat × Nat)) :
    vertices (pathPairs l) = pairCities l := by
  induction l with
  | nil => rfl
  | cons p t ih => simpa [vertices, pathPairs, pairCities, Path.cities] using ih

theorem pairs_ends (l : List (Nat × Nat)) : endpoints (pathPairs l) = pairCities l := by
  induction l with
  | nil => rfl
  | cons p t ih => simpa [endpoints, pathPairs, pairCities, Path.ends] using ih

theorem offset_vertices (a b : Nat) (l : List (Nat × Nat)) :
    vertices (offsetPairs a b l) = a :: (pairCities l ++ [b]) := by
  induction l generalizing a with
  | nil => rfl
  | cons p t ih =>
    rcases p with ⟨u,v⟩
    change a :: u :: vertices (offsetPairs v b t) = _
    rw [ih]
    rfl

theorem offset_ends (a b : Nat) (l : List (Nat × Nat)) :
    endpoints (offsetPairs a b l) = a :: (pairCities l ++ [b]) := by
  induction l generalizing a with
  | nil => rfl
  | cons p t ih =>
    rcases p with ⟨u,v⟩
    change a :: u :: endpoints (offsetPairs v b t) = _
    rw [ih]
    rfl

-- The written cyclic order in an odd cycle is x,a,u₁,v₁,...,uᵣ,vᵣ,b.
-- In an even cycle the consecutive pairs include a derangement two-cycle.
inductive Cycle where
  | even (pairs : List (Nat × Nat))
  | odd (x a b : Nat) (pairs : List (Nat × Nat))

def Cycle.ordinary : Cycle → List Nat
  | .even pairs => pairCities pairs
  | .odd _ a b pairs => a :: (pairCities pairs ++ [b])

def Cycle.exceptional : Cycle → List Nat
  | .even _ => []
  | .odd x _ _ _ => [x]

def Cycle.forest (s : Bits) : Cycle → Forest
  | .even pairs => pathPairs pairs
  | .odd x a b pairs =>
    if s x then .single x :: offsetPairs a b pairs else .triple b x a :: pathPairs pairs

theorem Cycle.covers (c : Cycle) (s : Bits) :
    (vertices (c.forest s)).Perm (c.exceptional ++ c.ordinary) := by
  cases c with
  | even pairs => simp [Cycle.forest, Cycle.ordinary, Cycle.exceptional, pairs_vertices]
  | odd x a b pairs =>
    cases h : s x with
    | true =>
      change (vertices ((if s x then _ else _) : Forest)).Perm _
      simp only [h, ↓reduceIte]
      change (x :: vertices (offsetPairs a b pairs)).Perm (x :: a :: (pairCities pairs ++ [b]))
      rw [offset_vertices]
    | false =>
      change (vertices ((if s x then _ else _) : Forest)).Perm _
      simp only [h, Bool.false_eq_true, ↓reduceIte]
      change (b :: x :: a :: vertices (pathPairs pairs)).Perm (x :: a :: (pairCities pairs ++ [b]))
      rw [pairs_vertices]
      exact (List.perm_append_singleton _ _).symm

theorem Cycle.endCount (c : Cycle) (s : Bits) (v : Nat) :
    (endpoints (c.forest s)).count v =
      c.ordinary.count v + c.exceptional.count v * (if s v then 2 else 0) := by
  cases c with
  | even pairs => simp [Cycle.forest, Cycle.ordinary, Cycle.exceptional, pairs_ends]
  | odd x a b pairs =>
    cases hx : s x with
    | true =>
      simp only [Cycle.forest, hx, ↓reduceIte, Cycle.ordinary, Cycle.exceptional]
      change (x :: x :: endpoints (offsetPairs a b pairs)).count v = _
      rw [offset_ends]
      by_cases h : x = v
      · subst x; simp [hx, List.count_cons]
      · simp [List.count_cons, h, beq_iff_eq, Ne.symm h]
    | false =>
      simp only [Cycle.forest, hx, Bool.false_eq_true, ↓reduceIte, Cycle.ordinary, Cycle.exceptional]
      change (b :: a :: endpoints (pathPairs pairs)).count v = _
      rw [pairs_ends]
      by_cases h : x = v
      · subst x; simp [hx, List.count_cons, List.count_append]; omega
      · simp [List.count_cons, List.count_append, h, Ne.symm h, beq_iff_eq]; omega

def forestCost (w : Nat → Nat → Nat) : Forest → Nat
  | [] => 0
  | p :: rest => p.cost w + forestCost w rest

def walkCost (w : Nat → Nat → Nat) (a : Nat) : List Nat → Nat
  | [] => 0
  | b :: rest => w a b + walkCost w b rest

theorem offset_partition (w : Nat → Nat → Nat) (a b : Nat) (l : List (Nat × Nat)) :
    walkCost w a (pairCities l ++ [b]) =
    forestCost w (offsetPairs a b l) + forestCost w (pathPairs l) := by
  induction l generalizing a with
  | nil => simp [pairCities, walkCost, offsetPairs, forestCost, pathPairs, Path.cost]
  | cons p t ih =>
    rcases p with ⟨u,v⟩
    change w a u + (w u v + walkCost w v (pairCities t ++ [b])) =
      (w a u + forestCost w (offsetPairs v b t)) + (w u v + forestCost w (pathPairs t))
    rw [ih]
    omega

def Cycle.cost (w : Nat → Nat → Nat) : Cycle → Nat
  | .even [] => 0
  | .even ((a,b)::rest) => w a b + walkCost w b (pairCities rest ++ [a])
  | .odd x a b pairs => w x a + walkCost w a (pairCities pairs ++ [b]) + w b x

theorem Cycle.forest_cheap (c : Cycle) (s : Bits) (w : Nat → Nat → Nat) :
    forestCost w (c.forest s) ≤ c.cost w := by
  cases c with
  | even pairs =>
    cases pairs with
    | nil => exact Nat.le_refl _
    | cons p t =>
      rcases p with ⟨a,b⟩
      change w a b + forestCost w (pathPairs t) ≤ w a b + walkCost w b (pairCities t ++ [a])
      rw [offset_partition]
      omega
  | odd x a b pairs =>
    cases h : s x <;>
      simp [Cycle.forest, h, forestCost, Path.cost, Cycle.cost, offset_partition] <;> omega

def makeForest (cs : List Cycle) (s : Bits) := cs.flatMap (fun c => c.forest s)
def allCities (cs : List Cycle) := cs.flatMap (fun c => c.exceptional ++ c.ordinary)
def ordinaryCities (cs : List Cycle) := cs.flatMap Cycle.ordinary
def exceptionalCities (cs : List Cycle) := cs.flatMap Cycle.exceptional
def specialOf (cs : List Cycle) : Nat → Bool := fun v => decide (0 < (exceptionalCities cs).count v)

theorem makeForest_covers (cs : List Cycle) (s : Bits) :
    (vertices (makeForest cs s)).Perm (allCities cs) := by
  induction cs with
  | nil => exact List.Perm.nil
  | cons c cs ih =>
    change (vertices (c.forest s ++ makeForest cs s)).Perm
      ((c.exceptional ++ c.ordinary) ++ allCities cs)
    have eq : vertices (c.forest s ++ makeForest cs s) =
      vertices (c.forest s) ++ vertices (makeForest cs s) := by simp [vertices]
    rw [eq]
    exact (c.covers s).append ih

theorem allCount (cs : List Cycle) (v : Nat) :
    (allCities cs).count v = (ordinaryCities cs).count v + (exceptionalCities cs).count v := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    simp only [allCities, List.flatMap_cons, ordinaryCities, exceptionalCities, List.count_append] at *
    omega

theorem makeForest_endCount (cs : List Cycle) (s : Bits) (v : Nat) :
    (endpoints (makeForest cs s)).count v =
      (ordinaryCities cs).count v + (exceptionalCities cs).count v * (if s v then 2 else 0) := by
  induction cs with
  | nil => simp [endpoints, makeForest, ordinaryCities, exceptionalCities]
  | cons c cs ih =>
    change (endpoints (c.forest s ++ makeForest cs s)).count v = _
    have eq : endpoints (c.forest s ++ makeForest cs s) =
      endpoints (c.forest s) ++ endpoints (makeForest cs s) := by simp [endpoints]
    rw [eq, List.count_append, c.endCount, ih]
    simp only [ordinaryCities, exceptionalCities, List.flatMap_cons, List.count_append, Nat.add_mul]
    omega

theorem makeForest_profile (cs : List Cycle) (s : Bits) (v : Nat)
    (unique : (allCities cs).count v = 1) :
    (endpoints (makeForest cs s)).count v = q (specialOf cs) s v := by
  rw [makeForest_endCount]; rw [allCount] at unique
  by_cases h : (exceptionalCities cs).count v = 0
  · simp [q, specialOf, h]; omega
  · have h₁ : (exceptionalCities cs).count v = 1 := by omega
    have h₀ : (ordinaryCities cs).count v = 0 := by omega
    simp [q, specialOf, h₀, h₁]

theorem forestCost_append (w : Nat → Nat → Nat) (a b : Forest) :
    forestCost w (a++b) = forestCost w a + forestCost w b := by
  induction a with
  | nil => simp [forestCost]
  | cons p t ih => simp [forestCost, ih, Nat.add_assoc]

theorem makeForest_zero (cs : List Cycle) (s : Bits) (w : Nat → Nat → Nat)
    (zero : ∀ c ∈ cs, c.cost w = 0) : forestCost w (makeForest cs s) = 0 := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    change forestCost w (c.forest s ++ makeForest cs s) = 0
    rw [forestCost_append, ih (fun d hd => zero d (by simp [hd]))]
    have h := c.forest_cheap s w
    have h₀ := zero c (by simp)
    omega

def follows (d : Nat → Nat) (a : Nat) : List Nat → Nat → Prop
  | [], z => d a = z
  | y :: ys, z => d a = y ∧ follows d y ys z

def Cycle.certifies (d : Nat → Nat) : Cycle → Prop
  | .even [] => True
  | .even ((a,b) :: pairs) => d a = b ∧ follows d b (pairCities pairs) a
  | .odd x a b pairs => d x = a ∧ follows d a (pairCities pairs ++ [b]) x

theorem follows_walk_zero (d : Nat → Nat) (w : Nat → Nat → Nat)
    (a z : Nat) (ys : List Nat) (follow : follows d a ys z)
    (zero : ∀ i ∈ a::ys, w i (d i) = 0) : walkCost w a (ys ++ [z]) = 0 := by
  induction ys generalizing a with
  | nil =>
    change d a = z at follow
    have hz := zero a (by simp)
    simp [walkCost, ← follow, hz]
  | cons y ys ih =>
    rcases follow with ⟨head,tail⟩
    have ha : w a y = 0 := by rw [← head]; exact zero a (by simp)
    have ht := ih y tail (fun i hi => zero i (by simp [hi]))
    change w a y + walkCost w y (ys ++ [z]) = 0
    rw [ha, ht]

theorem walk_append_last (w : Nat → Nat → Nat) (a b z : Nat) (ys : List Nat) :
    walkCost w a ((ys ++ [b]) ++ [z]) = walkCost w a (ys ++ [b]) + w b z := by
  induction ys generalizing a with
  | nil => simp [walkCost]
  | cons y ys ih =>
    change w a y + walkCost w y ((ys ++ [b]) ++ [z]) = (w a y + walkCost w y (ys ++ [b])) + w b z
    rw [ih, Nat.add_assoc]

theorem Cycle.certified_zero (c : Cycle) (d : Nat → Nat) (w : Nat → Nat → Nat)
    (cert : c.certifies d) (zero : ∀ i ∈ c.exceptional ++ c.ordinary, w i (d i) = 0) :
    c.cost w = 0 := by
  cases c with
  | even pairs =>
    cases pairs with
    | nil => rfl
    | cons p pairs =>
      rcases p with ⟨a,b⟩
      change ∀ i ∈ a :: b :: pairCities pairs, w i (d i) = 0 at zero
      rcases cert with ⟨h,tail⟩
      have ha : w a b = 0 := by rw [← h]; exact zero a (by simp)
      have ht := follows_walk_zero d w b a (pairCities pairs) tail (fun i hi => zero i (by simp [hi]))
      change w a b + walkCost w b (pairCities pairs ++ [a]) = 0
      omega
  | odd x a b pairs =>
    change ∀ i ∈ x :: a :: (pairCities pairs ++ [b]), w i (d i) = 0 at zero
    rcases cert with ⟨h,tail⟩
    have hx : w x a = 0 := by rw [← h]; exact zero x (by simp)
    have ht := follows_walk_zero d w a x (pairCities pairs ++ [b]) tail
      (fun i hi => zero i (by simp [hi]))
    rw [walk_append_last] at ht
    change w x a + walkCost w a (pairCities pairs ++ [b]) + w b x = 0
    omega

theorem makeForest_fromAssignment (n : Nat) (cs : List Cycle) (s : Bits)
    (d : Nat → Nat) (w : Nat → Nat → Nat) (cert : ∀ c ∈ cs, c.certifies d)
    (all : (allCities cs).Perm (List.range n)) (h : ∀ i < n, w i (d i) = 0) :
    forestCost w (makeForest cs s) = 0 := by
  apply makeForest_zero
  intro c hc
  apply c.certified_zero d w (cert c hc)
  intro i hi
  apply h
  exact List.mem_range.mp (all.mem_iff.mp (List.mem_flatMap.mpr ⟨c,hc,hi⟩))

theorem end_length (f : Forest) : (endpoints f).length = 2*f.length := by
  induction f with
  | nil => rfl
  | cons p f ih =>
    cases p <;> simp [endpoints, Path.ends] at * <;> omega

theorem cities_bound (f : Forest) : (vertices f).length ≤ 3*f.length := by
  induction f with
  | nil => decide
  | cons p f ih =>
    cases p <;> simp [vertices, Path.cities] at * <;> omega

theorem end_mem (f : Forest) (v : Nat) (h : v ∈ endpoints f) : v ∈ vertices f := by
  induction f with
  | nil => simp [endpoints] at h
  | cons p f ih =>
    change v ∈ p.ends ++ endpoints f at h
    change v ∈ p.cities ++ vertices f
    rcases List.mem_append.mp h with h | h
    · apply List.mem_append.mpr
      apply Or.inl
      cases p <;> simp [Path.ends, Path.cities] at h ⊢
      · exact h
      · exact h
      · exact h.elim Or.inl (fun e => Or.inr (Or.inr e))
    · exact List.mem_append.mpr (Or.inr (ih h))

theorem sumTo_add (n : Nat) (f g : Nat → Nat) :
    sumTo n (fun i => f i + g i) = sumTo n f + sumTo n g := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sumTo, ih]; omega

theorem sumTo_indicator (n a : Nat) :
    sumTo n (fun i => if a = i then 1 else 0) = if a < n then 1 else 0 := by
  induction n with
  | zero => simp [sumTo]
  | succ n ih => simp only [sumTo, ih]; split <;> split <;> split <;> omega

theorem sumTo_count (n : Nat) (L : List Nat) (bounded : ∀ i ∈ L, i < n) :
    sumTo n (fun i => L.count i) = L.length := by
  induction L with
  | nil => simp [sumTo_const]
  | cons a L ih =>
    have hv := bounded a (by simp)
    have hr := ih (fun i hi => bounded i (by simp [hi]))
    have eq : (fun i => (a::L).count i) = (fun i => L.count i + (if a=i then 1 else 0)) := by
      funext i; by_cases h : a=i <;> simp [List.count_cons, h, beq_iff_eq]
    rw [eq, sumTo_add, hr, sumTo_indicator, if_pos hv]
    rfl

theorem range_count_at (n i : Nat) : (List.range n).count i = if i < n then 1 else 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.count_append, ih]
    by_cases hi : i < n <;> by_cases he : i = n <;>
      simp [List.count_cons, hi, he, beq_iff_eq] <;> split <;> omega

theorem physicalMass (n : Nat) (cs : List Cycle) (s : Bits) (hn : 4 ≤ n)
    (all : (allCities cs).Perm (List.range n)) :
    (2*((makeForest cs s).length-1)) + 2 = sumTo n (q (specialOf cs) s) := by
  let f := makeForest cs s
  have cover : (vertices f).Perm (List.range n) := (makeForest_covers cs s).trans all
  have hlen : (vertices f).length = n := by simpa using cover.length_eq
  have hp : 2 ≤ f.length := by have := cities_bound f; omega
  have hsum := sumTo_count n (endpoints f) (fun i hi => List.mem_range.mp (cover.mem_iff.mp (end_mem f i hi)))
  have qeq := sumTo_congr n (f := fun i => (endpoints f).count i)
    (g := q (specialOf cs) s) (fun i hi =>
      makeForest_profile cs s i (by rw [all.count_eq, range_count_at, if_pos hi]))
  rw [← qeq, hsum, end_length]
  change 2*(f.length-1)+2 = 2*f.length
  omega

theorem physicalMinimum (n : Nat) (hn : 4 ≤ n) (cs : List Cycle)
    (all : (allCities cs).Perm (List.range n)) (edges : List (WeightedEdge n)) (minimum : Nat)
    (join : ∀ s, minimum * (2*((makeForest cs s).length-1)) ≤
      edgeSum edges (fun e => e.weight *
       ((endpoints (makeForest cs s)).count e.u.val * (endpoints (makeForest cs s)).count e.v.val))) :
    minimum*(n-2) ≤ edgeSum edges WeightedEdge.weight := by
  apply minimum_bound n (by omega) (specialOf cs) _ (fun s => physicalMass n cs s hn all) edges minimum
  intro s
  have edgeEq (v : Fin n) := makeForest_profile cs s v.val
    (by rw [all.count_eq, range_count_at, if_pos v.isLt])
  simpa only [edgeEq] using join s

end CheapForest
