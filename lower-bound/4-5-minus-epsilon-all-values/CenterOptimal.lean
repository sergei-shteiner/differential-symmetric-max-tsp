import CenterFactor
import CenterDistances

namespace CenterOptimal
open CenterFactor CenterDistances

variable {V : Type} [DecidableEq V]
abbrev Node (V : Type) := Sum V V

def hit {T : Type} [DecidableEq T] (x k : T) : Int := if x = k then 1 else 0

def arc (y : V → V → Int) : Node V → Node V → Bool
  | .inl i, .inr j => decide (i ≠ j ∧ y i j = 0)
  | .inr j, .inl i => decide (i ≠ j ∧ y i j = 1)
  | _, _ => false

def edgePrice (w : V → V → Int) : Node V → Node V → Int
  | .inl i, .inr j => w i j
  | .inr j, .inl i => -w i j
  | _, _ => 0

def jump : Node V → Node V → V → V → Int
  | .inl x, .inr z, i, j => hit i x * hit j z
  | .inr z, .inl x, i, j => -(hit i x * hit j z)
  | _, _, _, _ => 0

private theorem total_zero {T : Type} (xs : List T) : total xs (fun _ => 0) = 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simpa [total] using ih

private theorem total_neg {T : Type} (xs : List T) (f : T → Int) :
    total xs (fun x => - f x) = - total xs f := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [total,List.map_cons,List.sum_cons] at *; omega

private theorem select_sum {T : Type} [DecidableEq T] (xs : List T) (nd : xs.Nodup)
    (key : T) (f : T → Int) :
    total xs (fun i => hit i key * f i) = if key ∈ xs then f key else 0 := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih =>
    obtain ⟨nm,ds⟩ := List.nodup_cons.mp nd
    change hit x key * f x + total xs _ = _
    rw [ih ds]
    by_cases h : x = key
    · subst x; simp [hit,nm]
    · simp [hit,h,Ne.symm h]

private theorem slots {T : Type} [DecidableEq T] (xs : List T) (nd : xs.Nodup) (k : T) :
    total xs (fun x => hit x k) ≤ 1 := by
  have h := select_sum xs nd k (fun _ => 1)
  simp only [Int.mul_one] at h
  split at h <;> omega

omit [DecidableEq V] in
private theorem sum_walk {T : Type} (xs : List T) (start : Node V) (path : List (Node V))
    (charge : T → Node V → Node V → Int) :
    total xs (fun i => cost (charge i) start path) =
    cost (fun u v => total xs (fun i => charge i u v)) start path := by
  induction path generalizing start with
  | nil => exact total_zero xs
  | cons v path ih =>
    change total xs (fun i => charge i start v + cost (charge i) v path) = _
    rw [add_total, ih]; rfl

omit [DecidableEq V] in
private theorem walk_mul (a : Int) (s : Node V) (p : List (Node V)) (c : Node V → Node V → Int) :
    cost (fun u v => a * c u v) s p = a * cost c s p := by
  induction p generalizing s with
  | nil => simp [cost]
  | cons v p ih => simp [cost,ih,Int.mul_add]

omit [DecidableEq V] in
private theorem walk_eq (s : Node V) (p : List (Node V)) (allowed : Node V → Node V → Bool)
    (ok : valid allowed s p) (a b : Node V → Node V → Int)
    (eq : ∀ u v, allowed u v = true → a u v = b u v) : cost a s p = cost b s p := by
  induction p generalizing s with
  | nil => rfl
  | cons v p ih => change a s v + _ = b s v + _; rw [eq s v ok.1, ih v ok.2]

omit [DecidableEq V] in
private theorem walk_le (s : Node V) (p : List (Node V)) (allowed : Node V → Node V → Bool)
    (ok : valid allowed s p) (a b : Node V → Node V → Int)
    (le : ∀ u v, allowed u v = true → a u v ≤ b u v) : cost a s p ≤ cost b s p := by
  induction p generalizing s with
  | nil => exact Int.le_refl _
  | cons v p ih => exact Int.add_le_add (le s v ok.1) (ih v ok.2)

omit [DecidableEq V] in
private theorem closed_delta (t : Node V → Int) (s last : Node V) (xs : List (Node V)) :
    cost (fun u v => t u - t v) s (xs ++ [last]) = t s - t last := by
  induction xs generalizing s with
  | nil => simp [cost]
  | cons v xs ih =>
    change t s - t v + cost _ v (xs ++ [last]) = _
    rw [ih]; omega

omit [DecidableEq V] in
private theorem departures (s last : Node V) (xs : List (Node V)) (f : Node V → Int) :
    cost (fun u _ => f u) s (xs ++ [last]) = total (s :: xs) f := by
  induction xs generalizing s with
  | nil => simp [total,cost]
  | cons v xs ih =>
    change f s + cost _ v (xs ++ [last]) = f s + total (v :: xs) f
    rw [ih]

omit [DecidableEq V] in
private theorem empty_walk_price (s : Node V) (p : List (Node V)) :
    cost (fun _ _ => 0) s p = 0 := by
  induction p generalizing s with
  | nil => rfl
  | cons v p ih => simp [cost,ih]

private theorem jump_bounds (y : V → V → Int) (i j : V) (u v : Node V) (uv : arc y u v = true) :
    (i = j → jump u v i j = 0) ∧
    (y i j = 0 → 0 ≤ jump u v i j ∧ jump u v i j ≤ hit u (.inl i)) ∧
    (y i j = 1 → jump u v i j ≤ 0 ∧ -(jump u v i j) ≤ hit u (.inr j)) := by
  cases u with
  | inl x =>
    cases v with
    | inl z => simp [arc] at uv
    | inr z =>
      simp only [arc, decide_eq_true_eq] at uv
      by_cases a : i = x <;> by_cases b : j = z <;>
        simp_all [jump,hit,eq_comm]
  | inr z =>
    cases v with
    | inr x => simp [arc] at uv
    | inl x =>
      simp only [arc,decide_eq_true_eq] at uv
      by_cases a : i = x <;> by_cases b : j = z <;>
        simp_all [jump,hit,eq_comm]

private theorem bounds (y : V → V → Int) (s : Node V) (pre : List (Node V))
    (nd : (s :: pre).Nodup) (ok : valid (arc y) s (pre ++ [s])) (i j : V)
    (unit : y i j = 0 ∨ y i j = 1) :
    let a := cost (fun u v => jump u v i j) s (pre ++ [s])
    (y i j + a = 0 ∨ y i j + a = 1) ∧ (i = j → a = 0) := by
  let a := fun u v => jump u v i j
  let p := pre ++ [s]
  have zero := empty_walk_price s p
  have diag (e : i = j) : cost a s p = 0 := by
    rw [← zero]
    apply walk_eq s p (arc y) ok
    intro u v h
    exact (jump_bounds y i j u v h).1 e
  refine ⟨?_, diag⟩
  rcases unit with free | used
  · have h (u v) (uv : arc y u v = true) : 0 ≤ a u v ∧ a u v ≤ hit u (.inl i) := by
      exact (jump_bounds y i j u v uv).2.1 free
    have low := walk_le s p (arc y) ok (fun _ _ => 0) a (fun u v z => (h u v z).1)
    have high := walk_le s p (arc y) ok a (fun u _ => hit u (.inl i)) (fun u v z => (h u v z).2)
    rw [zero] at low
    change cost a s p ≤ cost _ s (pre ++ [s]) at high
    rw [departures] at high
    have cnt := slots (s :: pre) nd (.inl i)
    change y i j + cost a s p = 0 ∨ y i j + cost a s p = 1
    omega
  · have h (u v) (uv : arc y u v = true) : a u v ≤ 0 ∧ -a u v ≤ hit u (.inr j) := by
      exact (jump_bounds y i j u v uv).2.2 used
    have hi := walk_le s p (arc y) ok a (fun _ _ => 0) (fun u v z => (h u v z).1)
    have lo := walk_le s p (arc y) ok (fun u v => -1 * a u v) (fun u _ => hit u (.inr j))
      (fun u v z => by simpa using (h u v z).2)
    rw [zero] at hi
    rw [walk_mul] at lo
    change -1 * cost a s p ≤ cost _ s (pre ++ [s]) at lo
    rw [departures] at lo
    have cnt := slots (s :: pre) nd (.inr j)
    change y i j + cost a s p = 0 ∨ y i j + cost a s p = 1
    omega

def objective (vs : List V) (w y : V → V → Int) :=
  total vs (fun i => total vs (fun j => w i j * y i j))

/-- Toggle the oriented capacity on every arc of a simple residual cycle.
The two degree margins are preserved and the primal objective changes by
exactly the signed residual cycle cost. -/
def toggle (y : V → V → Int) (s : Node V) (pre : List (Node V)) (i j : V) :=
  y i j + cost (fun u v => jump u v i j) s (pre ++ [s])

theorem toggle_cycle (vs : List V) (nd : vs.Nodup) (all : ∀ i, i ∈ vs)
    (w y : V → V → Int) (d : Int) (hy : Factor vs d y)
    (s : Node V) (pre : List (Node V)) (simple : (s :: pre).Nodup)
    (ok : valid (arc y) s (pre ++ [s])) :
    Factor vs d (toggle y s pre) ∧
    objective vs w (toggle y s pre) = objective vs w y + cost (edgePrice w) s (pre ++ [s]) := by
  let p := pre ++ [s]
  let delta := fun i j => cost (fun u v => jump u v i j) s p
  let z := fun i j => y i j + delta i j
  have unit := fun i j => bounds y s pre simple ok i j (hy.unit i (all i) j (all j))
  have one (x : V) : total vs (fun j => hit j x) = 1 := by
    simpa [all] using select_sum vs nd x (fun _ => 1)
  have row (i : V) : total vs (delta i) = 0 := by
    dsimp only [delta]
    rw [sum_walk]
    let t := fun v : Node V => hit v (.inl i)
    have eq (u v) (h : arc y u v = true) :
        total vs (fun j => jump u v i j) = t u - t v := by
      cases u <;> cases v <;> first | contradiction | (simp only [arc] at h; contradiction) |
        (simp only [jump,total_neg,mul_total,one,Int.mul_one]; simp [t,hit,eq_comm])
    rw [walk_eq s p (arc y) ok _ _ eq, closed_delta]
    omega
  have col (j : V) : total vs (fun i => delta i j) = 0 := by
    dsimp only [delta]
    rw [sum_walk]
    let t := fun v : Node V => -hit v (.inr j)
    have eq (u v) (h : arc y u v = true) :
        total vs (fun i => jump u v i j) = t u - t v := by
      cases u <;> cases v <;> first | contradiction | (simp only [arc] at h; contradiction) |
        (simp only [jump,total_neg,Int.mul_comm _ (hit j _),mul_total,one,Int.mul_one]; simp [t,hit,eq_comm])
    rw [walk_eq s p (arc y) ok _ _ eq,closed_delta]
    omega
  have hz : Factor vs d z := {
    unit := fun i _ j _ => (unit i j).1
    diag := fun i hi => by change y i i + delta i i = 0; rw [hy.diag i hi,Int.zero_add]; exact (unit i i).2 rfl
    row := fun i hi => by simp only [z,add_total,hy.row i hi,row,Int.add_zero]
    col := fun i hi => by simp only [z,add_total,hy.col i hi,col,Int.add_zero] }
  have eq (u v) (h : arc y u v = true) :
      total vs (fun i => total vs (fun j => w i j * jump u v i j)) = edgePrice w u v := by
    have fixed (x q : V) :
      total vs (fun i => total vs (fun j => w i j * (hit i x * hit j q))) = w x q := by
      have ex (i j : V) : w i j * (hit i x * hit j q) = hit i x * (hit j q * w i j) := by
        simp only [Int.mul_assoc,Int.mul_left_comm,Int.mul_comm]
      simp only [ex,mul_total,select_sum vs nd,if_pos (all _)]
    cases u <;> cases v <;> first | (simp only [arc] at h; contradiction) | simp only [jump,edgePrice,Int.mul_neg,total_neg,fixed]
  have sum : total vs (fun i => total vs (fun j => w i j * delta i j)) = cost (edgePrice w) s p := by
    simp only [delta,← walk_mul,sum_walk]
    exact walk_eq s p (arc y) ok _ _ eq
  refine ⟨hz, ?_⟩
  change objective vs w z = objective vs w y + _
  simp only [objective,z,Int.mul_add,add_total,sum]

/-- A minimum-cost integral directed factor admits no negative simple cycle
in its unit-capacity residual network. -/
theorem optimal_cycles (vs : List V) (nd : vs.Nodup) (all : ∀ i, i ∈ vs)
    (w y : V → V → Int) (d : Int) (hy : Factor vs d y)
    (opt : ∀ z, Factor vs d z → objective vs w y ≤ objective vs w z) :
    NoNegativeCycle (arc y) (edgePrice w) := by
  intro s pre simple ok
  obtain ⟨hz,eq⟩ := toggle_cycle vs nd all w y d hy s pre simple ok
  have bound := opt _ hz
  rw [eq] at bound
  omega

private theorem total_le {T : Type} (xs : List T) (f g : T → Int)
    (le : ∀ i ∈ xs, f i ≤ g i) : total xs f ≤ total xs g := by
  induction xs with
  | nil => exact Int.le_refl _
  | cons i xs ih => exact Int.add_le_add (le i (by simp)) (ih (fun j hj => le j (by simp [hj])))

private theorem exists_min_nat (P : Nat → Prop) (n : Nat) (h : P n) :
    ∃ k, P k ∧ ∀ l, P l → k ≤ l := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases small : ∃ k, k < n ∧ P k
    · obtain ⟨k,le,hk⟩ := small
      exact ih k le hk
    · exact ⟨n,h,fun l hl => by
        by_cases le : n ≤ l
        · exact le
        · exact False.elim (small ⟨l,by omega,hl⟩)⟩

omit [DecidableEq V] in
/-- An integral optimum exists for every feasible degree, even for signed
prices. This existence argument does not bound the time to find the optimum. -/
theorem exists_optimal (vs : List V) (w : V → V → Int) (d : Int)
    (seed : ∃ y, Factor vs d y) :
    ∃ y, Factor vs d y ∧ ∀ z, Factor vs d z → objective vs w y ≤ objective vs w z := by
  let lo := total vs (fun i => total vs (fun j => min 0 (w i j)))
  have lower (y : V → V → Int) (hy : Factor vs d y) : lo ≤ objective vs w y := by
    apply total_le; intro i hi; apply total_le; intro j hj
    rcases hy.unit i hi j hj with h | h <;> simp [h,Int.min_def] <;> split <;> omega
  let P := fun t : Nat => ∃ y, Factor vs d y ∧ objective vs w y - lo = (t : Int)
  obtain ⟨a,ha⟩ := seed
  have feasible (y) (hy : Factor vs d y) : P (objective vs w y - lo).toNat :=
    ⟨y,hy,(Int.toNat_of_nonneg (by have := lower y hy; omega)).symm⟩
  obtain ⟨k,⟨y,hy,hk⟩,minimal⟩ := exists_min_nat P _ (feasible a ha)
  refine ⟨y,hy,fun z hz => ?_⟩
  have bound := minimal _ (feasible z hz)
  have := lower z hz
  omega

/-- Simple-cycle nonnegativity in the directed residual network gives prices. -/
theorem prices_from_cycles (vs : List V) (w y : V → V → Int)
    (cycles : NoNegativeCycle (arc y) (edgePrice w)) :
    ∃ (l r : V → Int), ∀ i ∈ vs, ∀ j ∈ vs, i ≠ j →
      (y i j = 0 → 0 ≤ red w l r i j) ∧ (y i j = 1 → red w l r i j ≤ 0) := by
  let ns : List (Node V) := vs.map Sum.inl ++ vs.map Sum.inr
  let pi := fun x => -distances ns (arc y) (edgePrice w) ns.length x
  let l := fun i => pi (.inl i)
  let r := fun j => pi (.inr j)
  have cond (i) (hi : i ∈ vs) (j) (hj : j ∈ vs) (ne : i ≠ j) :
      (y i j = 0 → 0 ≤ red w l r i j) ∧ (y i j = 1 → red w l r i j ≤ 0) := by
    constructor
    · intro h
      have m : Sum.inr j ∈ ns := by simp [ns,List.mem_map,hj]
      have a : arc y (.inl i) (.inr j) = true := by simp [arc,ne,h]
      have b := price_constraints ns (arc y) (edgePrice w) cycles _ _ m a
      change r j ≤ w i j + l i at b
      unfold red; omega
    · intro h
      have m : Sum.inl i ∈ ns := by simp [ns,List.mem_map,hi]
      have a : arc y (.inr j) (.inl i) = true := by simp [arc,ne,h]
      have b := price_constraints ns (arc y) (edgePrice w) cycles _ _ m a
      change l i ≤ -w i j + r j at b
      unfold red; omega
  exact ⟨l,r,cond⟩

/-- A minimum directed factor has residual prices even when input costs
are asymmetric. Off-diagonal arcs are constrained according to capacity. -/
theorem optimal_prices (vs : List V) (nd : vs.Nodup) (all : ∀ i, i ∈ vs)
    (w y : V → V → Int) (d : Int) (hy : Factor vs d y)
    (opt : ∀ z, Factor vs d z → objective vs w y ≤ objective vs w z) :
    ∃ (l r : V → Int), ∀ i ∈ vs, ∀ j ∈ vs, i ≠ j →
      (y i j = 0 → 0 ≤ red w l r i j) ∧ (y i j = 1 → red w l r i j ≤ 0) := by
  exact prices_from_cycles vs w y (optimal_cycles vs nd all w y d hy opt)

/-- Capped residual price inequalities suffice for global optimality over
all directed factors of the same degree. -/
theorem price_optimal (vs : List V) (w y : V → V → Int) (d : Int) (hy : Factor vs d y)
    (l r : V → Int) (prices : ∀ i ∈ vs, ∀ j ∈ vs, i ≠ j →
      (y i j = 0 → 0 ≤ red w l r i j) ∧ (y i j = 1 → red w l r i j ≤ 0)) :
    ∀ z, Factor vs d z → objective vs w y ≤ objective vs w z := by
  intro z hz
  have compare :
      total vs (fun i => total vs (fun j => y i j * red w l r i j)) ≤
      total vs (fun i => total vs (fun j => z i j * red w l r i j)) := by
    apply total_le; intro i hi; apply total_le; intro j hj
    by_cases ne : i = j
    · subst j; simp [hy.diag i hi,hz.diag i hi]
    · have h := prices i hi j hj ne
      rcases hy.unit i hi j hj with a | a <;> rcases hz.unit i hi j hj with b | b <;>
        simp_all
  rw [factor_shift vs w l r d _ hy.row hy.col,factor_shift vs w l r d _ hz.row hz.col] at compare
  simp only [objective,Int.mul_comm (w _ _)]
  omega

/-- The factor, residual distances and symmetrization compose to give a
vertex price and symmetric integer mass. Each mass unit is 1/(2d), and
price differences are measured in half units of the original input. -/
theorem centering_from_feasible (vs : List V) (nd : vs.Nodup) (all : ∀ i, i ∈ vs)
    (w : V → V → Int) (sym : ∀ i j, w i j = w j i) (d : Int)
    (seed : ∃ y, Factor vs d y) :
    ∃ (p : V → Int) (a : V → V → Int),
      (∀ i ∈ vs, a i i = 0 ∧ total vs (a i) = 2*d) ∧
      (∀ i ∈ vs, ∀ j ∈ vs, a i j = a j i ∧ 0 ≤ a i j ∧ a i j ≤ 2 ∧
        (i ≠ j → 2 * w i j - p i - p j < 0 → a i j = 2) ∧
        (0 < a i j → 2 * w i j - p i - p j ≤ 0)) := by
  obtain ⟨y,hy,opt⟩ := exists_optimal vs w d seed
  obtain ⟨l,r,cond⟩ := optimal_prices vs nd all w y d hy opt
  exact ⟨fun i => r i - l i,fun i j => y i j + y j i,
    symmetrize vs d y w l r hy sym cond⟩

end CenterOptimal

#print axioms CenterOptimal.toggle_cycle
#print axioms CenterOptimal.optimal_cycles

#print axioms CenterOptimal.optimal_prices
#print axioms CenterOptimal.exists_optimal
#print axioms CenterOptimal.centering_from_feasible

#print axioms CenterOptimal.price_optimal
#print axioms CenterOptimal.prices_from_cycles
