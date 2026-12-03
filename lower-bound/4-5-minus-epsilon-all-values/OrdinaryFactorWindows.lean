import OrdinaryDual

/-! Sliding-window exchanges on alternating circuits of simple degree factors.
A blue item at position i uses the first endpoint of red i and the second
endpoint of red (next i). A window of k blue edges can therefore be inserted
after removing its at most k+1 adjacent red edges. The local move is allowed
to leave unused degree at an endpoint. This avoids connecting the ends of a
cut window by a possibly duplicated edge. -/
namespace OrdinaryFactorWindows
open Finset OrdinaryDual

variable {I V E : Type*}

def window (next : I → I) (price : I → ℚ) : ℕ → I → ℚ
  | 0, _ => 0
  | k+1, i => price i + window next price k (next i)

theorem sum_windows [Fintype I] (next : Equiv.Perm I) (price : I → ℚ) (k : ℕ) :
    ∑ i, window next price k i = (k : ℚ) * ∑ i, price i := by
  induction k with
  | zero => simp [window]
  | succ k ih =>
    simp only [window, sum_add_distrib, Nat.cast_succ]
    rw [Equiv.sum_comp next (window next price k), ih]
    ring

/-- In a long alternating circuit each length-k insertion window is an
eligible local move. Summing over starts charges each blue edge k times,
and each red edge k+1 times. There is one stopping tolerance per start. -/
theorem long_circuit [Fintype I] (next : Equiv.Perm I) (blue red : I → ℚ)
    (k : ℕ) (τ : ℚ)
    (localBound : ∀ i, window next blue k i ≤ window next red (k+1) i + τ) :
    (k : ℚ) * (∑ i, blue i) ≤ (k+1 : ℚ) * (∑ i, red i) + Fintype.card I * τ := by
  have joined := sum_le_sum (s := (univ : Finset I)) (fun i _ => localBound i)
  simpa only [sum_add_distrib, sum_windows, sum_const, card_univ, nsmul_eq_mul, Nat.cast_succ] using joined

/-- A whole short circuit is one eligible local move. We charge k times its
stopping tolerance; this also works when the circuit has fewer than k edges. -/
theorem short_circuit (blue red τ : ℚ) (k : ℕ) (nn : 0 ≤ red) (localBound : blue ≤ red + τ) :
    (k : ℚ) * blue ≤ (k+1 : ℚ) * red + k * τ := by
  have := mul_le_mul_of_nonneg_left localBound (Nat.cast_nonneg k : 0 ≤ (k : ℚ))
  linarith

section Geometry
variable [DecidableEq I] [DecidableEq V] [DecidableEq E]

def hit (v u : V) : ℕ := if v=u then 1 else 0

def touched (next : I → I) (W : Finset I) := W ∪ W.image next

/-- The selected blue incidences inject into the removed red incidences at
every city, including repeated cities in an alternating circuit. -/
private theorem window_incidence (next : Equiv.Perm I) (W : Finset I)
    (u v : I → V) (x : V) :
    ∑ i ∈ W, (hit x (u i) + hit x (v i)) ≤
      ∑ j ∈ touched next W, (hit x (u j) + hit x (v (next.symm j))) := by
  rw [sum_add_distrib, sum_add_distrib]
  apply Nat.add_le_add
  · exact sum_le_sum_of_subset (subset_union_left)
  · have eq : ∑ i ∈ W, hit x (v i) =
        ∑ j ∈ W.image next, hit x (v (next.symm j)) := by
      rw [sum_image (by intro a _ b _ eq; exact next.injective eq)]
      simp
    rw [eq]
    exact sum_le_sum_of_subset (subset_union_right)

/-- The set expression enforces simplicity by construction. The gain
identity below needs disjoint added edge IDs and injectivity within each
window, all provided by an edge-disjoint alternating decomposition. -/
def exchange (A removed added : Finset E) := (A \ removed) ∪ added

theorem inventory (A removed added : Finset E) (contained : removed ⊆ A)
    (fresh : Disjoint added A) {T : Type*} [AddCommMonoid T] (value : E → T) :
    (∑ e ∈ exchange A removed added, value e) + (∑ e ∈ removed, value e) =
      (∑ e ∈ A, value e) + (∑ e ∈ added, value e) := by
  have dis : Disjoint (A \ removed) added := fresh.symm.mono_left sdiff_subset
  rw [exchange, sum_union dis]
  have equal := Finset.sum_sdiff (f := value) contained
  rw [← equal]
  ac_rfl

/-- List the position values of the first t consecutive edges as a set.
Repeated visits can only shrink its cardinality. -/
def positions (next : I → I) : ℕ → I → Finset I
  | 0, _ => ∅
  | k+1, i => insert i (positions next k (next i))

theorem positions_card (next : I → I) (k : ℕ) (i : I) :
    (positions next k i).card ≤ k := by
  induction k generalizing i with
  | zero => simp [positions]
  | succ k ih => exact (card_insert_le _ _).trans (Nat.add_le_add_right (ih _) 1)

theorem touched_positions (next : I → I) (k : ℕ) (i : I) :
    touched next (positions next k i) ⊆ positions next (k+1) i := by
  induction k generalizing i with
  | zero => simp [touched, positions]
  | succ k ih =>
    have step : touched next (positions next k (next i)) ⊆ positions next (k+1) (next i) := ih _
    intro x h
    change x ∈ insert i (positions next (k+1) (next i))
    rcases mem_union.mp h with old | image
    · rcases mem_insert.mp old with rfl | tail
      · exact mem_insert_self _ _
      · exact mem_insert_of_mem (step (mem_union_left _ tail))
    · obtain ⟨j, hj, rfl⟩ := mem_image.mp image
      rcases mem_insert.mp hj with rfl | tail
      · exact mem_insert_of_mem (mem_insert_self _ _)
      · exact mem_insert_of_mem (step (mem_union_right _ (mem_image_of_mem next tail)))

/-- Physical admissibility in the original simple graph. Removing only
the touched red indices frees enough degree for every selected blue edge.
No assumption on the number of repeated visits to a city is required. -/
theorem exchange_admissible (G : Ends V E) (A : Finset E) (bound : V → ℕ)
    (ok : ∀ x, ∑ e ∈ A, degreeAt G x e ≤ bound x)
    (next : Equiv.Perm I) (red blue : I → E) (u v : I → V)
    (blueEnds : ∀ x i, degreeAt G x (blue i) =
      (if x=u i then 1 else 0) + (if x=v i then 1 else 0))
    (redEnds : ∀ x j, degreeAt G x (red j) =
      (if x=u j then 1 else 0) + (if x=v (next.symm j) then 1 else 0))
    (W : Finset I) (ri : Set.InjOn red (↑(touched next W) : Set I))
    (bi : Set.InjOn blue (↑W : Set I)) (contained : ∀ j ∈ touched next W, red j ∈ A)
    (fresh : ∀ i ∈ W, blue i ∉ A) (x : V) :
    ∑ e ∈ exchange A ((touched next W).image red) (W.image blue), degreeAt G x e ≤ bound x := by
  have sub : (touched next W).image red ⊆ A := by
    intro e he; obtain ⟨j,hj,rfl⟩ := mem_image.mp he; exact contained j hj
  have dis : Disjoint (W.image blue) A := by
    apply Finset.disjoint_left.mpr
    intro e he; obtain ⟨i,hi,rfl⟩ := mem_image.mp he; exact fresh i hi
  have smaller := window_incidence next W u v x
  have deg : ∑ e ∈ W.image blue, degreeAt G x e ≤
      ∑ e ∈ (touched next W).image red, degreeAt G x e := by
    rw [sum_image (by intro a ha b hb eq; exact bi ha hb eq),
        sum_image (by intro a ha b hb eq; exact ri ha hb eq)]
    simpa only [blueEnds, redEnds, hit] using smaller
  have tally := inventory A _ _ sub dis (degreeAt G x)
  have old := ok x
  omega

/-- In a short circuit a window can go around several times. Split the
multiset of visits into sets at successive multiplicities so that each
local move still touches every physical edge at most once. -/
def visits (next : I → I) : ℕ → I → List I
  | 0, _ => []
  | k+1, i => i :: visits next k (next i)

def level (xs : List I) (t : ℕ) := xs.toFinset.filter (fun i => t < xs.count i)

theorem mem_level (xs : List I) (t : ℕ) (i : I) : i ∈ level xs t ↔ t < xs.count i := by
  constructor
  · intro h; exact (mem_filter.mp h).2
  · intro h; exact mem_filter.mpr ⟨List.mem_toFinset.mpr (List.count_pos_iff.mp (by omega)), h⟩

omit [DecidableEq I] in
private theorem visits_length (next : I → I) (k : ℕ) (i : I) : (visits next k i).length = k := by
  induction k generalizing i <;> simp [visits, *]

omit [DecidableEq I] in
private theorem visits_sum (next : I → I) (w : I → ℚ) (k : ℕ) (i : I) :
    ((visits next k i).map w).sum = window next w k i := by
  induction k generalizing i <;> simp [visits, window, *]

omit [DecidableEq I] in
private theorem visits_append (next : I → I) (k : ℕ) (i : I) :
    ∃ last, visits next (k+1) i = visits next k i ++ [last] := by
  induction k generalizing i with
  | zero => exact ⟨i,rfl⟩
  | succ k ih =>
    obtain ⟨last,h⟩ := ih (next i)
    exact ⟨last, congrArg (List.cons i) h⟩

omit [DecidableEq I] in
private theorem visits_shift (next : I → I) (k : ℕ) (i : I) :
    (visits next k i).map next = visits next k (next i) := by
  induction k generalizing i <;> simp [visits, *]

theorem touched_level (next : Equiv.Perm I) (k : ℕ) (i : I) (t : ℕ) :
    touched next (level (visits next k i) t) ⊆ level (visits next (k+1) i) t := by
  intro j hj
  rw [mem_level]
  rcases mem_union.mp hj with old | step
  · obtain ⟨last,h⟩ := visits_append next k i
    rw [h, List.count_append]
    exact (mem_level _ _ _ |>.mp old).trans_le (Nat.le_add_right ..)
  · obtain ⟨s,hs,rfl⟩ := mem_image.mp step
    have sc := (mem_level _ _ _).mp hs
    have same : (visits next k (next i)).count (next s) = (visits next k i).count s := by
      rw [← visits_shift]
      exact List.count_map_of_injective _ _ next.injective _
    change t < (i :: visits next k (next i)).count (next s)
    rw [List.count_cons, same]
    omega

theorem level_card (xs : List I) (t : ℕ) : (level xs t).card ≤ xs.length :=
  (card_filter_le _ _).trans (List.toFinset_card_le xs)

private theorem sum_levels (xs : List I) (w : I → ℚ) (K : ℕ) (large : xs.length ≤ K) :
    ∑ t ∈ range K, ∑ i ∈ level xs t, w i = (xs.map w).sum := by
  calc
    _ = ∑ i ∈ xs.toFinset, ∑ t ∈ range K, if t < xs.count i then w i else 0 := by
      simp only [level, sum_filter]
      rw [sum_comm]
    _ = ∑ i ∈ xs.toFinset, xs.count i • w i := by
      apply sum_congr rfl
      intro i _
      have sub : xs.count i ≤ K := (List.count_le_length ..).trans large
      have eq : (range K).filter (fun t => t < xs.count i) = range (xs.count i) := by
        ext t; simp; omega
      rw [← sum_filter, eq, sum_const, card_range]
    _ = _ := (Finset.sum_list_map_count xs w).symm

/-- It suffices to check genuine set exchanges of at most k additions and
k+1 deletions, even if the alternating circuit is shorter than k. -/
theorem window_of_levels (next : Equiv.Perm I) (blue red : I → ℚ) (k : ℕ) (i : I)
    (test : ∀ t < k+1, ∑ j ∈ level (visits next k i) t, blue j ≤
      ∑ j ∈ level (visits next (k+1) i) t, red j) :
    window next blue k i ≤ window next red (k+1) i := by
  have h := sum_le_sum (s := range (k+1)) (fun t ht => test t (mem_range.mp ht))
  rw [sum_levels _ _ _ (by rw [visits_length]; omega),
      sum_levels _ _ _ (by rw [visits_length]), visits_sum, visits_sum] at h
  exact h

end Geometry

/-- An orbit of the product of two fixed-point-free involutions traverses
one direction of an alternating circuit. It never uses the reverse port
of the same blue edge. The two-step induction removes a step at each end. -/
theorem avoids_blue_mate (red blue : Equiv.Perm I)
    (rr : Function.Involutive red) (bb : Function.Involutive blue)
    (rf : ∀ i, red i ≠ i) (bf : ∀ i, blue i ≠ i) :
    ∀ k : ℕ, ∀ i, ((blue.trans red : Equiv.Perm I)^[k]) i ≠ blue i
  | 0, i => (bf i).symm
  | 1, i => rf (blue i)
  | k+2, i => by
    let s := blue.trans red
    intro hit
    have inverse : s (blue (s i)) = blue i := by
      change red (blue (blue (red (blue i)))) = blue i
      rw [bb, rr]
    have bad : s ((s^[k]) (s i)) = s (blue (s i)) := by
      rw [inverse]
      change (s^[k+2]) i = blue i at hit
      rw [← Function.iterate_succ_apply' s k (s i), ← Function.iterate_succ_apply s (k+1) i]
      exact hit
    exact avoids_blue_mate red blue rr bb rf bf k (s i) (s.injective bad)

theorem avoids_red_mate (red blue : Equiv.Perm I)
    (rr : Function.Involutive red) (bb : Function.Involutive blue)
    (rf : ∀ i, red i ≠ i) (bf : ∀ i, blue i ≠ i) (k : ℕ) (i : I) :
    ((blue.trans red : Equiv.Perm I)^[k]) i ≠ red i := by
  let s := blue.trans red
  cases k with
  | zero => exact (rf i).symm
  | succ k =>
    intro h
    have eq : s ((s^[k]) i) = s (blue i) := by
      change red (blue ((s^[k]) i)) = red (blue (blue i))
      rw [bb]; exact (Function.iterate_succ_apply' s k i) ▸ h
    exact avoids_blue_mate red blue rr bb rf bf k i (s.injective eq)

private theorem mem_visits {next : I → I} {k : ℕ} {a s : I} (h : a ∈ visits next k s) :
    ∃ j < k, a = (next^[j]) s := by
  induction k generalizing s with
  | zero => simp [visits] at h
  | succ k ih =>
    rcases List.mem_cons.mp h with rfl | tail
    · exact ⟨0, by omega, rfl⟩
    · obtain ⟨j,hj,eq⟩ := ih tail
      exact ⟨j+1, by omega, eq.trans (Function.iterate_succ_apply next j s).symm⟩

/-- Two occurrences in the same list of visits cannot be opposite ports
of the same physical edge when mates lie on disjoint directed orbits. -/
theorem no_mates_in_visits (next mate : I → I) (mm : Function.Involutive mate)
    (avoid : ∀ k i, (next^[k]) i ≠ mate i) (s : I) (k : ℕ)
    {a b : I} (ha : a ∈ visits next k s) (hb : b ∈ visits next k s) :
    a ≠ mate b := by
  obtain ⟨u,_,rfl⟩ := mem_visits ha
  obtain ⟨v,_,rfl⟩ := mem_visits hb
  intro eq
  by_cases order : v ≤ u
  · have decomp : u = (u-v)+v := by omega
    rw [decomp, Function.iterate_add_apply] at eq
    exact avoid _ _ eq
  · have decomp : v = (v-u)+u := by omega
    have eq' := congrArg mate eq.symm
    rw [mm] at eq'
    rw [decomp, Function.iterate_add_apply] at eq'
    exact avoid _ _ eq'

/-- The two ports of a real edge have one city each. Dummy red partners
use unused capacity; their names carry no weight. -/
structure Ports [DecidableEq V] [DecidableEq E] (G : Ends V E) (A : Finset E) (I : Type*) where
  redMate : Equiv.Perm I
  blueMate : Equiv.Perm I
  rr : Function.Involutive redMate
  bb : Function.Involutive blueMate
  rf : ∀ i, redMate i ≠ i
  bf : ∀ i, blueMate i ≠ i
  city : I → V
  blue : I → E
  red : I → Option E
  blueEnds : ∀ x i, degreeAt G x (blue i) = hit x (city i) + hit x (city (blueMate i))
  redEnds : ∀ x i e, red i = some e →
    degreeAt G x e = hit x (city i) + hit x (city (redMate i))
  blueFresh : ∀ i, blue i ∉ A
  redContained : ∀ i e, red i = some e → e ∈ A
  blue_id : ∀ i j, blue i = blue j → i=j ∨ i=blueMate j
  red_id : ∀ i j e, red i=some e → red j=some e → i=j ∨ i=redMate j
  red_mate : ∀ i, red (redMate i) = red i

section PortComparison
variable [Fintype I] [DecidableEq I] [DecidableEq V] [DecidableEq E]
variable {G : Ends V E} {A : Finset E} (p : Ports G A I)

def ghost (x : V) (i : I) := if p.red i = none then hit x (p.city i) else 0

def written (red : I → Option E) (D : Finset I) := D.biUnion (fun i => (red i).toFinset)

omit [Fintype I] [DecidableEq I] in
private theorem written_sum {T : Type*} [AddCommMonoid T] (red : I → Option E) (D : Finset I)
    (inject : ∀ i ∈ D, ∀ j ∈ D, ∀ e, red i = some e → red j = some e → i=j)
    (w : E → T) : (∑ e ∈ written red D, w e) = ∑ i ∈ D, (red i).elim 0 w := by
  unfold written
  rw [sum_biUnion]
  · apply sum_congr rfl
    intro i _
    cases h : red i <;> simp
  · intro i hi j hj ne
    apply Finset.disjoint_left.mpr
    intro e he hf
    apply ne
    apply inject i hi j hj e
    · simpa using he
    · simpa using hf

private theorem capacity_step (bound : V → ℕ)
    (room : ∀ x, (∑ e ∈ A, degreeAt G x e) + (∑ i, ghost p x i) ≤ bound x)
    (W D : Finset I) (reaches : touched (p.blueMate.trans p.redMate) W ⊆ D)
    (redSeparate : ∀ i ∈ D, ∀ j ∈ D, i ≠ p.redMate j)
    (blueSeparate : ∀ i ∈ W, ∀ j ∈ W, i ≠ p.blueMate j) :
    ∀ x, ∑ e ∈ exchange A (written p.red D) (W.image p.blue), degreeAt G x e ≤ bound x := by
  let next := p.blueMate.trans p.redMate
  have bi (i) (hi : i ∈ W) (j) (hj : j ∈ W) (eq : p.blue i = p.blue j) : i=j :=
    (p.blue_id i j eq).resolve_right (blueSeparate i hi j hj)
  have ri (i) (hi : i ∈ D) (j) (hj : j ∈ D) (e)
      (a : p.red i = some e) (b : p.red j = some e) : i=j :=
    (p.red_id i j e a b).resolve_right (redSeparate i hi j hj)
  have sub : written p.red D ⊆ A := by
    intro e he; obtain ⟨i,hi,mem⟩ := mem_biUnion.mp he
    exact p.redContained i e (by simpa using mem)
  have dis : Disjoint (W.image p.blue) A := by
    apply Finset.disjoint_left.mpr; intro e he
    obtain ⟨i,_,rfl⟩ := mem_image.mp he; exact p.blueFresh i
  have separate : Disjoint D (D.image p.redMate) := by
    apply Finset.disjoint_left.mpr
    intro i hi mem; obtain ⟨j,hj,rfl⟩ := mem_image.mp mem
    exact redSeparate _ hi _ hj rfl
  intro x
  have small := window_incidence next W p.city (fun i => p.city (p.blueMate i)) x
  have fit (i : I) : p.blueMate (next.symm i) = p.redMate i := by
    have r : p.redMate.symm i = p.redMate i := by
      apply p.redMate.injective
      rw [p.redMate.apply_symm_apply, p.rr]
    simp [next, r]
  simp only [fit] at small
  have extended := small.trans (sum_le_sum_of_subset reaches)
  have addEq : (∑ e ∈ W.image p.blue, degreeAt G x e) =
      ∑ i ∈ W, (hit x (p.city i) + hit x (p.city (p.blueMate i))) := by
    rw [sum_image bi]; simp_rw [p.blueEnds]
  have point (i : I) : hit x (p.city i) + hit x (p.city (p.redMate i)) =
      (p.red i).elim 0 (degreeAt G x) + ghost p x i + ghost p x (p.redMate i) := by
    cases h : p.red i with
    | none => simp [ghost, p.red_mate, h]
    | some e => simp [ghost, p.red_mate, h, p.redEnds x i e h]
  simp_rw [point] at extended
  rw [← addEq] at extended
  simp only [sum_add_distrib] at extended
  rw [← written_sum p.red D ri] at extended
  have left : (∑ i ∈ D, ghost p x i) + (∑ i ∈ D, ghost p x (p.redMate i)) ≤
      ∑ i, ghost p x i := by
    have imageSum : (∑ i ∈ D.image p.redMate, ghost p x i) =
        ∑ i ∈ D, ghost p x (p.redMate i) :=
      sum_image (by intro a _ b _ eq; exact p.redMate.injective eq)
    rw [← imageSum, ← sum_union separate]
    exact sum_le_sum_of_subset (subset_univ _)
  have total := inventory A _ _ sub dis (degreeAt G x)
  have allows := room x
  omega

/-- A terminal bounded-exchange state compared with *all* ports at once.
This applies to partial b-matchings: the ghost-price summands are zero,
and the capacity reserved by a ghost is used only when physically needed.
When each real edge occurs twice, canceling 2 yields k/(k+1). -/
theorem port_comparison (bound : V → ℕ) (w : E → ℚ) (k : ℕ)
    (room : ∀ x, (∑ e ∈ A, degreeAt G x e) + (∑ i, ghost p x i) ≤ bound x)
    (terminal : ∀ added removed : Finset E, added.card ≤ k → removed.card ≤ k+1 →
      (∀ x, ∑ e ∈ exchange A removed added, degreeAt G x e ≤ bound x) →
      (∑ e ∈ exchange A removed added, w e) ≤ ∑ e ∈ A, w e) :
    (k : ℚ) * (∑ i, w (p.blue i)) ≤ (k+1 : ℚ) * (∑ i, (p.red i).elim 0 w) := by
  let next := p.blueMate.trans p.redMate
  have cmp (i : I) : window next (fun j => w (p.blue j)) k i ≤
      window next (fun j => (p.red j).elim 0 w) (k+1) i := by
    apply window_of_levels
    intro t _
    let W := level (visits next k i) t
    let D := level (visits next (k+1) i) t
    have inList {xs : List I} {j} (h : j ∈ level xs t) : j ∈ xs :=
      List.mem_toFinset.mp (mem_filter.mp h).1
    have bs (a) (ha : a ∈ W) (b) (hb : b ∈ W) : a ≠ p.blueMate b :=
      no_mates_in_visits next p.blueMate p.bb
        (avoids_blue_mate p.redMate p.blueMate p.rr p.bb p.rf p.bf) i k (inList ha) (inList hb)
    have rs (a) (ha : a ∈ D) (b) (hb : b ∈ D) : a ≠ p.redMate b :=
      no_mates_in_visits next p.redMate p.rr
        (avoids_red_mate p.redMate p.blueMate p.rr p.bb p.rf p.bf) i (k+1) (inList ha) (inList hb)
    have ri (a) (ha : a ∈ D) (b) (hb : b ∈ D) (e)
        (ea : p.red a=some e) (eb : p.red b=some e) : a=b :=
      (p.red_id a b e ea eb).resolve_right (rs a ha b hb)
    let added := W.image p.blue
    let removed := written p.red D
    have addN : added.card ≤ k := by
      exact card_image_le.trans ((level_card _ _).trans (visits_length next k i).le)
    have dropN : removed.card ≤ k+1 := by
      have count := written_sum p.red D ri (fun _ => (1 : ℕ))
      have one (j : I) : (p.red j).elim 0 (fun _ => (1 : ℕ)) ≤ 1 := by cases p.red j <;> simp
      have le := sum_le_sum (s := D) (fun j _ => one j)
      simp only [sum_const, nsmul_eq_mul, mul_one] at count le
      exact count.le.trans (le.trans ((level_card _ _).trans (visits_length next (k+1) i).le))
    have valid := capacity_step p bound room W D (touched_level next k i t) rs bs
    have sub : removed ⊆ A := by
      intro e he; obtain ⟨j,_,hj⟩ := mem_biUnion.mp he
      exact p.redContained j e (by simpa using hj)
    have dis : Disjoint added A := by
      apply disjoint_left.mpr
      intro e he; obtain ⟨j,_,rfl⟩ := mem_image.mp he; exact p.blueFresh j
    have inventoryEq := inventory A removed added sub dis w
    have optimal := terminal added removed addN dropN valid
    have diff : (∑ e ∈ added, w e) ≤ ∑ e ∈ removed, w e := by linarith
    have weightBlue : (∑ e ∈ added, w e) = ∑ j ∈ W, w (p.blue j) :=
      sum_image (by intro a ha b hb eq; exact (p.blue_id a b eq).resolve_right (bs a ha b hb))
    rw [weightBlue, written_sum p.red D ri w] at diff
    exact diff
  have h := long_circuit next (fun j => w (p.blue j)) (fun j => (p.red j).elim 0 w) k 0
    (fun i => (cmp i).trans_eq (add_zero _).symm)
  simpa using h

end PortComparison

end OrdinaryFactorWindows
#print axioms OrdinaryFactorWindows.long_circuit
#print axioms OrdinaryFactorWindows.short_circuit
#print axioms OrdinaryFactorWindows.touched_positions
#print axioms OrdinaryFactorWindows.exchange_admissible

#print axioms OrdinaryFactorWindows.port_comparison
