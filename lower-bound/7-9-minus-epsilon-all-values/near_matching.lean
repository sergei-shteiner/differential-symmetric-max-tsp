import path_splice
import cover_repair

namespace NearMatching
open PathSplice CoverRepair
variable {V : Type} [DecidableEq V]
abbrev Edge (V : Type) := V × V
def meets (v : V) (e : Edge V) : Bool := decide (v=e.1 ∨ v=e.2)
def touches (a b : Edge V) := meets a.1 b || meets a.2 b
def disjoint (a b : Edge V) : Prop := touches a b = false

theorem count_or {X : Type} (p q : X → Bool) (xs : List X) :
    xs.countP (fun x => p x || q x) ≤ xs.countP p + xs.countP q := by
  induction xs with
  | nil => simp
  | cons a xs ih => cases hp : p a <;> cases hq : q a <;> simp [List.countP_cons,hp,hq] <;> omega

private theorem cost_le {X : Type} (s : X → Int) (xs : List X) (b : Int)
    (bound : ∀ x ∈ xs, s x ≤ b) : (xs.map s).sum ≤ (xs.length : Int)*b := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have h := bound x (by simp)
    have t := ih (fun y hy => bound y (by simp [hy]))
    simp only [List.map_cons, List.sum_cons, List.length_cons, Int.natCast_add,
      Int.add_mul, Int.one_mul]
    omega

private theorem perm_sum {X : Type} (s : X → Int) {xs ys : List X} (p : xs.Perm ys) :
    (xs.map s).sum = (ys.map s).sum := by
  induction p with
  | nil => rfl
  | cons _ _ h => simp [h]
  | swap => simp [Int.add_left_comm]
  | trans _ _ a b => exact a.trans b

def greedy : Nat → List (Edge V) → List (Edge V)
  | 0, _ | _, [] => []
  | k+1, e::es => e :: greedy k (es.filter (fun f => !(touches e f)))

theorem greedy_spec (s : Edge V → Int) (pos : ∀ e, 0 ≤ s e)
    (fuel : Nat) (es : List (Edge V)) (enough : es.length ≤ fuel)
    (sorted : es.Pairwise (fun a b => s b ≤ s a))
    (degree : ∀ v, es.countP (meets v) ≤ 28) :
    (greedy fuel es).Pairwise disjoint ∧
    (∀ e ∈ greedy fuel es, e ∈ es) ∧
    (es.map s).sum ≤ 55*((greedy fuel es).map s).sum := by
  induction fuel generalizing es with
  | zero =>
    have h : es = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst es; simp [greedy]
  | succ k ih =>
    cases es with
    | nil => simp [greedy]
    | cons e es =>
      let rest := es.filter (fun f => !(touches e f))
      let dropped := es.filter (touches e)
      have sub : rest.Sublist es := List.filter_sublist _
      have en : rest.length ≤ k := by have := sub.length_le; simp at enough; omega
      have sd := List.pairwise_cons.mp sorted
      have deg (v : V) : rest.countP (meets v) ≤ 28 := by
        have mono := (sub.filter (meets v)).length_le
        rw [← List.countP_eq_length_filter, ← List.countP_eq_length_filter] at mono
        have bound := degree v
        simp only [List.countP_cons] at bound
        split at bound <;> omega
      obtain ⟨dis, inc, gain⟩ := ih rest en (sd.2.sublist sub) deg
      have amount : dropped.length ≤ 54 := by
        change (es.filter (touches e)).length ≤ 54
        rw [← List.countP_eq_length_filter]
        have h := count_or (meets e.1) (meets e.2) es
        have a := degree e.1
        have b := degree e.2
        simp [List.countP_cons, meets] at a b
        change es.countP (fun f => meets e.1 f || meets e.2 f) ≤ 54; omega
      have cl := cost_le s dropped (s e) (fun f hf => sd.1 f (List.mem_filter.mp hf).1)
      have mult : (dropped.length : Int) * s e ≤ 54 * s e :=
        Int.mul_le_mul_of_nonneg_right (by omega) (pos e)
      have total := perm_sum s (List.filter_append_perm (touches e) es)
      change ((dropped ++ rest).map s).sum = _ at total
      rw [List.map_append] at total
      have addsum (xs ys : List Int) : (xs ++ ys).sum = xs.sum + ys.sum := by
        induction xs with
        | nil => simp
        | cons x xs ih => simp [ih, Int.add_assoc]
      rw [addsum] at total
      change (e :: greedy k rest).Pairwise disjoint ∧ _ ∧ _
      refine ⟨List.pairwise_cons.mpr ⟨?_, dis⟩, ?_, ?_⟩
      · intro f hf
        have h := (List.mem_filter.mp (inc f hf)).2; simpa [disjoint] using h
      · intro f hf
        rcases List.mem_cons.mp hf with eq | h
        · simp [eq]
        · exact List.mem_cons_of_mem _ (List.mem_filter.mp (inc f h)).1
      · change s e + (es.map s).sum ≤ 55*(s e + ((greedy k rest).map s).sum)
        omega

theorem bounded_degree (s : Edge V → Int) (pos : ∀ e, 0 ≤ s e)
    (es : List (Edge V)) (degree : ∀ v, es.countP (meets v) ≤ 28) :
    ∃ ms : List (Edge V), ms.Pairwise disjoint ∧ (∀ e ∈ ms, e ∈ es) ∧
      (es.map s).sum ≤ 55*(ms.map s).sum := by
  let order := fun a b => decide (s b ≤ s a)
  let ss := es.mergeSort order
  have perm : ss.Perm es := List.mergeSort_perm _ _
  have sorted : ss.Pairwise (fun a b => s b ≤ s a) := by
    change (es.mergeSort order).Pairwise _
    have h := List.sorted_mergeSort (le := order)
      (fun a b c hab hbc => by simp [order] at *; omega)
      (fun a b => by simp [order]; omega) es
    simpa [order] using h
  obtain ⟨h1,h2,h3⟩ := greedy_spec s pos ss.length ss (Nat.le_refl _) sorted
    (fun v => (perm.countP_eq (meets v)) ▸ degree v)
  exact ⟨_, h1, fun e he => perm.mem_iff.mp (h2 e he), (perm_sum s perm) ▸ h3⟩

def ends : List (Edge V) → List V
  | [] => []
  | e::es => e.1 :: e.2 :: ends es

omit [DecidableEq V] in
theorem mem_ends (v : V) (es : List (Edge V)) :
    v ∈ ends es ↔ ∃ e ∈ es, v=e.1 ∨ v=e.2 := by
  induction es with
  | nil => simp [ends]
  | cons e es ih => simp [ends, ih, or_assoc]

theorem ends_distinct (es : List (Edge V)) (loopless : ∀ e ∈ es, e.1 ≠ e.2)
    (matching : es.Pairwise disjoint) : (ends es).Nodup := by
  induction es with
  | nil => simp [ends]
  | cons e es ih =>
    have pp := List.pairwise_cons.mp matching
    have no (v : V) (hv : v=e.1 ∨ v=e.2) : v ∉ ends es := by
      intro hm
      obtain ⟨f,hf,incident⟩ := (mem_ends _ _).mp hm
      have h := pp.1 f hf
      rcases hv with rfl | rfl <;> simp_all [disjoint, touches, meets]
    simp only [ends, List.nodup_cons, List.mem_cons, not_or]
    exact ⟨⟨loopless e (by simp), no e.1 (Or.inl rfl)⟩, no e.2 (Or.inr rfl),
      ih (fun f hf => loopless f (by simp [hf])) pp.2⟩

theorem pad (xs all : List V) (distinct : xs.Nodup) (mem : ∀ x ∈ xs, x ∈ all) :
    ∃ tail, (xs ++ tail).Perm all := by
  induction xs generalizing all with
  | nil => exact ⟨all, .refl _⟩
  | cons x xs ih =>
    have head := mem x (by simp)
    have split := List.perm_cons_erase head
    have nd := List.nodup_cons.mp distinct
    have sub (y : V) (hy : y ∈ xs) : y ∈ all.erase x := by
      have h := split.mem_iff.mp (mem y (by simp [hy]))
      rcases List.mem_cons.mp h with rfl | hm
      · exact False.elim (nd.1 hy)
      · exact hm
    obtain ⟨tail,h⟩ := ih _ nd.2 sub
    exact ⟨tail,(h.cons x).trans split.symm⟩

def blocks : List (Edge V) → List V → List (Path V)
  | [], tail => tail.map Path.single
  | e::es, tail => (Path.chain e.1 [] e.2) :: blocks es tail

omit [DecidableEq V] in
theorem blocks_cities (es : List (Edge V)) (tail : List V) :
    cities (blocks es tail) = ends es ++ tail := by
  induction es with
  | nil =>
    induction tail with
    | nil => rfl
    | cons v vs ih => change v :: cities (blocks [] vs) = _; rw [ih]; rfl
  | cons e es ih => change e.1 :: e.2 :: cities (blocks es tail) = _; rw [ih]; rfl

omit [DecidableEq V] in
theorem blocks_score (w : V → V → Int) (es : List (Edge V)) (tail : List V) :
    insides w (blocks es tail) = (es.map (fun e => w e.1 e.2)).sum := by
  induction es with
  | nil =>
    induction tail with
    | nil => rfl
    | cons v vs ih => change 0 + insides w (blocks [] vs) = _; rw [ih, Int.zero_add]
  | cons e es ih => change w e.1 e.2 + insides w (blocks es tail) = _; rw [ih]; rfl

/-- A bounded-degree near-edge graph on these cities costs at most 55
    times the best tour. The conclusion supplies the comparison tour. -/
theorem near_tour (w : V → V → Int) (hw : ∀ x y, 0 ≤ w x y)
    (all : List V) (es : List (Edge V)) (degree : ∀ v, es.countP (meets v) ≤ 28)
    (valid : ∀ e ∈ es, e.1 ∈ all ∧ e.2 ∈ all ∧ e.1 ≠ e.2) :
    ∃ route : List V, route.Perm all ∧ edgeSum w es ≤ 55*cycleCost w route := by
  obtain ⟨ms, pr, sub, gain⟩ := bounded_degree (fun e => w e.1 e.2) (fun e => hw ..) es degree
  have good := fun e he => valid e (sub e he)
  obtain ⟨tail,hp⟩ := pad (ends ms) all (ends_distinct _ (fun e he => (good e he).2.2) pr)
    (fun x hx => by
      obtain ⟨e, he, rfl | rfl⟩ := (mem_ends _ _).mp hx
      · exact (good e he).1
      · exact (good e he).2.1)
  let ps := blocks ms tail
  refine ⟨cities ps, (blocks_cities ms tail) ▸ hp, ?_⟩
  have ge (ls : List (Path V)) : insides w ls ≤ cycleCost w (cities ls) := by
    cases ls with
    | nil => exact Int.le_refl 0
    | cons p rest =>
      rw [cycle_decomposition]
      have := connectors_nonneg w hw p.last p.first rest; omega
  have h := ge ps
  change insides w (blocks ms tail) ≤ _ at h
  rw [blocks_score] at h
  exact Int.le_trans gain (Int.mul_le_mul_of_nonneg_left h (by decide))

def neighborhood (succ pred : Nat → Nat) (v : Nat) : List Nat :=
  let step := fun (f : Nat → Nat) (k : Nat) => Nat.rec v (fun _ x => f x) (k+1)
  (List.range 14).map (step succ) ++ (List.range 14).map (step pred)

def opposite (v : Nat) (e : Edge Nat) := if v=e.1 then e.2 else e.1

private theorem mapped_nodup {A B : Type} (f : A → B) (xs : List A) (nd : xs.Nodup)
    (inj : ∀ x ∈ xs, ∀ y ∈ xs, f x = f y → x=y) : (xs.map f).Nodup := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have n := List.nodup_cons.mp nd
    refine List.nodup_cons.mpr ⟨?_, ih n.2 (fun a ha b hb =>
      inj a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb))⟩
    intro hx
    obtain ⟨y,hy,eq⟩ := List.mem_map.mp hx
    have := inj y (List.mem_cons_of_mem _ hy) x (by simp) eq
    exact n.1 (this ▸ hy)

/-- An actual list of edges selected by cyclic distance at most fourteen
    has degree at most 28. Multiple coincidences of neighbors in a short
    cycle cause no problem. Edges use their smaller vertex as first end. -/
theorem cyclic_degree (succ pred : Nat → Nat) (es : List (Edge Nat)) (nd : es.Nodup)
    (canonical : ∀ e ∈ es, e.1 < e.2)
    (near : ∀ e ∈ es, e.2 ∈ neighborhood succ pred e.1 ∧ e.1 ∈ neighborhood succ pred e.2)
    (v : Nat) : es.countP (meets v) ≤ 28 := by
  let hit := es.filter (meets v)
  have data (p : Edge Nat) (hp : p ∈ hit) : p.1 < p.2 ∧ (v=p.1 ∨ v=p.2) := by
    have h := List.mem_filter.mp hp
    exact ⟨canonical p h.1, by simpa [meets] using h.2⟩
  have uniq := mapped_nodup (opposite v) hit (nd.sublist (List.filter_sublist _)) (by
    intro x hx y hy eq
    obtain ⟨ox, hx⟩ := data x hx
    obtain ⟨oy, hy⟩ := data y hy
    have parts (e : Edge Nat) (h : v=e.1 ∨ v=e.2) :
        (v=e.1 ∧ opposite v e=e.2) ∨ (v=e.2 ∧ opposite v e=e.1) := by
      by_cases hh : v=e.1
      · exact Or.inl ⟨hh, if_pos hh⟩
      · exact Or.inr ⟨h.resolve_left hh, if_neg hh⟩
    rcases parts x hx with ⟨_,ex⟩ | ⟨_,ex⟩ <;>
      rcases parts y hy with ⟨_,ey⟩ | ⟨_,ey⟩ <;>
      rw [ex,ey] at eq <;> apply Prod.ext <;> omega)
  have cover (y : Nat) (hy : y ∈ hit.map (opposite v)) : y ∈ neighborhood succ pred v := by
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hy
    have rel := near p (List.mem_filter.mp hp).1
    obtain ⟨ord, hv | hv⟩ := data p hp
    · simpa [opposite, hv] using rel.1
    · have ne : p.2 ≠ p.1 := by omega
      simpa [opposite, hv, ne] using rel.2
  obtain ⟨extra, perm⟩ := pad (hit.map (opposite v)) (neighborhood succ pred v) uniq cover
  have len := perm.length_eq
  simp [neighborhood] at len
  rw [List.countP_eq_length_filter]
  change hit.length ≤ 28
  omega

end NearMatching
