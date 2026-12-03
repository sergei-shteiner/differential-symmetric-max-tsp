import Std

/-! Difference constraints on a finite residual network, with integer costs.
The distance from a vertex is the minimum price of a walk starting there,
where stopping at any vertex is allowed. Negating these distances gives
vertex prices. Only simple directed cycles need be tested. -/
namespace CenterDistances

variable {V : Type}

def cost (w : V → V → Int) : V → List V → Int
  | _, [] => 0
  | i, j :: xs => w i j + cost w j xs

def valid (arc : V → V → Bool) : V → List V → Prop
  | _, [] => True
  | i, j :: xs => arc i j = true ∧ valid arc j xs

def NoNegativeCycle (arc : V → V → Bool) (w : V → V → Int) : Prop :=
  ∀ i (interior : List V), (i :: interior).Nodup → valid arc i (interior ++ [i]) →
    0 ≤ cost w i (interior ++ [i])

theorem split_cost (w : V → V → Int) (s u : V) (pre post : List V) :
    cost w s (pre ++ u :: post) = cost w s (pre ++ [u]) + cost w u post := by
  induction pre generalizing s with
  | nil => simp [cost]
  | cons v pre ih =>
    change w s v + cost w v (pre ++ u :: post) = (w s v + cost w v (pre ++ [u])) + _
    rw [ih v]; omega

theorem split_valid (arc : V → V → Bool) (s u : V) (pre post : List V)
    (h : valid arc s (pre ++ u :: post)) :
    valid arc s (pre ++ [u]) ∧ valid arc u post := by
  induction pre generalizing s with
  | nil => exact ⟨⟨h.1, trivial⟩, h.2⟩
  | cons v pre ih =>
    obtain ⟨a,b⟩ := ih v h.2
    exact ⟨⟨h.1, a⟩, b⟩

/-- Prepending one arc to a simple path either gives a simple path or
closes a simple cycle whose removal leaves a path of no greater price. -/
theorem extend_simple (arc : V → V → Bool) (w : V → V → Int)
    (nc : NoNegativeCycle arc w) (u v : V) (tail : List V)
    (uv : arc u v = true) (simple : (v :: tail).Nodup) (ok : valid arc v tail) :
    ∃ ys, (u :: ys).Nodup ∧ valid arc u ys ∧
      (∀ j ∈ ys, j ∈ v :: tail) ∧ cost w u ys ≤ w u v + cost w v tail := by
  by_cases repeats : u ∈ v :: tail
  · obtain ⟨pre,post,eq⟩ := List.append_of_mem repeats
    have nd : (pre ++ u :: post).Nodup := eq ▸ simple
    obtain ⟨p,q,cross⟩ := List.pairwise_append.mp nd
    have un : u ∉ pre := fun hin => cross u hin u (by simp) rfl
    have closed : valid arc u (pre ++ u :: post) := eq ▸ (show valid arc u (v :: tail) from ⟨uv,ok⟩)
    obtain ⟨hcy,hpost⟩ := split_valid arc u u pre post closed
    have cheap := nc u pre (List.nodup_cons.mpr ⟨un,p⟩) hcy
    refine ⟨post,q,hpost,fun j hj => ?_,?_⟩
    · simp [eq, hj]
    · have h := split_cost w u u pre post
      rw [← eq] at h
      change w u v + cost w v tail = _ at h
      omega
  · exact ⟨v :: tail,List.nodup_cons.mpr ⟨repeats,simple⟩,⟨uv,ok⟩,fun _ h => h,Int.le_refl _⟩

theorem fits [DecidableEq V] (xs vs : List V) (distinct : xs.Nodup)
    (inside : ∀ i ∈ xs, i ∈ vs) : xs.length ≤ vs.length := by
  induction xs generalizing vs with
  | nil => simp
  | cons i xs ih =>
    obtain ⟨notin,tail⟩ := List.nodup_cons.mp distinct
    have mem := inside i (by simp)
    have small := ih (vs.erase i) tail (fun j hj =>
      (List.mem_erase_of_ne (show j ≠ i by intro e; subst j; exact notin hj)).mpr (inside j (by simp [hj])))
    rw [List.length_erase_of_mem mem] at small
    have := List.length_pos_of_mem mem
    simp only [List.length_cons]; omega

/-- A Bellman relaxation of a complete vector of previous distances. The
empty walk of price zero can be selected at any vertex. -/
def relax (vs : List V) (arc : V → V → Bool) (w : V → V → Int)
    (prev : V → Int) (u : V) : Int :=
  vs.foldr (fun v acc => if arc u v then min (w u v + prev v) acc else acc) 0

def distances (vs : List V) (arc : V → V → Bool) (w : V → V → Int) :
    Nat → V → Int
  | 0 => fun _ => 0
  | k+1 => relax vs arc w (distances vs arc w k)

private theorem relax_cases (vs : List V) (arc : V → V → Bool) (w : V → V → Int)
    (prev : V → Int) (u : V) : relax vs arc w prev u = 0 ∨
    ∃ v ∈ vs, arc u v = true ∧ relax vs arc w prev u = w u v + prev v := by
  induction vs with
  | nil => exact Or.inl rfl
  | cons v vs ih =>
    cases h : arc u v with
    | false =>
      simpa only [relax, List.foldr_cons, h, Bool.false_eq_true, if_false] using
        ih.imp_right (fun ⟨j,hj,e,t⟩ => ⟨j,List.mem_cons_of_mem _ hj,e,t⟩)
    | true =>
      by_cases le : w u v + prev v ≤ relax vs arc w prev u
      · exact Or.inr ⟨v,by simp,h,by simp [relax, h, Int.min_def, relax] at le ⊢; omega⟩
      · have eq : relax (v :: vs) arc w prev u = relax vs arc w prev u := by
          simp [relax, h, Int.min_def] at le ⊢; omega
        rw [eq]
        exact ih.imp_right fun ⟨j,hj,e,t⟩ => ⟨j,List.mem_cons_of_mem _ hj,e,t⟩

theorem relax_le (vs : List V) (arc : V → V → Bool) (w : V → V → Int)
    (prev : V → Int) (u : V) : relax vs arc w prev u ≤ 0 ∧
    ∀ v ∈ vs, arc u v = true → relax vs arc w prev u ≤ w u v + prev v := by
  induction vs with
  | nil => exact ⟨Int.le_refl _, by simp⟩
  | cons x vs ih =>
    have tail : relax (x :: vs) arc w prev u ≤ relax vs arc w prev u := by
      cases h : arc u x <;> simp [relax, h, Int.min_def] <;> split <;> omega
    refine ⟨Int.le_trans tail ih.1, fun v hv uv => ?_⟩
    rcases List.mem_cons.mp hv with e | e
    · subst v; simp [relax, uv, Int.min_def]; split <;> omega
    · exact Int.le_trans tail (ih.2 _ e uv)

theorem best_le (vs : List V) (arc : V → V → Bool) (w : V → V → Int)
    (u : V) (tail : List V) (k : Nat) (len : tail.length ≤ k)
    (ok : valid arc u tail) (inside : ∀ j ∈ tail, j ∈ vs) :
    distances vs arc w k u ≤ cost w u tail := by
  induction k generalizing u tail with
  | zero =>
    have e : tail = [] := List.length_eq_zero.mp (by omega)
    subst tail; exact Int.le_refl _
  | succ k ih =>
    have b := relax_le vs arc w (distances vs arc w k) u
    cases tail with
    | nil => exact b.1
    | cons v tail =>
      have t := ih v tail (by simpa using len) ok.2 (fun j hj => inside j (by simp [hj]))
      have f := b.2 v (inside v (by simp)) ok.1
      change _ ≤ w u v + cost w v tail
      exact Int.le_trans f (Int.add_le_add_left t _)

private theorem simple_best (vs : List V) (arc : V → V → Bool) (w : V → V → Int)
    (nc : NoNegativeCycle arc w) (k : Nat) (u : V) :
    ∃ tail, (u :: tail).Nodup ∧ valid arc u tail ∧ (∀ j ∈ tail, j ∈ vs) ∧
      cost w u tail ≤ distances vs arc w k u := by
  induction k generalizing u with
  | zero => exact ⟨[],by simp,trivial,by simp,Int.le_refl _⟩
  | succ k ih =>
    obtain h | ⟨v,hv,uv,h⟩ := relax_cases vs arc w (distances vs arc w k) u
    · exact ⟨[],by simp,trivial,by simp,by simp [distances,h,cost]⟩
    · obtain ⟨xs,nd,ok,ins,b⟩ := ih v
      obtain ⟨ys,s,valid',inside,price⟩ := extend_simple arc w nc u v xs uv nd ok
      refine ⟨ys,s,valid',fun j hj => ?_,?_⟩
      · rcases List.mem_cons.mp (inside j hj) with e | e
        · exact e ▸ hv
        · exact ins j e
      · change _ ≤ relax vs arc w (distances vs arc w k) u
        rw [h]; omega

/-- After |V| synchronous relaxations, negated distance labels satisfy every
residual arc. This theorem only assumes nonnegativity on simple cycles. -/
theorem price_constraints [DecidableEq V] (vs : List V) (arc : V → V → Bool)
    (w : V → V → Int) (nc : NoNegativeCycle arc w) (u v : V)
    (hv : v ∈ vs) (uv : arc u v = true) :
    let price := fun x => -distances vs arc w vs.length x
    price v ≤ w u v + price u := by
  obtain ⟨xs,nd,ok,ins,b⟩ := simple_best vs arc w nc vs.length v
  obtain ⟨ys,s,valid',inside,price⟩ := extend_simple arc w nc u v xs uv nd ok
  have iy (j) (hj : j ∈ ys) : j ∈ vs := by
    rcases List.mem_cons.mp (inside j hj) with e | e
    · exact e ▸ hv
    · exact ins j e
  have le := best_le vs arc w u ys vs.length (fits ys vs (List.nodup_cons.mp s).2 iy) valid' iy
  dsimp; omega

end CenterDistances

#print axioms CenterDistances.extend_simple
#print axioms CenterDistances.price_constraints

#print axioms CenterDistances.split_cost

#print axioms CenterDistances.split_valid

#print axioms CenterDistances.best_le

#print axioms CenterDistances.fits

#print axioms CenterDistances.relax_le
