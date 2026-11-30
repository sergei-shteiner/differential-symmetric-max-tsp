import cheap_forest

namespace CheapCycles
open CheapForest

theorem nodup_map_injective (xs : List Nat) (d : Nat → Nat) (nd : (xs.map d).Nodup)
    (x y : Nat) (hx : x ∈ xs) (hy : y ∈ xs) (eq : d x = d y) : x = y := by
  induction xs with
  | nil => simp at hx
  | cons a xs ih =>
    obtain ⟨fresh,rest⟩ := List.nodup_cons.mp nd
    rcases List.mem_cons.mp hx with hx | hx <;> rcases List.mem_cons.mp hy with hy | hy
    · exact hx.trans hy.symm
    · subst x
      exact False.elim (fresh (List.mem_map.mpr ⟨y,hy,eq.symm⟩))
    · subst y
      exact False.elim (fresh (List.mem_map.mpr ⟨x,hx,eq⟩))
    · exact ih rest hx hy

theorem shifted_follows (d : Nat → Nat) (pre : List Nat) (a cur z : Nat) (post : List Nat)
    (trace : pre ++ [cur] = a :: post) (shift : pre.map d = post) (close : d cur = z) :
    follows d a post z := by
  induction pre generalizing a post with
  | nil =>
    subst post
    simp at trace
    change d a = z
    simpa [← trace] using close
  | cons u pre ih =>
    subst post
    have eqs := List.cons.inj trace
    have tail := ih (d u) (pre.map d) eqs.2 rfl
    exact ⟨congrArg d eqs.1.symm,tail⟩

structure Orbit (d : Nat → Nat) (xs : List Nat) where
  first : Nat
  tail : List Nat
  rest : List Nat
  partition : ((first :: tail) ++ rest).Perm xs
  closed : follows d first tail first
  stable : ((first :: tail).map d).Perm (first :: tail)

-- Follow the actual permutation until it returns to a. Unused vertices
-- strictly decrease at every nonclosing step.
theorem follow_out (d : Nat → Nat) (xs : List Nat) (nd : xs.Nodup)
    (perm : (xs.map d).Perm xs)
    (fuel : Nat) (a cur : Nat) (pre post todo : List Nat)
    (trace : pre ++ [cur] = a :: post) (shift : pre.map d = post)
    (partition : ((pre ++ [cur]) ++ todo).Perm xs) (bound : todo.length ≤ fuel) :
    Nonempty (Orbit d xs) := by
  induction fuel generalizing cur pre post todo with
  | zero =>
    have stopped : todo = [] := by cases todo <;> simp_all
    subst todo
    have full : (pre ++ [cur]).Perm xs := by simpa using partition
    have hc : cur ∈ xs := full.mem_iff.mp (by simp)
    have hc' : d cur ∈ xs := perm.mem_iff.mp (List.mem_map.mpr ⟨cur,hc,rfl⟩)
    have mem : d cur ∈ a :: post := by rw [← trace]; exact full.mem_iff.mpr hc'
    have close : d cur = a := by
      rcases List.mem_cons.mp mem with h | h
      · exact h
      · rw [← shift] at h
        obtain ⟨v,hv,eq⟩ := List.mem_map.mp h
        have hvxs : v ∈ xs := full.mem_iff.mp (List.mem_append.mpr (Or.inl hv))
        have same := nodup_map_injective xs d (perm.symm.nodup nd) v cur hvxs hc eq
        have disjoint := (List.pairwise_append.mp (full.symm.nodup nd)).2.2
        exact False.elim (disjoint v hv cur (by simp) same)
    have stable : ((a::post).map d).Perm (a::post) := by
      have step : ((a::post).map d).Perm (post ++ [a]) := by rw [← trace, List.map_append, shift]; simp [close]
      exact step.trans (List.perm_append_singleton a post)
    exact ⟨⟨a,post,[],by simpa [← trace] using full,
      shifted_follows d pre a cur a post trace shift close,stable⟩⟩
  | succ fuel ih =>
    have hcur : cur ∈ xs := partition.mem_iff.mp (by simp)
    have hnext : d cur ∈ xs := perm.mem_iff.mp (List.mem_map.mpr ⟨cur,hcur,rfl⟩)
    by_cases close : d cur = a
    · have stable : ((a::post).map d).Perm (a::post) := by
        have step : ((a::post).map d).Perm (post ++ [a]) := by rw [← trace, List.map_append, shift]; simp [close]
        exact step.trans (List.perm_append_singleton a post)
      exact ⟨⟨a,post,todo,by simpa [← trace] using partition,
        shifted_follows d pre a cur a post trace shift close,stable⟩⟩
    · have fresh : d cur ∉ pre ++ [cur] := by
        intro old
        rw [trace] at old
        have h : d cur ∈ post := (List.mem_cons.mp old).resolve_left close
        rw [← shift] at h
        obtain ⟨v,hv,eq⟩ := List.mem_map.mp h
        have hvxs : v ∈ xs := partition.mem_iff.mp (by simp [hv])
        have same := nodup_map_injective xs d (perm.symm.nodup nd) v cur hvxs hcur eq
        have inner := (List.pairwise_append.mp (partition.symm.nodup nd)).1
        have disjoint := (List.pairwise_append.mp inner).2.2
        exact disjoint v hv cur (by simp) same
      have hy := (List.mem_append.mp (partition.mem_iff.mpr hnext)).resolve_left fresh
      have reduced := todo.length_erase_of_mem hy
      have nonzero := List.length_pos_of_mem hy
      apply ih (d cur) (pre ++ [cur]) (post ++ [d cur]) (todo.erase (d cur))
      · rw [trace]; simp
      · simp [shift]
      · have selected := (List.perm_cons_erase hy).symm.append_left (pre ++ [cur])
        exact (by simpa [List.append_assoc] using selected.trans partition)
      · omega

theorem split_pairs : (xs : List Nat) → ∃ pairs : List (Nat × Nat),
    xs = pairCities pairs ∨ ∃ b, xs = pairCities pairs ++ [b]
  | [] => ⟨[], Or.inl rfl⟩
  | [a] => ⟨[], Or.inr ⟨a,rfl⟩⟩
  | a :: b :: xs => by
    obtain ⟨t,ht⟩ := split_pairs xs
    refine ⟨(a,b)::t, ?_⟩
    rcases ht with h | ⟨z,h⟩
    · subst xs; exact Or.inl rfl
    · subst xs; exact Or.inr ⟨z,rfl⟩

theorem as_cycle (d : Nat → Nat) (x : Nat) (tail : List Nat)
    (closed : follows d x tail x) (notfixed : x ≠ d x) :
    ∃ c : Cycle, c.exceptional ++ c.ordinary = x::tail ∧ c.certifies d := by
  cases tail with
  | nil => exact False.elim (notfixed (Eq.symm closed))
  | cons a tail =>
    obtain ⟨p,hp⟩ := split_pairs tail
    rcases hp with h | ⟨b,h⟩
    · subst tail; exact ⟨.even ((x,a)::p),rfl,closed⟩
    · subst tail; exact ⟨.odd x a b p,rfl,closed⟩

theorem decompose_aux (d : Nat → Nat) (fuel : Nat) (xs : List Nat)
    (nd : xs.Nodup) (perm : (xs.map d).Perm xs) (df : ∀ x ∈ xs, x ≠ d x)
    (size : xs.length ≤ fuel) :
    ∃ cs : List Cycle, (allCities cs).Perm xs ∧ ∀ c ∈ cs, c.certifies d := by
  induction fuel generalizing xs with
  | zero =>
    cases xs with
    | nil => exact ⟨[],List.Perm.nil,by simp⟩
    | cons a xs => simp at size
  | succ fuel ih =>
    cases xs with
    | nil => exact ⟨[],List.Perm.nil,by simp⟩
    | cons a xs =>
      obtain ⟨o⟩ := follow_out d (a::xs) nd perm xs.length a a [] [] xs rfl rfl
        (List.Perm.refl _) (Nat.le_refl _)
      obtain ⟨x,tail,rest,partition,closed,stable⟩ := o
      have hx := partition.mem_iff.mp (by simp : x ∈ (x::tail) ++ rest)
      obtain ⟨c,repr,cert⟩ := as_cycle d x tail closed (df x hx)
      have mapped := (partition.map d).trans (perm.trans partition.symm)
      rw [List.map_append] at mapped
      have same := (stable.symm.append_right (rest.map d)).trans mapped
      have next := (List.perm_append_left_iff (x::tail)).mp same
      have nd' := (List.pairwise_append.mp (partition.symm.nodup nd)).2.1
      have size' := partition.length_eq
      simp at size'
      simp at size
      obtain ⟨cs,cover,hc⟩ := ih rest nd' next
        (fun v hv => df v (partition.mem_iff.mp (List.mem_append.mpr (Or.inr hv)))) (by omega)
      refine ⟨c::cs, ?_, ?_⟩
      · change ((c.exceptional ++ c.ordinary) ++ allCities cs).Perm _
        rw [repr]
        exact (cover.append_left _).trans partition
      · intro k hk
        rcases List.mem_cons.mp hk with eq | mem
        · simpa [eq] using cert
        · exact hc k mem

theorem derangement_cycles (d : Nat → Nat) (n : Nat)
    (perm : ((List.range n).map d).Perm (List.range n))
    (derange : ∀ x < n, x ≠ d x) :
    ∃ cs : List Cycle, (allCities cs).Perm (List.range n) ∧ ∀ c ∈ cs, c.certifies d :=
  decompose_aux d n (List.range n) (List.nodup_range n) perm
    (fun x hx => derange x (List.mem_range.mp hx)) (by simp)

end CheapCycles
