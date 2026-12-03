import ShortTour

/-! Any choice of discrete matchings between successive layers is represented
by its directed edges. Distinct tails and distinct heads allow independent
matchings at different interfaces to meet at the same intermediate city. -/
namespace CappedShortLayers

open PathSplice CheapSplice CappedShortTour

abbrev Arc := Nat × Nat

def join : Path Nat → Path Nat → Path Nat
  | .single a, .single b => .chain a [] b
  | .single a, .chain b bs c => .chain a (b :: bs) c
  | .chain a as b, .single c => .chain a (as ++ [b]) c
  | .chain a as b, .chain c cs d => .chain a (as ++ b :: c :: cs) d

theorem join_first (p q : Path Nat) : (join p q).first = p.first := by
  cases p <;> cases q <;> rfl
theorem join_last (p q : Path Nat) : (join p q).last = q.last := by
  cases p <;> cases q <;> rfl
theorem join_vertices (p q : Path Nat) : (join p q).vertices = p.vertices ++ q.vertices := by
  cases p <;> cases q <;> simp [join, Path.vertices, Path.first, Path.tail, List.append_assoc]
private theorem join_inside (w : Nat → Nat → Int) (p q : Path Nat) :
    inside w (join p q) = inside w p + w p.last q.first + inside w q := by
  cases p <;> cases q <;>
    simp [join, inside, Path.last, Path.first, walk, walk_split, Int.add_assoc]

/-- Sources still available for an incoming edge and sinks still available for
an outgoing edge are recorded by two permutations with complementary lists. -/
private theorem assemble (layer : Nat → Nat) (w : Nat → Nat → Int)
    (all : List Nat) (es : List Arc)
    (sources : (es.map Prod.fst).Nodup) (targets : (es.map Prod.snd).Nodup)
    (valid : ∀ e ∈ es, e.1 ∈ all ∧ e.2 ∈ all ∧ layer e.1+1 = layer e.2 ∧ w e.1 e.2 = 0) :
    ∃ f : Forest, (cities f).Perm all ∧
      ((f.map Path.first) ++ es.map Prod.snd).Perm all ∧
      ((f.map Path.last) ++ es.map Prod.fst).Perm all ∧
      (∀ p ∈ f, layer p.last + 1 = layer p.first + p.vertices.length ∧ inside w p = 0) := by
  classical
  induction es with
  | nil =>
    let f := all.map (Path.single (V := Nat))
    have cv : cities f = all := by
      clear valid
      induction all with
      | nil => rfl
      | cons a xs ih => change a :: cities (xs.map Path.single) = a::xs; rw [ih]
    refine ⟨f, cv ▸ List.Perm.refl _, ?_, ?_, ?_⟩
    · simp [f,List.map_map,Function.comp_def,Path.first]
    · simp [f,List.map_map,Function.comp_def,Path.last]
    · intro p hp
      obtain ⟨x,_,rfl⟩ := List.mem_map.mp hp
      simp [Path.first,Path.last,Path.vertices,Path.tail,inside]
  | cons e es ih =>
    obtain ⟨sf,st⟩ := List.nodup_cons.mp sources
    obtain ⟨tf,tt⟩ := List.nodup_cons.mp targets
    obtain ⟨aIn,bIn,step,zero⟩ := valid e (by simp)
    obtain ⟨f,cv,first,last,good⟩ := ih st tt (fun d hd => valid d (by simp [hd]))
    obtain ⟨p,hp,pe⟩ := List.mem_map.mp ((List.mem_append.mp (last.mem_iff.mpr aIn)).resolve_right sf)
    obtain ⟨q,hq,qe⟩ := List.mem_map.mp ((List.mem_append.mp (first.mem_iff.mpr bIn)).resolve_right tf)
    have ne : q ≠ p := by
      intro he
      subst q
      have g := (good p hp).1
      have sz : 1 ≤ p.vertices.length := by simp [Path.vertices]
      rw [pe,qe] at g
      omega
    let tail := f.erase p
    have order : (p::tail).Perm f := (List.perm_cons_erase hp).symm
    have qtail : q ∈ tail := (List.mem_cons.mp (order.mem_iff.mpr hq)).resolve_left ne
    let r := tail.erase q
    have reorder : (p::q::r).Perm f := ((List.perm_cons_erase qtail).symm.cons p).trans order
    let j := join p q
    refine ⟨j::r, ?_, ?_, ?_, ?_⟩
    · have h := (reorder.flatMap_right Path.vertices).trans cv
      change ((join p q).vertices ++ cities r).Perm all
      simpa only [join_vertices,List.append_assoc,List.flatMap_cons,cities] using h
    · have h := ((reorder.map Path.first).append_right (es.map Prod.snd)).trans first
      change (p.first :: q.first :: ((r.map Path.first) ++ es.map Prod.snd)).Perm all at h
      change (j.first :: ((r.map Path.first) ++ e.2 :: es.map Prod.snd)).Perm all
      rw [show j.first = p.first from join_first p q, ← qe]
      exact ((List.perm_middle (l₁ := r.map Path.first) (l₂ := es.map Prod.snd)).cons p.first).trans h
    · have h := ((reorder.map Path.last).append_right (es.map Prod.fst)).trans last
      change (p.last :: q.last :: ((r.map Path.last) ++ es.map Prod.fst)).Perm all at h
      change (j.last :: ((r.map Path.last) ++ e.1 :: es.map Prod.fst)).Perm all
      rw [show j.last = q.last from join_last p q, ← pe]
      exact ((List.perm_middle (l₁ := r.map Path.last) (l₂ := es.map Prod.fst)).cons q.last).trans
        ((List.Perm.swap _ _ _).trans h)
    · intro x hx
      rcases List.mem_cons.mp hx with hx | hx
      · subst x
        obtain ⟨gp,zp⟩ := good p hp
        obtain ⟨gq,zq⟩ := good q hq
        have edge := step
        rw [← pe, ← qe] at edge
        simp only [j,join_first,join_last,join_vertices,List.length_append,join_inside,zp,zq,
          pe,qe,zero,Int.add_zero,Int.zero_add,and_true]
        rw [qe] at gq
        rw [pe] at gp
        omega
      · exact good x (reorder.mem_iff.mp (by simp [hx]))

private theorem all_slots_count (f : Forest) (v : Nat) :
    slots f v = (f.map Path.first).count v + (f.map Path.last).count v := by
  induction f with
  | nil => rfl
  | cons p f ih =>
    change (p.first::p.last::allSlots f).count v = _
    change (allSlots f).count v = _ at ih
    simp only [List.map_cons,List.count_cons] at *
    omega

private theorem summed_zero (w : Nat → Nat → Int) (f : Forest)
    (hz : ∀ p ∈ f, inside w p = 0) : insides w f = 0 := by
  induction f with
  | nil => rfl
  | cons p f ih => simp [insides,hz p (by simp),ih (fun q hq => hz q (by simp [hq]))]

/-- The selected arcs form a bounded spanning forest of zero-weight paths.
For each city its free endpoint slots are exactly the missing incoming and
outgoing matches, counting both slots at an isolated city. -/
theorem realize_matchings {n L : Nat} (layer : Nat → Nat) (w : Nat → Nat → Int)
    (es : List Arc) (sources : (es.map Prod.fst).Nodup) (targets : (es.map Prod.snd).Nodup)
    (levels : ∀ v < n, layer v < L)
    (valid : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ layer e.1+1 = layer e.2 ∧ w e.1 e.2 = 0) :
    ∃ f : Forest, (cities f).Perm (List.range n) ∧
      (∀ p ∈ f, p.vertices.length ≤ L) ∧ insides w f = 0 ∧
      ∀ v < n, slots f v + (es.map Prod.fst).count v + (es.map Prod.snd).count v = 2 := by
  have membership (e : Arc) (he : e ∈ es) := valid e he
  obtain ⟨f,cv,first,last,good⟩ := assemble layer w (List.range n) es sources targets
    (by simpa only [List.mem_range] using membership)
  refine ⟨f,cv,?_,summed_zero w f (fun p hp => (good p hp).2),?_⟩
  · intro p hp
    have m : p.last ∈ f.map Path.last := List.mem_map.mpr ⟨p,hp,rfl⟩
    have fin := List.mem_range.mp (last.mem_iff.mp (List.mem_append.mpr (Or.inl m)))
    have rank := levels _ fin
    have size := (good p hp).1
    omega
  · intro v hv
    have cf := first.count_eq v
    have cl := last.count_eq v
    have one : (List.range n).count v = 1 := by rw [CheapForest.range_count_at, if_pos hv]
    rw [List.count_append,one] at cf cl
    rw [all_slots_count]
    omega

end CappedShortLayers

#print axioms CappedShortLayers.realize_matchings

#print axioms CappedShortLayers.join_first

#print axioms CappedShortLayers.join_last

#print axioms CappedShortLayers.join_vertices
