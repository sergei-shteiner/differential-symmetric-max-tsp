import path_splice

namespace CoverRepair
open PathSplice
variable {V : Type}

def edges (a : V) : List V → V → List (V × V)
  | [], z => [(a,z)]
  | b :: bs, z => (a,b) :: edges b bs z

def edgeSum (w : V → V → Int) (es : List (V × V)) : Int :=
  (es.map (fun e => w e.1 e.2)).sum

theorem edges_walk (w : V → V → Int) (a z : V) (xs : List V) :
    edgeSum w (edges a xs z) = walk w a xs z := by
  induction xs generalizing a with
  | nil => simp [edges, edgeSum, walk]
  | cons b bs ih => change w a b + edgeSum w (edges b bs z) = _; rw [ih]; rfl

theorem edges_count (a z : V) (xs : List V) : (edges a xs z).length = xs.length+1 := by
  induction xs generalizing a with
  | nil => rfl
  | cons b bs ih => simp [edges, ih]

theorem connectors_nonneg (w : V → V → Int) (hw : ∀ x y, 0 ≤ w x y) (a z : V)
    (ps : List (Path V)) : 0 ≤ connectors w a ps z := by
  induction ps generalizing a with
  | nil => exact hw a z
  | cons p rest ih => exact Int.add_nonneg (hw a p.first) (ih p.last)

/-- Open one specified edge of the walk and insert all loose path blocks at
    that exact occurrence. This directly includes the closing edge a→z. -/
theorem insert_paths (w : V → V → Int) (hw : ∀ x y, 0 ≤ w x y)
    (a z : V) (xs : List V) (e : V × V) (hit : e ∈ edges a xs z) (ps : List (Path V)) :
    ∃ ys, ys.Perm (xs ++ cities ps) ∧
      walk w a xs z + insides w ps ≤ walk w a ys z + w e.1 e.2 := by
  induction xs generalizing a with
  | nil =>
    have eq : e = (a,z) := by simpa [edges] using hit
    subst e; refine ⟨cities ps, .refl _, ?_⟩
    rw [walk_blocks]; have := connectors_nonneg w hw a z ps
    simp only [walk]; omega
  | cons b bs ih =>
    rcases List.mem_cons.mp hit with h | h
    · subst e; refine ⟨cities ps ++ b :: bs, List.perm_append_comm, ?_⟩
      rw [walk_split, walk_blocks]
      have := connectors_nonneg w hw a b ps
      simp only [walk]; omega
    · obtain ⟨ys, hp, hc⟩ := ih b h
      refine ⟨b :: ys, hp.cons b, ?_⟩
      simp only [walk]; omega

structure LongCycle (V : Type) where
  first : V
  rest : List V
  long : 3 ≤ rest.length

def nodes (c : LongCycle V) := c.first :: c.rest
def allNodes (cs : List (LongCycle V)) := cs.flatMap nodes
def allEdges (cs : List (LongCycle V)) := cs.flatMap (fun c => edges c.first c.rest c.first)

theorem cover_size (cs : List (LongCycle V)) : (allEdges cs).length = (allNodes cs).length := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    change (edges c.first c.rest c.first ++ allEdges cs).length = (nodes c ++ allNodes cs).length
    simp [edges_count, ih, nodes]; omega

theorem sum_append (w : V → V → Int) (es fs : List (V × V)) :
    edgeSum w (es ++ fs) = edgeSum w es + edgeSum w fs := by
  induction es with
  | nil => simp [edgeSum]
  | cons e es ih =>
    change w e.1 e.2 + edgeSum w (es ++ fs) = (w e.1 e.2 + edgeSum w es) + _
    rw [ih, Int.add_assoc]

theorem repair_at_edge (w : V → V → Int) (hw : ∀ x y, 0 ≤ w x y)
    (cs : List (LongCycle V)) (e : V × V) (hit : e ∈ allEdges cs) (ps : List (Path V)) :
    ∃ ds : List (LongCycle V), (allNodes ds).Perm (allNodes cs ++ cities ps) ∧
      edgeSum w (allEdges cs) + insides w ps ≤ edgeSum w (allEdges ds) + w e.1 e.2 := by
  induction cs with
  | nil => simp [allEdges] at hit
  | cons c cs ih =>
    change e ∈ edges c.first c.rest c.first ++ allEdges cs at hit
    rcases List.mem_append.mp hit with h | h
    · obtain ⟨ys, perm, cost⟩ := insert_paths w hw _ _ _ e h ps
      let d : LongCycle V := ⟨c.first, ys, by have := perm.length_eq; simp at this; have := c.long; omega⟩
      refine ⟨d :: cs, ?_, ?_⟩
      · change ((c.first :: ys) ++ allNodes cs).Perm ((nodes c ++ allNodes cs) ++ cities ps)
        exact ((perm.cons c.first).append_right _).trans (by
          simp only [nodes, List.cons_append, List.append_assoc]
          exact (List.perm_append_comm.append_left c.rest).cons c.first)
      · change edgeSum w (_ ++ allEdges cs) + _ ≤ edgeSum w (_ ++ allEdges cs) + _
        simp only [sum_append, edges_walk]; change _ ≤ walk w c.first ys c.first + _ + _
        omega
    · obtain ⟨ds, perm, cost⟩ := ih h
      refine ⟨c :: ds, ?_, ?_⟩
      · change (nodes c ++ allNodes ds).Perm ((nodes c ++ allNodes cs) ++ cities ps)
        simpa only [List.append_assoc] using perm.append_left (nodes c)
      · change edgeSum w (_ ++ allEdges cs) + _ ≤ edgeSum w (_ ++ allEdges ds) + _
        simp only [sum_append]; omega

theorem cheapest (w : V → V → Int) (e : V × V) (es : List (V × V)) :
    ∃ f ∈ e :: es, ((e :: es).length : Int)*w f.1 f.2 ≤ edgeSum w (e :: es) := by
  let score := fun (p : V × V) => -(w p.1 p.2)
  obtain ⟨hm, hh⟩ := PathSplice.best_spec score e es
  let f := PathSplice.best score e es
  refine ⟨f, hm, ?_⟩
  have sum_bound (xs : List (V × V)) (bounds : ∀ p ∈ xs, w f.1 f.2 ≤ w p.1 p.2) :
      (xs.length : Int)*w f.1 f.2 ≤ edgeSum w xs := by
    induction xs with
    | nil => simp [edgeSum]
    | cons p ps ih =>
      have a := bounds p (by simp)
      have b := ih (fun t ht => bounds t (by simp [ht]))
      simpa [edgeSum, Int.add_mul, Int.add_comm, Int.add_left_comm] using Int.add_le_add a b
  apply sum_bound
  intro p hp
  have h := hh p hp
  change -(w p.1 p.2) ≤ -(w f.1 f.2) at h; omega

theorem inside_nonneg (w : V → V → Int) (hw : ∀ x y, 0 ≤ w x y) (p : Path V) :
    0 ≤ inside w p := by
  cases p with
  | single _ => exact Int.le_refl 0
  | chain a xs b =>
    change 0 ≤ walk w a xs b
    induction xs generalizing a with
    | nil => exact hw a b
    | cons x xs ih => exact Int.add_nonneg (hw a x) (ih x)

theorem insides_nonneg (w : V → V → Int) (hw : ∀ x y, 0 ≤ w x y) (ps : List (Path V)) :
    0 ≤ insides w ps := by
  induction ps with
  | nil => exact Int.le_refl 0
  | cons p ps ih => exact Int.add_nonneg (inside_nonneg w hw p) ih

theorem cheap_completion (w : V → V → Int) (hw : ∀ x y, 0 ≤ w x y)
    (cs : List (LongCycle V)) (ps : List (Path V)) (n : Int)
    (size : n = ((allNodes cs).length : Int) + ((cities ps).length : Int)) (large : 4 ≤ n) :
    let Q := edgeSum w (allEdges cs) + insides w ps
    ∃ ds : List (LongCycle V), (allNodes ds).Perm (allNodes cs ++ cities ps) ∧
      (n-3)*(Q-edgeSum w (allEdges ds)) ≤ Q := by
  intro Q
  have hp := insides_nonneg w hw ps
  have wpos (es : List (V × V)) : 0 ≤ edgeSum w es := by
    induction es with
    | nil => exact Int.le_refl 0
    | cons e es ih => exact Int.add_nonneg (hw e.1 e.2) ih
  have hq : 0 ≤ Q := Int.add_nonneg (wpos _) hp
  have hn : 0 ≤ n-3 := by omega
  by_cases enough : 4 ≤ (cities ps).length
  · cases ps with
    | nil => simp [cities] at enough
    | cons p rest =>
      let c : LongCycle V := ⟨p.first, p.tail ++ cities rest, by
        change 4 ≤ (p.first :: (p.tail ++ cities rest)).length at enough
        simpa using enough⟩
      refine ⟨c :: cs, List.perm_append_comm, ?_⟩
      have ident : edgeSum w (edges c.first c.rest c.first) = cycleCost w (cities (p::rest)) :=
        edges_walk w _ _ _
      have hjoin := connectors_nonneg w hw p.last p.first rest
      change (n-3)*(Q-edgeSum w (edges c.first c.rest c.first ++ allEdges cs)) ≤ Q
      rw [sum_append, ident, cycle_decomposition]
      have diff : Q - (insides w (p::rest) + connectors w p.last rest p.first +
          edgeSum w (allEdges cs)) ≤ 0 := by dsimp [Q]; omega
      exact Int.le_trans (Int.mul_nonpos_of_nonneg_of_nonpos hn diff) hq
  · have bound : n-3 ≤ ((allEdges cs).length : Int) := by rw [cover_size]; omega
    cases ls : allEdges cs with
    | nil => simp [ls] at bound; omega
    | cons e es =>
      obtain ⟨f, mem, cheap⟩ := cheapest w e es
      rw [← ls] at mem cheap
      obtain ⟨ds, hperm, cost⟩ := repair_at_edge w hw cs f mem ps
      refine ⟨ds, hperm, ?_⟩
      have damage : Q - edgeSum w (allEdges ds) ≤ w f.1 f.2 := by dsimp [Q]; omega
      exact Int.le_trans (Int.mul_le_mul_of_nonneg_left damage hn)
        (Int.le_trans (Int.mul_le_mul_of_nonneg_right bound (hw f.1 f.2))
          (Int.le_trans cheap (by dsimp [Q]; omega)))

end CoverRepair
