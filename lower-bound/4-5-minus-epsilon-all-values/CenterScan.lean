import CenterScaling

/-! Bellman–Ford with simple path witnesses and early extraction of negative
cycles. Each layer is tabulated once, and tests inspect explicit paths only.
The recursively specified distances occur solely in erased proof fields. -/
namespace CenterScan
open CenterFactor CenterOptimal CenterScaling CenterDistances

variable {V : Type} [DecidableEq V]

private def member {T : Type} [DecidableEq T] (u : T) : (xs : List T) → Decidable (u ∈ xs)
  | [] => .isFalse (List.not_mem_nil _)
  | v :: tail =>
    if h : u = v then .isTrue (List.mem_cons.mpr (.inl h))
    else match member u tail with
      | .isTrue a => .isTrue (List.mem_cons.mpr (.inr a))
      | .isFalse a => .isFalse (fun e => a ((List.mem_cons.mp e).resolve_left h))

private def decompose (u : V) : (xs : List V) → u ∈ xs →
    {parts : List V × List V // xs = parts.1 ++ u :: parts.2}
  | [], h => False.elim (List.not_mem_nil _ h)
  | v :: tail, h =>
    if e : u = v then ⟨([],tail),by simp [e]⟩
    else
      let r := decompose u tail ((List.mem_cons.mp h).resolve_left e)
      ⟨(v :: r.val.1,r.val.2),by simp [r.property]⟩

private structure Walk (y : V → V → Int) (u : Node V) where
  tail : List (Node V)
  simple : (u :: tail).Nodup
  ok : valid (arc y) u tail

private def emptyWalk (y : V → V → Int) (u : Node V) : Walk y u :=
  ⟨[],by simp,trivial⟩

private def price {y : V → V → Int} (w : V → V → Int) {u : Node V} (r : Walk y u) :=
  cost (edgePrice w) u r.tail

/-- Prepend an arc, returning a negative simple cycle as soon as one is
found. On a nonnegative cycle retain the suffix starting at the repeat. -/
private def extend (y w : V → V → Int) (u v : Node V) (uv : arc y u v = true) (r : Walk y v) :
    Except (Cycle y w) {s : Walk y u // price w s ≤ edgePrice w u v + price w r} :=
  letI : Decidable (u ∈ v :: r.tail) := member u (v :: r.tail)
  if mem : u ∈ v :: r.tail then
    let parts := decompose u (v :: r.tail) mem
    let pre := parts.val.1
    let post := parts.val.2
    have eq : v :: r.tail = pre ++ u :: post := parts.property
    have nd : (pre ++ u :: post).Nodup := eq ▸ r.simple
    have pair := List.pairwise_append.mp nd
    have notin : u ∉ pre := fun hin => pair.2.2 u hin u (by simp) rfl
    have ok : valid (arc y) u (pre ++ u :: post) :=
      eq ▸ (show valid (arc y) u (v :: r.tail) from ⟨uv,r.ok⟩)
    have split := split_valid (arc y) u u pre post ok
    if negative : cost (edgePrice w) u (pre ++ [u]) < 0 then
      .error ⟨u,pre,List.nodup_cons.mpr ⟨notin,pair.1⟩,split.1,negative⟩
    else
      .ok ⟨⟨post,pair.2.1,split.2⟩,by
        have h := split_cost (edgePrice w) u u pre post
        rw [← eq] at h
        change edgePrice w u v + price w r = _ at h
        change cost (edgePrice w) u post ≤ _
        omega⟩
  else
    .ok ⟨⟨v :: r.tail,List.nodup_cons.mpr ⟨mem,r.simple⟩,⟨uv,r.ok⟩⟩,Int.le_refl _⟩

/-- The scan counts each executed residual adjacency test. Early exits
carry the spent count; the bound is erased on compilation. -/
structure Meter (limit : Nat) (T : Type) where
  result : T
  inspections : Nat
  bound : inspections ≤ limit

/-- Each call evaluates one table entry eagerly. A lookup traverses at most
the length of the catalogue. Only queried rows contribute to the count. -/
private def tabulate {X E : Type} [DecidableEq X] {T : X → Type} {cap : Nat}
    (entry : (x : X) → Meter cap (Except E (T x))) :
    (xs : List X) → Meter (xs.length*cap) (Except E ((x : X) → x ∈ xs → T x))
  | [] => ⟨.ok (fun _ hx => False.elim (List.not_mem_nil _ hx)),0,Nat.zero_le _⟩
  | v :: vs =>
    let head := entry v
    match head.result with
    | .error e => ⟨.error e,head.inspections,by
        have := head.bound; simp only [List.length_cons,Nat.succ_mul]; omega⟩
    | .ok value =>
      let tail := tabulate entry vs
      let out := match tail.result with
        | .error e => .error e
        | .ok rest => .ok (fun x (hx : x ∈ v :: vs) =>
          if same : x = v then same ▸ value else rest x ((List.mem_cons.mp hx).resolve_left same))
      ⟨out,head.inspections + tail.inspections,by
        have := head.bound; have := tail.bound
        simp only [List.length_cons,Nat.succ_mul]; omega⟩

private abbrev Table (ns : List (Node V)) (y w : V → V → Int) (k : Nat) :=
  (u : Node V) → {r : Walk y u // price w r ≤ distances ns (arc y) (edgePrice w) k u}

private def row (ns : List (Node V)) (y w : V → V → Int) (k : Nat)
    (last : Table ns y w k) (u : Node V) :
    (cols : List (Node V)) → Meter cols.length (Except (Cycle y w) {r : Walk y u //
      price w r ≤ relax cols (arc y) (edgePrice w) (distances ns (arc y) (edgePrice w) k) u})
  | [] => ⟨.ok ⟨emptyWalk y u,Int.le_refl _⟩,0,Nat.zero_le _⟩
  | v :: vs =>
    let prev := row ns y w k last u vs
    match prev.result with
    | .error c => ⟨.error c,prev.inspections,by have := prev.bound; simp; omega⟩
    | .ok t =>
      ⟨if allowed : arc y u v = true then
        match extend y w u v allowed (last v).val with
        | .error c => .error c
        | .ok r =>
          let b := if price w r.val ≤ price w t.val then r.val else t.val
          .ok ⟨b,by
            have rt := r.property
            have tt := t.property
            have vv := (last v).property
            have b₁ : price w b ≤ price w r.val := by dsimp [b]; split <;> omega
            have b₂ : price w b ≤ price w t.val := by dsimp [b]; split <;> omega
            change price w b ≤ if arc y u v then min _ _ else _
            rw [allowed]; apply Int.le_min.mpr
            exact ⟨by omega,Int.le_trans b₂ tt⟩⟩
      else
        .ok ⟨t.val,by simpa only [relax,List.foldr_cons,if_neg allowed] using t.property⟩,
       prev.inspections+1,Nat.succ_le_succ prev.bound⟩

private def layers (ns : List (Node V)) (all : ∀ i, i ∈ ns) (y w : V → V → Int) :
    (k : Nat) → Meter (k*(ns.length*ns.length)) (Except (Cycle y w) (Table ns y w k))
  | 0 => ⟨.ok (fun u => ⟨emptyWalk y u,Int.le_refl _⟩),0,Nat.zero_le _⟩
  | k+1 =>
    let history := layers ns all y w k
    match history.result with
    | .error c => ⟨.error c,history.inspections,by
        have := history.bound; rw [Nat.succ_mul]; omega⟩
    | .ok prev =>
      let batch := tabulate (fun u => row ns y w k prev u ns) ns
      let out := match batch.result with
        | .error c => .error c
        | .ok entries => .ok fun u => entries u (all u)
      ⟨out,history.inspections+batch.inspections,by
        have := history.bound; have := batch.bound
        rw [Nat.succ_mul]; omega⟩

private theorem paid {T : Type} (a : T → T → Bool) (w : T → T → Int) (p : T → Int)
    (ge : ∀ u v, a u v = true → p u ≤ w u v + p v) (s last : T) (xs : List T)
    (ok : valid a s (xs ++ [last])) : p s - p last ≤ cost w s (xs ++ [last]) := by
  induction xs generalizing s with
  | nil => have := ge s last ok.1; simp [cost]; omega
  | cons v xs ih =>
    have h := ih v ok.2
    have := ge s v ok.1
    change p s - p last ≤ w s v + cost w v (xs ++ [last])
    omega

/-- Executable negative-cycle scan on the bipartite residual graph. It
tabulates at most 2n+1 layers of 2n rows, each inspecting 2n arcs.
Path lengths in the computational data are bounded by 2n. -/
def measuredScan (vs : List V) (complete : ∀ i, i ∈ vs) (y w : V → V → Int) :
    Meter ((2*vs.length+1)*(2*vs.length)*(2*vs.length)) (Decision y w) :=
  let ns : List (Node V) := vs.map Sum.inl ++ vs.map Sum.inr
  have all (x : Node V) : x ∈ ns := by cases x <;> simp [ns,List.mem_map,complete]
  let run := layers ns all y w (ns.length+1)
  have cap : run.inspections ≤ (2*vs.length+1)*(2*vs.length)*(2*vs.length) := by
    have len : ns.length = 2*vs.length := by simp [ns]; omega
    simpa only [len,Nat.mul_assoc] using run.bound
  match run.result with
  | .error c => ⟨.improve c,run.inspections,cap⟩
  | .ok table =>
    ⟨.done (by
      let p := distances ns (arc y) (edgePrice w) ns.length
      have stable (u : Node V) : p u ≤ distances ns (arc y) (edgePrice w) (ns.length+1) u := by
        let r := (table u).val
        have ins : ∀ j ∈ r.tail, j ∈ ns := fun j _ => all j
        have bound := best_le ns (arc y) (edgePrice w) u r.tail ns.length
          (fits r.tail ns (List.nodup_cons.mp r.simple).2 ins) r.ok ins
        exact Int.le_trans bound (table u).property
      have ge (u v) (h : arc y u v = true) : p u ≤ edgePrice w u v + p v :=
        Int.le_trans (stable u) ((relax_le ns (arc y) (edgePrice w) p u).2 v (all v) h)
      intro u interior _ valid'
      have := paid (arc y) (edgePrice w) p ge u u interior valid'
      omega),run.inspections,cap⟩

def scan (vs : List V) (complete : ∀ i, i ∈ vs) (y w : V → V → Int) : Decision y w :=
  (measuredScan vs complete y w).result

theorem scan_inspections (vs : List V) (complete : ∀ i, i ∈ vs) (y w : V → V → Int) :
    (measuredScan vs complete y w).inspections ≤ (2*vs.length+1)*(2*vs.length)*(2*vs.length) :=
  (measuredScan vs complete y w).bound

/-- Every stored path and every extracted cycle has at most 2n distinct
vertices. This also bounds the length inspected by prefix splitting and
the number of residual edge costs added while evaluating a candidate. -/
theorem simple_witness_size (vs : List V) (all : ∀ i, i ∈ vs) (xs : List (Node V))
    (simple : xs.Nodup) : xs.length ≤ 2*vs.length := by
  let ns : List (Node V) := vs.map Sum.inl ++ vs.map Sum.inr
  have full (u : Node V) : u ∈ ns := by cases u <;> simp [ns,List.mem_map,all]
  have h := fits xs ns simple (fun u _ => full u)
  have size : ns.length = 2*vs.length := by simp [ns]; omega
  exact size ▸ h

omit [DecidableEq V] in
/-- Bound every partial sum used to price a path or a negative-cycle
candidate. The magnitude estimate is linear in the number of arc reads. -/
theorem witness_cost_bound (w : V → V → Int) (M : Int) (nonneg : 0 ≤ M)
    (bound : ∀ i j, -M ≤ w i j ∧ w i j ≤ M) (u : Node V) (path : List (Node V)) :
    -((path.length : Int)*M) ≤ cost (edgePrice w) u path ∧
    cost (edgePrice w) u path ≤ (path.length : Int)*M := by
  have one (u v : Node V) : -M ≤ edgePrice w u v ∧ edgePrice w u v ≤ M := by
    cases u with
    | inl i =>
      cases v with
      | inl j => change -M ≤ 0 ∧ 0 ≤ M; omega
      | inr j => exact bound i j
    | inr j =>
      cases v with
      | inl i => have := bound i j; change -M ≤ -w i j ∧ -w i j ≤ M; omega
      | inr i => change -M ≤ 0 ∧ 0 ≤ M; omega
  induction path generalizing u with
  | nil => simp [cost]
  | cons v xs ih =>
    have step := one u v
    have tail := ih v
    simp only [cost,List.length_cons,Int.natCast_add,Int.add_mul,Int.natCast_one,Int.one_mul]
    omega

theorem scan_certifies (vs : List V) (complete : ∀ i, i ∈ vs) (y w : V → V → Int) :
    match scan vs complete y w with
    | .done _ => NoNegativeCycle (arc y) (edgePrice w)
    | .improve c => cost (edgePrice w) c.start (c.interior ++ [c.start]) < 0 := by
  cases scan vs complete y w with
  | done h => exact h
  | improve c => exact c.improves

end CenterScan

#print axioms CenterScan.scan
#print axioms CenterScan.scan_certifies

#print axioms CenterScan.scan_inspections

#print axioms CenterScan.simple_witness_size

#print axioms CenterScan.witness_cost_bound
