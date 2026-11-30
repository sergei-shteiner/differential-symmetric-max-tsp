import HybridRounding

namespace SparsePairCSP
open HybridRounding

def projected (p q : V → Bool) (i : V) : Bool := p i ^^ q i

def editsFor (xs : List V) (f : V → Bool) (b : Bool) : Nat :=
  count (fun i => bitCost (f i) b) xs

def minority (xs : List V) (f : V → Bool) : Nat :=
  min (editsFor xs f true) (editsFor xs f false)

def choose (xs : List V) (f : V → Bool) : Bool :=
  decide (editsFor xs f true ≤ editsFor xs f false)

theorem choose_cost (xs : List V) (f : V → Bool) :
    editsFor xs f (choose xs f) = minority xs f := by
  by_cases h : editsFor xs f true ≤ editsFor xs f false
  · simp [choose, minority, h, Nat.min_eq_left h]
  · simp [choose, minority, h, Nat.min_eq_right (Nat.le_of_lt (Nat.lt_of_not_ge h))]

theorem bit_pair_lower :
    ∀ p q p' q' : Bool, bitCost (p ^^ q) (p' ^^ q') ≤
      bitCost p p' + bitCost q q' := by decide

theorem bit_pair_upper :
    ∀ p q x : Bool, (p ^^ (p ^^ x)) = x ∧
      bitCost q (p ^^ x) = bitCost (p ^^ q) x := by decide

def hamming (sites : List V) (a b : V → Bool) : Nat :=
  count (fun i => bitCost (a i) (b i)) sites

private theorem triangle_bit :
    ∀ a b c : Bool, bitCost a c ≤ bitCost a b + bitCost b c := by decide

theorem triangle_word (xs : List V) (a b c : V → Bool) :
    hamming xs a c ≤ hamming xs a b + hamming xs b c := by
  induction xs with
  | nil => exact Nat.le_refl 0
  | cons i xs ih =>
    change bitCost (a i) (c i) + hamming xs a c ≤
      (bitCost (a i) (b i) + hamming xs a b) +
      (bitCost (b i) (c i) + hamming xs b c)
    have h := triangle_bit (a i) (b i) (c i)
    omega

/-- The empty-code convention is harmless for the nonempty codes used here. -/
def nearest (xs : List V) (a : V → Bool) : List (V → Bool) → Nat
  | [] => xs.length
  | c::cs => min (hamming xs a c) (nearest xs a cs)

theorem nearest_lipschitz (xs : List V) (a b : V → Bool) (cs : List (V → Bool)) :
    nearest xs a cs ≤ hamming xs a b + nearest xs b cs := by
  induction cs with
  | nil => simp [nearest]
  | cons c cs ih =>
    have h := triangle_word xs a b c
    simp only [nearest]
    omega

theorem data_projection_lower (xs : List V) (p q p' q' : V → Bool) :
    hamming xs (projected p q) (projected p' q') ≤
      count (fun i => bitCost (p i) (p' i) + bitCost (q i) (q' i)) xs := by
  induction xs with
  | nil => exact Nat.le_refl 0
  | cons i xs ih =>
    exact Nat.add_le_add (bit_pair_lower (p i) (q i) (p' i) (q' i)) ih

theorem data_projection_attained (xs : List V) (p q c : V → Bool) :
    ∃ p' q' : V → Bool, projected p' q' = c ∧
      count (fun i => bitCost (p i) (p' i) + bitCost (q i) (q' i)) xs =
        hamming xs (projected p q) c := by
  refine ⟨p, (fun i => p i ^^ c i), ?_, ?_⟩
  · funext i; exact (bit_pair_upper (p i) (q i) (c i)).1
  · unfold hamming count
    congr 1
    apply List.map_congr_left
    intro i _
    rw [(bit_pair_upper (p i) (q i) (c i)).2]
    simp [bitCost, projected]

theorem edits_lower (xs : List V) (p q p' q' : V → Bool) (x : Bool)
    (valid : ∀ i ∈ xs, projected p' q' i = x) :
    editsFor xs (projected p q) x ≤
      count (fun i => bitCost (p i) (p' i) + bitCost (q i) (q' i)) xs := by
  induction xs with
  | nil => exact Nat.le_refl 0
  | cons i xs ih =>
    have h := bit_pair_lower (p i) (q i) (p' i) (q' i)
    have hx := valid i (by simp)
    unfold projected at hx
    rw [hx] at h
    have tail := ih (fun j hj => valid j (by simp [hj]))
    change bitCost (p i ^^ q i) x + editsFor xs (projected p q) x ≤
      (bitCost (p i) (p' i) + bitCost (q i) (q' i)) +
      count (fun j => bitCost (p j) (p' j) + bitCost (q j) (q' j)) xs
    exact Nat.add_le_add h tail

theorem edits_attain (xs : List V) (p q : V → Bool) (x : Bool) :
    ∃ p' q' : V → Bool, (∀ i, projected p' q' i = x) ∧
      count (fun i => bitCost (p i) (p' i) + bitCost (q i) (q' i)) xs =
      editsFor xs (projected p q) x := by
  refine ⟨p, (fun i => p i ^^ x), (fun i => (bit_pair_upper (p i) (q i) x).1), ?_⟩
  unfold editsFor count
  congr 1
  apply List.map_congr_left
  intro i _
  rw [(bit_pair_upper (p i) (q i) x).2]
  simp [bitCost, projected]

theorem count_groups (vars : List X) (ports : X → List V) (f : V → Nat) :
    count f (vars.flatMap ports) = count (fun x => count f (ports x)) vars := by
  induction vars with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.flatMap_cons, count_append, ih]
    rfl

private theorem sum_zeros (xs : List V) : (xs.map (fun _ => (0 : Nat))).sum = 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [ih]

theorem decoded (clauses : List (Clause V)) (vars : List X)
    (owner : V → X) (ports : X → List V) (p q : V → Bool)
    (tag : ∀ x ∈ vars, ∀ i ∈ ports x, owner i = x)
    (partition : (clauses.flatMap occurrences).Perm (vars.flatMap ports)) :
    ∃ a : X → Bool, count (unsat a) (clauses.map (rename owner)) ≤
      count (unsat (projected p q)) clauses +
      count (fun x => minority (ports x) (projected p q)) vars := by
  let f := projected p q
  let a := fun x => choose (ports x) f
  refine ⟨a, ?_⟩
  have bound := clause_changes f (a ∘ owner) clauses
  rw [count_perm _ partition, count_groups] at bound
  have costs : count (fun x => count (fun i => bitCost (f i) ((a ∘ owner) i)) (ports x)) vars =
      count (fun x => minority (ports x) f) vars := by
    unfold count
    congr 1
    apply List.map_congr_left
    intro x hx
    rw [← choose_cost]
    unfold editsFor count
    congr 1
    apply List.map_congr_left
    intro i hi
    simp [a, tag x hx i hi]
  rw [costs] at bound
  rw [evaluation]
  exact bound

theorem encoded (clauses : List (Clause V)) (vars : List X)
    (owner : V → X) (ports : X → List V) (a : X → Bool)
    (tag : ∀ x ∈ vars, ∀ i ∈ ports x, owner i = x) :
    ∃ p q : V → Bool, count (unsat (projected p q)) clauses =
      count (unsat a) (clauses.map (rename owner)) ∧
      count (fun x => minority (ports x) (projected p q)) vars = 0 := by
  let p : V → Bool := fun _ => false
  let q := a ∘ owner
  have eq : projected p q = a ∘ owner := by funext i; simp [projected, p, q]
  refine ⟨p,q, ?_, ?_⟩
  · rw [eq, evaluation]
  rw [eq]
  have per (x : X) (hx : x ∈ vars) : editsFor (ports x) (a ∘ owner) (a x) = 0 := by
    unfold editsFor count
    suffices (((ports x).map fun i => bitCost ((a ∘ owner) i) (a x))) =
        (ports x).map (fun _ => 0) by rw [this]; exact sum_zeros _
    apply List.map_congr_left
    intro i hi
    simp [bitCost, tag x hx i hi]
  unfold count
  suffices (vars.map fun x => minority (ports x) (a ∘ owner)) =
      vars.map (fun _ => 0) by rw [this]; exact sum_zeros _
  apply List.map_congr_left
  intro x hx
  have h := per x hx
  cases ha : a x <;> simp [ha, minority] at h ⊢ <;> omega

/-- Any data cost changing by at most one per altered input has the same
majority decoding as the parity-clause cost. "transfer" is the incidence
Lipschitz estimate for the data boxes, independent of their arities. -/
theorem decode_lipschitz
    (inputs : List V) (vars : List X) (owner : V → X) (ports : X → List V)
    (p q : V → Bool) (data : (V → Bool) → Nat)
    (tag : ∀ x ∈ vars, ∀ i ∈ ports x, owner i = x)
    (partition : inputs.Perm (vars.flatMap ports))
    (transfer : ∀ f g, data g ≤ data f + count (fun i => bitCost (f i) (g i)) inputs) :
    ∃ a : X → Bool, data (a ∘ owner) ≤ data (projected p q) +
      count (fun x => minority (ports x) (projected p q)) vars := by
  let f := projected p q
  let a := fun x => choose (ports x) f
  refine ⟨a, ?_⟩
  have bound := transfer f (a ∘ owner)
  rw [count_perm _ partition, count_groups] at bound
  have costs : count (fun x => count (fun i => bitCost (f i) ((a ∘ owner) i)) (ports x)) vars =
      count (fun x => minority (ports x) f) vars := by
    unfold count
    congr 1
    apply List.map_congr_left
    intro x hx
    rw [← choose_cost]
    unfold editsFor count
    congr 1
    apply List.map_congr_left
    intro i hi
    simp [a, tag x hx i hi]
  rw [costs] at bound
  exact bound

theorem bounded_gate_unit (a b : Nat) (oneInput : a ≤ 1) (minoritySeven : a+b ≤ 3) :
    26*a + 25*b ≤ 76 := by omega

/-- 26/25 expansion and local costs yield the 13/304 unit-failure bound. -/
theorem unit_gap (m eps original dataFail siteFail inputErr edgeErr edits : Nat)
    (no : m ≤ 2*original + eps)
    (decoded : original ≤ dataFail + inputErr + edits)
    (expansion : 26*edits ≤ 25*edgeErr)
    (siteCosts : 26*inputErr + 25*edgeErr ≤ 76*siteFail) :
    13*m ≤ 76*(siteFail+dataFail) + 13*eps := by omega

end SparsePairCSP
