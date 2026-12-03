import CenterOptimal

namespace CenterComplete
open CenterFactor CenterOptimal

/-- Cyclic shift by k, used only with i,k < n. -/
def shift (n i k : Nat) := if i + k < n then i+k else i+k-n

private theorem shift_lt {n i k : Nat} (hi : i < n) (hk : k < n) : shift n i k < n := by
  unfold shift; split <;> omega

private theorem inject_k {n i k l : Nat} (_hi : i < n) (hk : k < n) (hl : l < n)
    (eq : shift n i k = shift n i l) : k = l := by
  unfold shift at eq; split at eq <;> split at eq <;> omega

private theorem inject_i {n i j k : Nat} (hi : i < n) (hj : j < n) (hk : k < n)
    (eq : shift n i k = shift n j k) : i = j := by
  simpa only [shift,Nat.add_comm i k,Nat.add_comm j k] using
    (@inject_k n k i j hk hi hj (by simpa only [shift,Nat.add_comm i k,Nat.add_comm j k] using eq))

private theorem predecessor (n j k : Nat) (hj : j < n) (hk : k < n) :
    ∃ i : Fin n, shift n i.val k = j := by
  refine ⟨⟨if k ≤ j then j-k else n+j-k, by split <;> omega⟩,?_⟩
  simp only [shift]; split <;> split <;> omega

private theorem flip_sum {V W : Type} (vs : List V) (ks : List W) (f : V → W → Int) :
    total vs (fun i => total ks (f i)) = total ks (fun k => total vs (fun i => f i k)) := by
  have zero {T : Type} (xs : List T) : total xs (fun _ => 0) = 0 := by
    induction xs with
    | nil => rfl
    | cons x xs ih => simpa [total] using ih
  induction vs with
  | nil => exact (zero ks).symm
  | cons i vs ih =>
    change total ks (f i) + total vs _ = total ks (fun k => f i k + _)
    rw [add_total,ih]; rfl

private theorem one_sums {T : Type} (xs : List T) :
    total xs (fun _ => 1) = (xs.length : Int) := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp only [total,List.map_cons,List.sum_cons,List.length_cons] at *; omega

private theorem indicator {T : Type} [DecidableEq T] (vs : List T) (nd : vs.Nodup) (k : T) :
    total vs (fun v => if v = k then 1 else 0) = (if k ∈ vs then 1 else 0) := by
  induction vs with
  | nil => simp [total]
  | cons v vs ih =>
    have d := List.nodup_cons.mp nd
    change (if v = k then 1 else 0) + total vs _ = _
    rw [ih d.2]
    by_cases h : v = k
    · subst v; simp [d.1]
    · simp [h,Ne.symm h]

private theorem single (ks : List Nat) (nd : ks.Nodup) (P : Nat → Prop)
    [DecidablePred P] (unique : ∀ i ∈ ks, ∀ j ∈ ks, P i → P j → i = j) :
    total ks (fun k => if P k then 1 else 0) = 0 ∨ total ks (fun k => if P k then 1 else 0) = 1 := by
  by_cases present : ∃ k ∈ ks, P k
  · obtain ⟨k,hk,p⟩ := present
    right
    rw [total_eq ks _ (fun j => if j = k then 1 else 0) (fun j hj => by
      by_cases h : P j
      · simp [h,p,unique j hj k hk h p]
      · have diff : j ≠ k := fun e => h (e ▸ p)
        simp [h,diff]),indicator ks nd k,if_pos hk]
  · left
    have zero {T : Type} (xs : List T) : total xs (fun _ => 0) = 0 := by
      induction xs with
      | nil => rfl
      | cons x xs ih => simpa [total] using ih
    rw [total_eq ks _ (fun _ => 0) (fun j hj => if_neg (fun h => present ⟨j,hj,h⟩)),zero]

def seedMatrix (n d : Nat) (i j : Fin n) : Int :=
  total (List.range d) (fun k => if shift n i.val (k+1) = j.val then 1 else 0)

/-- Union of the cyclic shifts by 1 through d, disjoint in each row and
column. No feasibility or optimization hypothesis is required. -/
theorem seed_factor (n d : Nat) (degree : d < n) (vs : List (Fin n)) (nd : vs.Nodup)
    (all : ∀ i, i ∈ vs) : Factor vs (d : Int) (seedMatrix n d) := by
  let ks := List.range d
  let f (i j : Fin n) (k : Nat) : Int := if shift n i.val (k+1) = j.val then 1 else 0
  let y (i j : Fin n) := total ks (f i j)
  have hk (k) (mem : k ∈ ks) : k+1 < n := by
    have := List.mem_range.mp mem
    omega
  change Factor vs (d : Int) y
  refine ⟨?_,?_,?_,?_⟩
  · intro i _ j _
    apply single ks (List.nodup_range d) (fun k => shift n i.val (k+1) = j.val)
    intro k a l b u v
    have := inject_k i.isLt (hk k a) (hk l b) (u.trans v.symm)
    omega
  · intro i _
    have allzero (k) (mem : k ∈ ks) : f i i k = 0 := by
      have := hk k mem
      have := i.isLt
      simp only [f,shift]; split <;> split <;> omega
    change total ks _ = 0
    rw [total_eq ks _ (fun _ => 0) allzero]
    have zero {T : Type} (xs : List T) : total xs (fun _ => 0) = 0 := by
      induction xs with
      | nil => rfl
      | cons x xs ih => simpa [total] using ih
    apply zero
  · intro i _
    change total vs (fun j => total ks (f i j)) = _
    rw [flip_sum]
    have h (k) (mem : k ∈ ks) : total vs (fun j => f i j k) = 1 := by
      let v : Fin n := ⟨shift n i.val (k+1),shift_lt i.isLt (hk k mem)⟩
      rw [total_eq vs _ (fun j => if j = v then 1 else 0) (fun j _ => by
        dsimp only [f]; change (if v.val = j.val then _ else _) = _
        have e : v.val = j.val ↔ j = v := Fin.val_inj.trans eq_comm
        simp only [e]),indicator,if_pos (all v)] <;> assumption
    rw [total_eq ks _ _ h,one_sums]; simp [ks]
  · intro j _
    change total vs (fun i => total ks (f i j)) = _
    rw [flip_sum]
    have h (k) (mem : k ∈ ks) : total vs (fun i => f i j k) = 1 := by
      obtain ⟨u,uu⟩ := predecessor n j.val (k+1) j.isLt (hk k mem)
      rw [total_eq vs _ (fun i => if i = u then 1 else 0) (fun i _ => by
        dsimp only [f]
        have e : shift n i.val (k+1) = j.val ↔ i = u :=
          ⟨fun z => Fin.ext (inject_i i.isLt u.isLt (hk k mem) (z.trans uu.symm)),fun z => z ▸ uu⟩
        simp only [e]),indicator,if_pos (all u)] <;> assumption
    rw [total_eq ks _ _ h,one_sums]; simp [ks]

theorem seed (n d : Nat) (degree : d < n) (vs : List (Fin n)) (nd : vs.Nodup)
    (all : ∀ i, i ∈ vs) : ∃ y, Factor vs (d : Int) y :=
  ⟨seedMatrix n d,seed_factor n d degree vs nd all⟩

/-- Existence of capped symmetric centering for a complete graph on n
vertices, for every 0 ≤ d < n. Multiplying prices by 2 avoids halves. -/
theorem centering (n d : Nat) (degree : d < n) (vs : List (Fin n)) (nd : vs.Nodup)
    (all : ∀ i, i ∈ vs) (w : Fin n → Fin n → Int) (sym : ∀ i j, w i j = w j i) :
    ∃ (p : Fin n → Int) (a : Fin n → Fin n → Int),
      (∀ i ∈ vs, a i i = 0 ∧ total vs (a i) = 2*(d : Int)) ∧
      (∀ i ∈ vs, ∀ j ∈ vs, a i j = a j i ∧ 0 ≤ a i j ∧ a i j ≤ 2 ∧
        (i ≠ j → 2 * w i j - p i - p j < 0 → a i j = 2) ∧
        (0 < a i j → 2 * w i j - p i - p j ≤ 0)) :=
  centering_from_feasible vs nd all w sym (d : Int) (seed n d degree vs nd all)

/-- The diagonal is omitted from the saturation hypothesis. Counting it
as potentially forbidden increases the bound by at most one. -/
theorem signed_degree {V : Type} [DecidableEq V] (vs : List V) (nd : vs.Nodup)
    (i : V) (hi : i ∈ vs) (s a : V → V → Int) (d : Int)
    (row : total vs (a i) = 2*d) (nonneg : ∀ j ∈ vs, 0 ≤ a i j)
    (sat : ∀ j ∈ vs, i ≠ j → s i j < 0 → a i j = 2) :
    total vs (fun j => if s i j < 0 then 1 else 0) ≤ d+1 := by
  have cmp {T : Type} (xs : List T) (f g : T → Int) (h : ∀ x ∈ xs, f x ≤ g x) :
      total xs f ≤ total xs g := by
    induction xs with
    | nil => exact Int.le_refl _
    | cons x xs ih => exact Int.add_le_add (h x (by simp)) (ih (fun j hj => h j (by simp [hj])))
  have h := cmp vs (fun j => 2 * (if s i j < 0 then 1 else 0))
    (fun j => a i j + 2 * (if j = i then 1 else 0)) (fun j hj => by
      have := nonneg j hj
      by_cases e : j = i
      · subst j; by_cases b : s i i < 0 <;> simp [b] <;> omega
      · by_cases b : s i j < 0
        · have sat' := sat j hj (Ne.symm e) b
          simp [e,b,sat']
        · simp [e,b]; omega)
  rw [mul_total,add_total,mul_total,indicator vs nd i,if_pos hi,row] at h
  omega

end CenterComplete

#print axioms CenterComplete.seed
#print axioms CenterComplete.centering

#print axioms CenterComplete.signed_degree

#print axioms CenterComplete.seed_factor
