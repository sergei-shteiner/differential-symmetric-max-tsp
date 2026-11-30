import Std

namespace CappedDual

/-- The nonnegative contribution of one edge to the LP duality gap.
    Integer scaling for flows and weights may use different denominators. -/
def gap (x cap signed upper : Int) := x * (signed + upper) + (cap - x) * upper

private theorem each_zero {E : Type} (es : List E) (g : E → Int)
    (pos : ∀ e ∈ es, 0 ≤ g e) (sum : (es.map g).sum = 0) : ∀ e ∈ es, g e = 0 := by
  have list_nonneg (ys : List E) (p : ∀ e ∈ ys, 0 ≤ g e) : 0 ≤ (ys.map g).sum := by
    induction ys with
    | nil => simp
    | cons a ys ih =>
      exact Int.add_nonneg (p a (by simp)) (ih (fun e he => p e (by simp [he])))
  induction es with
  | nil => simp
  | cons a es ih =>
    have pa := pos a (by simp)
    have pt : ∀ e ∈ es, 0 ≤ g e := fun e he => pos e (by simp [he])
    have nn := list_nonneg es pt
    simp only [List.map_cons, List.sum_cons] at sum
    intro e he
    rcases List.mem_cons.mp he with h | h
    · subst e; omega
    · exact ih pt (by omega) e h

/-- From feasible scaled primal and dual data and zero total gap, both
    sign implications hold on every edge, including ties and zero flows. -/
theorem edge_signs {E : Type} (es : List E) (x s z : E → Int) (cap : Int)
    (bounds : ∀ e ∈ es, 0 ≤ x e ∧ x e ≤ cap ∧ 0 ≤ z e ∧ 0 ≤ s e + z e)
    (closed : (es.map (fun e => gap (x e) cap (s e) (z e))).sum = 0) :
    ∀ e ∈ es, (s e < 0 → x e = cap) ∧ (0 < x e → max 0 (s e) = 0) := by
  have positive (e : E) (he : e ∈ es) : 0 ≤ gap (x e) cap (s e) (z e) := by
    obtain ⟨x0, xc, z0, sc⟩ := bounds e he
    exact Int.add_nonneg (Int.mul_nonneg x0 sc) (Int.mul_nonneg (by omega) z0)
  intro e he
  obtain ⟨x0, xc, z0, sc⟩ := bounds e he
  have local_gap := each_zero es _ positive closed e he
  unfold gap at local_gap
  have p := Int.mul_nonneg x0 sc
  have q := Int.mul_nonneg (by omega : 0 ≤ cap - x e) z0
  constructor
  · intro hn
    apply Int.le_antisymm xc
    by_cases h : cap ≤ x e
    · exact h
    · have := Int.mul_pos (by omega : 0 < cap - x e) (by omega : 0 < z e)
      omega
  · intro hx
    by_cases h : s e ≤ 0
    · omega
    · have := Int.mul_pos hx (by omega : 0 < s e + z e)
      omega

private theorem summed_cap {E : Type} (es : List E) (x : E → Int)
    (bad : E → Bool) (cap : Int) (nn : ∀ e ∈ es, 0 ≤ x e)
    (sat : ∀ e ∈ es, bad e = true → x e = cap) :
    cap * ((es.filter bad).length : Int) ≤ (es.map x).sum := by
  induction es with
  | nil => simp
  | cons a es ih =>
    have tail := ih (fun e he => nn e (by simp [he])) (fun e he => sat e (by simp [he]))
    have head := nn a (by simp)
    cases h : bad a with
    | false => simpa [List.filter_cons, h] using (show cap * ((es.filter bad).length : Int) ≤ x a + (es.map x).sum by omega)
    | true =>
      have hit := sat a (by simp) h
      simp [List.filter_cons, h, Int.mul_add]
      omega

/-- Applied to the incident edges of one vertex. Cap and row mass have
    been scaled so that the row mass is `d * cap`. -/
theorem forbidden_degree {E : Type} (incident : List E) (x : E → Int)
    (bad : E → Bool) (cap d : Int) (cap_pos : 0 < cap)
    (nn : ∀ e ∈ incident, 0 ≤ x e) (sat : ∀ e ∈ incident, bad e = true → x e = cap)
    (row : (incident.map x).sum = cap * d) : ((incident.filter bad).length : Int) ≤ d := by
  have h := summed_cap incident x bad cap nn sat
  rw [row] at h
  exact Int.le_of_mul_le_mul_left h cap_pos

end CappedDual

#print axioms CappedDual.edge_signs
#print axioms CappedDual.forbidden_degree
