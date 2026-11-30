import Std

namespace ShortTourExchange

def value {V : Type} (h : V → V → Nat) (es : List (V × V)) : Nat :=
  (es.map (fun p => h p.1 p.2)).sum

def star {V : Type} (h : V → V → Nat) (vertices : List V) (u : V) : Nat :=
  (vertices.map (h u)).sum

def adjacent {V : Type} (a : V) : List V → List (V × V)
  | [] => []
  | b::tail => (a,b)::adjacent b tail

private theorem adjacent_len {V : Type} (a : V) (xs : List V) :
    (adjacent a xs).length = xs.length := by
  induction xs generalizing a with
  | nil => rfl
  | cons b xs ih => simp [adjacent, ih]

private theorem adjacent_sum {V : Type} (h : V → V → Nat) (u v a : V) (xs : List V) :
    ((adjacent a xs).map (fun p => h u p.2 + h v p.1)).sum ≤
      star h xs u + h v a + star h xs v := by
  induction xs generalizing a with
  | nil => simp [adjacent, star]
  | cons b xs ih =>
    have step := ih b
    change ((adjacent b xs).map (fun p => h u p.snd + h v p.fst)).sum ≤
      (xs.map (h u)).sum + h v b + (xs.map (h v)).sum at step
    simp only [adjacent, List.map_cons, List.sum_cons, star]
    omega

private theorem sum_lower {E : Type} (es : List E) (f : E → Nat) (b : Nat)
    (bound : ∀ a ∈ es, b ≤ f a) : es.length*b ≤ (es.map f).sum := by
  induction es with
  | nil => simp
  | cons e es ih =>
    have hh := bound e (by simp)
    have ht := ih (fun a ha => bound a (by simp [ha]))
    simp only [List.length_cons, Nat.succ_mul, List.map_cons, List.sum_cons]
    omega

private theorem minimum_cost {E : Type} (a : E) (es : List E) (f : E → Nat) :
    ∃ b ∈ a::es, ∀ e ∈ a::es, f b ≤ f e := by
  induction es generalizing a with
  | nil =>
    refine ⟨a, by simp, ?_⟩
    intro e he
    have eq : e=a := by simpa using he
    simp [eq]
  | cons e es ih =>
    obtain ⟨b, hb, best⟩ := ih e
    by_cases test : f a ≤ f b
    · refine ⟨a, by simp, ?_⟩
      intro v hv
      rcases List.mem_cons.mp hv with h | h
      · simp [h]
      · exact Nat.le_trans test (best v h)
    · refine ⟨b, List.mem_cons_of_mem _ hb, ?_⟩
      intro v hv
      rcases List.mem_cons.mp hv with h | h
      · subst v; omega
      · exact best v h

/-- On the path u,a,b,...,v there are length(tail)+1 = n-3
    nonincident cuts. Some legal cut's two new links together cost at
    most the sum of the endpoint stars divided by this count. The path
    order is u,a,b,...,v; the star list below is a permutation of it. -/
theorem cheap_exchange {V : Type} (h : V → V → Nat) (u v a b : V) (xs : List V) :
    ∃ e ∈ adjacent a (b::xs),
      (xs.length+1)*(h u e.2+h v e.1) ≤
        star h (u::v::a::b::xs) u + star h (u::v::a::b::xs) v := by
  let price : V×V → Nat := fun p => h u p.2 + h v p.1
  obtain ⟨p,hp,best⟩ := minimum_cost (a,b) (adjacent b xs) price
  refine ⟨p, hp, ?_⟩
  have lower := sum_lower (adjacent a (b::xs)) price (price p) best
  rw [adjacent_len] at lower
  have upper := adjacent_sum h u v a (b::xs)
  simp only [star, List.map_cons, List.sum_cons] at upper ⊢
  change (xs.length+1)*(h u p.2+h v p.1) ≤
      ((adjacent a (b::xs)).map (fun p => h u p.2 + h v p.1)).sum at lower
  omega

private theorem perm_sum {E : Type} (f : E → Nat) {a b : List E} (p : a.Perm b) :
    (a.map f).sum = (b.map f).sum := by
  induction p with
  | nil => rfl
  | cons v _ ih => simp [ih]
  | swap x y xs => simp only [List.map_cons, List.sum_cons]; omega
  | trans _ _ left right => exact left.trans right

/-- The state consists of ordinary and marked edge occurrences. Only
    initial connectors receive marks. Every exchange removes a marked uv
    and a second edge xy, which may have its own mark. New edges are
    ordinary. Arbitrary permutations allow choosing marks in any order. -/
inductive Repairs {V : Type} (h : V → V → Nat) (s : V → Nat) (D : Nat) :
    List (V×V) → List (V×V) → List (V×V) → Prop
  | done (free) : Repairs h s D free [] free
  | one {u v x y free marks result}
      (budget : D*(h u y+h v x) ≤ s u+s v)
      (later : Repairs h s D ((u,y)::(v,x)::free) marks result) :
      Repairs h s D ((x,y)::free) ((u,v)::marks) result
  | both {u v x y free marks result}
      (budget : D*(h u y+h v x) ≤ s u+s v)
      (later : Repairs h s D ((u,y)::(v,x)::free) marks result) :
      Repairs h s D free ((u,v)::(x,y)::marks) result
  | reorder {free marks free' marks' result} (a : free.Perm free') (b : marks.Perm marks')
      (later : Repairs h s D free' marks' result) : Repairs h s D free marks result

theorem charge_repairs {V : Type} {h : V → V → Nat} {s : V → Nat} {D : Nat}
    {free marks result : List (V×V)} (r : Repairs h s D free marks result) :
    D*value h result ≤ D*value h free + value (fun u v => s u+s v) marks := by
  induction r with
  | done free => simp [value]
  | one budget later ih =>
    simp only [value, List.map_cons, List.sum_cons, Nat.mul_add] at ih ⊢
    rw [Nat.mul_add] at budget
    omega
  | both budget later ih =>
    simp only [value, List.map_cons, List.sum_cons, Nat.mul_add] at ih ⊢
    rw [Nat.mul_add] at budget
    omega
  | reorder a b later ih =>
    unfold value at ih ⊢
    rw [perm_sum _ a, perm_sum _ b]
    exact ih

/-- Signed extrema may be negative or equal. All factors are scaled by Q.
    alpha/Q is the ordinary guarantee, sigma/Q bounds the price of
    repairing the long tour, and beta/Q bounds the short tour. -/
theorem signed_guarantee (A m M H Q rho alpha beta sigma : Int)
    (qpos : 0 < Q) (r0 : 0 ≤ rho) (r1 : rho ≤ Q) (h0 : 0 ≤ H)
    (max_bound : M ≤ H) (short : Q*m ≤ beta*H)
    (long : (alpha-sigma)*H ≤ Q*A)
    (budget : Q*sigma+(Q-rho)*beta ≤ Q*(alpha-rho)) :
    rho*M + (Q-rho)*m ≤ Q*A := by
  have max' := Int.mul_le_mul_of_nonneg_left max_bound r0
  have max'' := Int.mul_le_mul_of_nonneg_left max' (by omega : 0 ≤ Q)
  have short' := Int.mul_le_mul_of_nonneg_left short (by omega : 0 ≤ Q-rho)
  have long' := Int.mul_le_mul_of_nonneg_left long (by omega : 0 ≤ Q)
  have bud := Int.mul_le_mul_of_nonneg_right budget h0
  apply Int.le_of_mul_le_mul_left (a := Q) (h := qpos)
  simp only [Int.add_mul, Int.sub_mul, Int.mul_sub, Int.mul_add,
    Int.mul_assoc, Int.mul_left_comm, Int.mul_comm] at max'' short' long' bud ⊢
  omega

/-- A zero starting forest leaves only the charges of its original ends.
    The input bounds allow signed minima and an arbitrary nonnegative cap C.
    For the weighted rotation theorem use C=4 and D=n-3. -/
theorem short_bound (d D C m charge stars H n : Int)
    (d0 : 0 ≤ d) (c0 : 0 ≤ C)
    (exchange : D*m ≤ charge) (endpoints : d*charge ≤ C*stars)
    (uniform_tour : stars ≤ (n-1)*H) :
    d*D*m ≤ C*(n-1)*H := by
  have one := Int.mul_le_mul_of_nonneg_left exchange d0
  have two := Int.mul_le_mul_of_nonneg_left uniform_tour c0
  simp only [Int.mul_assoc] at *; omega

/-- Write k/l for the retained fraction after the long repair and b/c
    for the short-tour fraction, with positive denominators and b<c.
    The ratio numerator is kc-bl, denominator l(c-b); their difference is
    c(l-k). No positivity of either signed tour score is assumed. -/
theorem finite_ratio (k l b c A m M H : Int)
    (kn : 0 ≤ k*c-b*l) (kl : k ≤ l) (bc : b ≤ c)
    (max_bound : M ≤ H) (short : c*m ≤ b*H) (long : k*H ≤ l*A) :
    (k*c-b*l)*M + (c*(l-k))*m ≤ (l*(c-b))*A := by
  have one := Int.mul_le_mul_of_nonneg_left max_bound kn
  have two := Int.mul_le_mul_of_nonneg_left short (by omega : 0 ≤ l-k)
  have three := Int.mul_le_mul_of_nonneg_left long (by omega : 0 ≤ c-b)
  simp only [Int.sub_mul, Int.mul_sub, Int.mul_assoc, Int.mul_left_comm, Int.mul_comm] at one two three ⊢
  omega

end ShortTourExchange

#print axioms ShortTourExchange.cheap_exchange
#print axioms ShortTourExchange.charge_repairs
#print axioms ShortTourExchange.signed_guarantee

#print axioms ShortTourExchange.short_bound
#print axioms ShortTourExchange.finite_ratio
