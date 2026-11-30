import Std

/-! Signed sums use common integer units after clearing all rational
    denominators. A joining cost j can be directed: the blocks are already
    oriented, so it joins the last vertex of one to the first of the next. -/
namespace SeparatedCut

def chain (j : B → B → Int) (a : B) : List B → B → Int
  | [], b => j a b
  | x :: xs, b => j a x + chain j x xs b

theorem chain_nonpositive (j : B → B → Int) (side : B → Prop)
    (internal : ∀ a b, side a → side b → j a b ≤ 0)
    (a b : B) (xs : List B) (ha : side a) (hb : side b)
    (valid : ∀ x ∈ xs, side x) : chain j a xs b ≤ 0 := by
  induction xs generalizing a with
  | nil => exact internal a b ha hb
  | cons x xs ih =>
    have hx := valid x (List.mem_cons_self _ _)
    have h := ih x hx (fun z hz => valid z (List.mem_cons_of_mem _ hz))
    have step := internal a x ha hx
    simp only [chain]
    omega

/-- The order c₁, middleC, c₂, x₂, middleX, x₁ realizes the two chosen
    boundary connections. All inside-block prices sum to F in every order. -/
theorem grouped_comparator (j : B → B → Int) (C X : B → Prop)
    (cc : ∀ a b, C a → C b → j a b ≤ 0) (xx : ∀ a b, X a → X b → j a b ≤ 0)
    (c₁ c₂ x₁ x₂ : B) (middleC middleX : List B) (F : Int)
    (hc₁ : C c₁) (hc₂ : C c₂) (hx₁ : X x₁) (hx₂ : X x₂)
    (inC : ∀ a ∈ middleC, C a) (inX : ∀ a ∈ middleX, X a) :
    F + chain j c₁ middleC c₂ + j c₂ x₂ + chain j x₂ middleX x₁ + j x₁ c₁
      ≤ F + (j c₂ x₂ + j x₁ c₁) := by
  have one := chain_nonpositive j C cc c₁ c₂ middleC hc₁ hc₂ inC
  have two := chain_nonpositive j X xx x₂ x₁ middleX hx₂ hx₁ inX
  omega

/-- Two distinct neighbours of the second X-block suffice to separate
    its C endpoint from the chosen neighbour of the first X-block. -/
theorem separate_ends (c v w : V) (different : v ≠ w) :
    ∃ z, (z = v ∨ z = w) ∧ c ≠ z := by
  by_cases h : c = v
  · exact ⟨w, Or.inr rfl, h ▸ different⟩
  · exact ⟨v, Or.inl rfl, h⟩

theorem normalized_count (c x cc xx cross : Nat)
    (countC : 2*c=2*cc+cross) (countX : 2*x=2*xx+cross)
    (finished : cc=0 ∨ xx=0) : cc=c-x ∧ xx=x-c := by omega

/-- Prepayment and the grouped comparator transfer any ordinary factor p/q
    that applies to the two derived instances of the nonnegative problem. -/
theorem transfer (p q H F M m A B t : Int) (hp : 0 ≤ p) (hpq : p ≤ q)
    (long : M ≤ F+H) (short : m ≤ F+t) (ordinary : p*(H-t) ≤ q*(B-t))
    (lift : F+B ≤ A) : p*M+(q-p)*m ≤ q*A := by
  have h₁ := Int.mul_le_mul_of_nonneg_left long hp
  have h₂ := Int.mul_le_mul_of_nonneg_left short (show 0 ≤ q-p by omega)
  have h₃ := Int.mul_le_mul_of_nonneg_left lift (show 0 ≤ q by omega)
  simp only [Int.mul_add, Int.mul_sub, Int.sub_mul] at *
  omega

#print axioms grouped_comparator
#print axioms separate_ends
#print axioms normalized_count
#print axioms transfer

end SeparatedCut
