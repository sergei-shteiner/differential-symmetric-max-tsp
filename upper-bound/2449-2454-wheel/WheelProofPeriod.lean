import WheelProofCircle

/-! Periodic checker gaps, rational Perron witnesses and the actual one-cycle
trace. Every iteration refers to the same labelled cyclic-cut construction. -/
namespace WheelProofPeriod
open Finset WheelProofMatching WheelProofCuts WheelProofCircle
open scoped BigOperators

abbrev Vec := Bool → ℚ≥0

def mm (a b : Mat) : Mat := fun i j => ∑ l, a i l * b l j
def ident : Mat := fun i j => if i=j then 1 else 0
def act (a : Mat) (v : Vec) (i : Bool) := ∑ j, a i j * v j

def prod (U : Bool → Mat) : List Bool → Mat
  | [] => ident
  | x :: xs => mm (U x) (prod U xs)

def rep (xs : List Bool) : ℕ → List Bool
  | 0 => []
  | r+1 => xs ++ rep xs r

def marks (xs : List Bool) : Finset (Fin xs.length) := univ.filter (fun i => xs.get i)

theorem mat_of_marks (U : Bool → Mat) (xs : List Bool) :
    matProduct (fun i => U (decide (i ∈ marks xs))) = prod U xs := by
  have same (xs : List Bool) (i : Fin xs.length) : decide (i ∈ marks xs) = xs.get i := by simp [marks]
  simp_rw [same]
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    funext i j
    change (∑ b : Bool, U x i b * matProduct (fun a : Fin xs.length => U (xs.get a)) b j) = _
    rw [ih]
    rfl

theorem mm_assoc (a b c : Mat) : mm (mm a b) c = mm a (mm b c) := by
  funext i j; simp only [mm, Fintype.sum_bool]; ring

theorem prod_append (U : Bool → Mat) (xs ys : List Bool) :
    prod U (xs++ys) = mm (prod U xs) (prod U ys) := by
  induction xs with
  | nil => funext i j; simp [prod, ident, mm]
  | cons x xs ih => change mm (U x) (prod U (xs++ys)) = _; rw [ih, ← mm_assoc]; rfl

theorem act_mm (a b : Mat) (v : Vec) : act (mm a b) v = act a (act b v) := by
  funext i; simp only [act, mm, Fintype.sum_bool]; ring

theorem act_mono (a : Mat) (v w : Vec) (h : ∀ i, v i ≤ w i) (i : Bool) : act a v i ≤ act a w i :=
  sum_le_sum (fun j _ => mul_le_mul_left' (h j) _)

theorem act_scale (a : Mat) (v : Vec) (c : ℚ≥0) : act a (fun i => c*v i) = fun i => c * act a v i := by
  funext i; simp only [act, Fintype.sum_bool]; ring

theorem iterate (U : Bool → Mat) (pattern : List Bool) (v : Vec) (L : ℚ≥0)
    (h : ∀ i, act (prod U pattern) v i ≤ L*v i) (r : ℕ) (i : Bool) :
    act (prod U (rep pattern r)) v i ≤ L^r*v i := by
  induction r generalizing i with
  | zero => simp [rep, prod, ident, act]
  | succ r ih =>
    rw [rep, prod_append, act_mm]
    have h' := act_mono (prod U pattern) _ _ ih i
    rw [act_scale] at h'
    calc
      _ ≤ _ := h'
      _ ≤ L^r * (L*v i) := mul_le_mul_left' (h i) _
      _ = _ := by rw [pow_succ, mul_assoc]

theorem perron_period (U : Bool → Mat) (pattern : List Bool) (v : Vec) (L : ℚ≥0)
    (hv : ∀ i, 0 < v i) (h : ∀ i, act (prod U pattern) v i ≤ L*v i) (r : ℕ) :
    (∑ b : Bool, matProduct (fun i => U (decide (i ∈ marks (rep pattern r)))) b b) ≤ 2*L^r := by
  rw [mat_of_marks]
  have diag (i : Bool) : prod U (rep pattern r) i i ≤ L^r := by
    have dp : prod U (rep pattern r) i i * v i ≤ act (prod U (rep pattern r)) v i :=
      Finset.single_le_sum (f := fun j => prod U (rep pattern r) i j * v j)
        (fun _ _ => zero_le _) (mem_univ i)
    have bound := dp.trans (iterate U pattern v L h r i)
    change (_ : ℚ) ≤ _
    exact le_of_mul_le_mul_right (show (_ : ℚ) * _ ≤ _ * _ from bound) (show (0 : ℚ) < _ from hv i)
  simpa using Finset.sum_le_sum (s := univ) (fun b _ => diag b)

def gap (g : ℕ) := true :: List.replicate (g-1) false

def wheel65 := gap 6 ++ gap 5

def wheel64 := gap 6 ++ gap 5 ++ gap 6 ++ gap 5 ++ gap 5

theorem length_count (xs : List Bool) (r : ℕ) :
    (rep xs r).length = xs.length*r ∧ (rep xs r).count true = xs.count true*r := by
  induction r with
  | zero => simp [rep]
  | succ r ih => simp [rep, ih.1, ih.2, Nat.mul_succ, Nat.add_comm]

theorem marks_size (xs : List Bool) : (marks xs).card = xs.count true := by
  have count {X : Type} [Fintype X] (f : X → Bool) : (univ.filter (fun i => f i)).card =
      ∑ i, (if f i then 1 else 0 : ℕ) := by simp
  rw [marks, count]
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.length_cons]
    rw [Fin.sum_univ_succ]
    change (if x then 1 else 0) + (∑ i : Fin xs.length, (if xs.get i then 1 else 0 : ℕ)) = _
    rw [ih]; cases x <;> simp [List.count_cons, Nat.add_comm]

theorem wheel_sizes (r : ℕ) :
    (rep wheel65 r).length = 11*r ∧ (marks (rep wheel65 r)).card = 2*r ∧
    (rep wheel64 r).length = 27*r ∧ (marks (rep wheel64 r)).card = 5*r := by
  obtain ⟨a,b⟩ := length_count wheel65 r
  obtain ⟨c,d⟩ := length_count wheel64 r
  rw [marks_size, marks_size]
  exact ⟨a,b,c,d⟩

end WheelProofPeriod
