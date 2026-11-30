import weighted_transfer

/-! Turn a finite total-variation source promise into the weighted parity
moment used in the tour proof. Histograms are integer multiplicities. -/
namespace WeightedSourceMoments
open HybridRounding WeightedParityTransfer

abbrev words := List.range 32768

def popSides (s : Nat) : Nat :=
  ParityGraph.sizes[s &&& ParityGraph.full]! + ParityGraph.sizes[s >>> 15]!

def pins (w : Nat) : Nat := popSides (ParityGraph.table.getD (ParityGraph.oddSet w) 0)
def odd (w : Nat) : Nat := popSides (ParityGraph.oddSet w)

theorem pin_total : count pins words = 312144 := by native_decide
theorem odd_total : count odd words = 491520 := by native_decide
theorem caps : words.all (fun w => decide (pins w ≤ 15 ∧ odd w ≤ 30)) = true := by native_decide

/-- For L equally likely words, m samples and n_x occurrences of x, the sum
of (m - L n_x)_+ is L*m times total variation, assuming sum n_x=m. Only the
lower-deviation budget is needed, so the estimate holds for any input counts. -/
theorem finite_deviation (alphabet : List W) (occ value : W → Nat) (m L K : Nat)
    (bounded : ∀ x ∈ alphabet, value x ≤ K) :
    m*count value alphabet ≤ L*count (fun x => occ x * value x) alphabet +
      K*count (fun x => m - L*occ x) alphabet := by
  induction alphabet with
  | nil => simp [count]
  | cons x xs ih =>
    have h := ih (fun y hy => bounded y (List.mem_cons_of_mem _ hy))
    have room : m ≤ L*occ x + (m-L*occ x) := by omega
    have one := Nat.mul_le_mul_right (value x) room
    have cap := Nat.mul_le_mul_left (m-L*occ x) (bounded x (by simp))
    rw [Nat.add_mul, Nat.mul_assoc L] at one
    rw [Nat.mul_comm (m-L*occ x) K] at cap
    change m*(value x + count value xs) ≤
      L*((occ x * value x) + count (fun t => occ t * value t) xs) +
      K*((m-L*occ x) + count (fun t => m - L*occ t) xs)
    rw [Nat.mul_add m, Nat.mul_add L, Nat.mul_add K]
    omega

/-- The first argument is a histogram of signed simplex words in the NO
source. If its lower-deviation budget E is small, both moments hold on the
same assignment. P and O are the two actual empirical sums. -/
theorem transfer (a b m E : Nat) (occ : Nat → Nat)
    (variation : count (fun w => m - 32768*occ w) words ≤ E) :
    (19509*(a+b)+11211*b)*m ≤
      2048*(a*count (fun w => occ w*pins w) words + b*count (fun w => occ w*odd w) words) +
      (a*(15*E)+b*(30*E)) := by
  have bounded : ∀ x ∈ words, pins x ≤ 15 ∧ odd x ≤ 30 := by
    intro x hx
    exact of_decide_eq_true ((List.all_eq_true.mp caps) x hx)
  have p := finite_deviation words occ pins m 32768 15 (fun x hx => (bounded x hx).1)
  have o := finite_deviation words occ odd m 32768 30 (fun x hx => (bounded x hx).2)
  rw [pin_total, Nat.mul_comm m] at p
  rw [odd_total, Nat.mul_comm m] at o
  apply combine_source a b m _ _ (15*E) (30*E)
  · omega
  · omega

end WeightedSourceMoments
