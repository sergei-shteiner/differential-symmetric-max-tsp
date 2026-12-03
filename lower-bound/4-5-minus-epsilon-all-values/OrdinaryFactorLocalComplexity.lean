import OrdinaryFactorLocalSolver
import OrdinaryFactorLocalInput

/-! Complete word-operation bound for the streamed rounded-price local search,
including the sorted-pair-free dense input scan. Weight lookup is one indexed
read of the given price table. Bit magnitudes are recorded separately. -/

namespace OrdinaryFactorLocalComplexity
open OrdinaryFactorLocalSolver OrdinaryFactorLocalWork OrdinaryFactorLocalInput
open OrdinaryFactorLocalSearch OrdinaryFactorLocalEnumeration OrdinaryInitialOptimization OrdinaryDual
open private listSum from OrdinaryInitialOptimizationFactor
open scoped BigOperators
variable {n : Nat}

def wrap {α : Type} : List α → Counted (List (Option α))
  | [] => ([],1)
  | e::es =>
    let t := wrap es
    (some e::t.1,t.2+5)

private theorem wrap_spec {α : Type} (es : List α) :
    wrap es = (es.map some,5*es.length+1) := by
  induction es with
  | nil => simp [wrap]
  | cons e es ih =>
    simp only [wrap,ih,List.map_cons,List.length_cons]
    congr 1

/-- Input prices give each undirected edge one finite-table entry. -/
def solve (q cap : Nat) (w : EdgeId n → Nat) : Counted (State n) :=
  let ids := alphabet n
  let choices := wrap ids.1
  let fuel := tally w 5 ids.1
  let out := OrdinaryFactorLocalSolver.run q cap w ids.1 (none::choices.1) fuel.1 ([],0)
  (out.1,ids.2+choices.2+fuel.2+out.2+6)

/-- For fixed q and W polynomial in n, this expression is a polynomial
in n. Successive local searches may use completely different price tables. -/
def wordBudget (n q W : Nat) :=
  n*(12*n+8)+6*n+14+10*n^2 + n^2*W*(trialBudget n (n^2) q+5)

private theorem mono_trial {m m' : Nat} (h : m≤m') (q n : Nat) :
    trialBudget n m q ≤ trialBudget n m' q := by
  unfold trialBudget candidateBudget
  gcongr

theorem solve_spec (q cap : Nat) (w : EdgeId n → Nat) (W : Nat) (bound : ∀e, w e≤W) :
    let out := solve q cap w
    Admissible cap w out.1 ∧ LocallyOptimal q cap w out.1.1.toFinset ∧ out.2≤wordBudget n q W := by
  let ids := (alphabet n).1
  obtain ⟨unique,all,sz,setup⟩ := alphabet_spec n
  have eq : ids.toFinset = Finset.univ := by ext e; simp [ids,all]
  have F : (ids.map w).sum = profit w Finset.univ := by
    simpa only [profit, ←eq] using listSum ids w unique
  have empty : Admissible cap w (([],0) : State n) := by simp [Admissible,Partial,profit]
  have result := OrdinaryFactorLocalSolver.run_spec q cap w ids unique all
    (ids.map w).sum ([],0) empty (by simp) (by simp [F])
  have t := tally_magnitude w 5 W bound ids
  simp only [tally_spec] at t
  change ids.length≤n^2 at sz
  have upper := Nat.mul_le_mul_right W sz
  have loops := Nat.mul_le_mul (t.trans upper) (Nat.add_le_add_right (mono_trial sz q n) 5)
  simp only [solve,wrap_spec,tally_spec]
  refine ⟨result.1,result.2.1,?_⟩
  have work := result.2.2
  change _ ≤ (ids.map w).sum * (trialBudget n ids.length q+5)+1 at work
  change (alphabet n).2+(5*ids.length+1)+(5*ids.length+1)+
    (OrdinaryFactorLocalSolver.run q cap w ids (options ids) (ids.map w).sum ([],0)).2 + 6 ≤ _
  unfold wordBudget
  omega

/-- Score summation on every filtered candidate costs at most mW in
magnitude, and degree checks only sum zeros and ones from each endpoint.
The same limits apply to all suffixes encountered by the recursive scanner. -/
theorem sum_bounds (w : EdgeId n → Nat) (W : Nat) (bound : ∀e, w e≤W)
    (xs : List (EdgeId n)) (small : xs.length≤n^2) (v : Fin n) :
    (tally w 5 xs).1 ≤ n^2*W ∧ (tally (degreeAt (complete n) v) 12 xs).1 ≤ 2*n^2 := by
  have degree (e : EdgeId n) : degreeAt (complete n) v e ≤ 2 := by
    simp only [degreeAt]; split <;> split <;> decide
  exact ⟨(tally_magnitude w _ W bound xs).trans (Nat.mul_le_mul_right W small),
    (tally_magnitude _ _ 2 degree xs).trans ((Nat.mul_le_mul_right 2 small).trans_eq (Nat.mul_comm ..))⟩


private theorem total_weight (w : EdgeId n → Nat) (e : EdgeId n) :
    w e ≤ profit w Finset.univ :=
  Finset.single_le_sum (fun i (_ : i∈(Finset.univ : Finset (EdgeId n))) => Nat.zero_le (w i))
    (Finset.mem_univ e)

/-- Reuse the duplicate-free list directly as the Finset carrier. The
proof is erased; packaging the selected set needs no duplicate scan. -/
def selected (q cap : Nat) (w : EdgeId n → Nat) : EdgeSet n :=
  let xs := (solve q cap w).1.1
  ⟨xs,by
    have h := (solve_spec q cap w (profit w Finset.univ) (total_weight w)).1.1
    exact h⟩

theorem selected_eq (q cap : Nat) (w : EdgeId n → Nat) :
    selected q cap w = (solve q cap w).1.1.toFinset := by
  ext e
  simp [selected]

theorem selected_spec (q cap : Nat) (w : EdgeId n → Nat) :
    Partial cap (selected q cap w) ∧ LocallyOptimal q cap w (selected q cap w) := by
  rw [selected_eq]
  have h := solve_spec q cap w (profit w Finset.univ) (total_weight w)
  exact ⟨h.1.2.1,h.2.1⟩

/-- A word can hold any input label, counter, score, or degree sum.
The additional address space accommodates the input cells and a fresh
cell for every charged word operation, even without memory reuse. -/
def magnitude (n q cap W : Nat) :=
  wordBudget n q W + n^2*W + 3*n^2 + n + q + cap + W + 32

def width (n q cap W : Nat) := (magnitude n q cap W).log2+1

private theorem fits {n q cap W z : Nat} (h : z ≤ magnitude n q cap W) :
    z < 2^width n q cap W := h.trans_lt Nat.lt_log2_self

/-- A logarithmic-cost word-RAM may charge a full word-width for each
branch, indexed access, allocation, comparison, and addition. No
multiplication of input prices occurs in the local-search program. -/
theorem word_and_bit_bounds (q cap : Nat) (w : EdgeId n → Nat) (W : Nat)
    (bound : ∀e, w e≤W) (es : List (EdgeId n)) (small : es.length≤n^2) (v : Fin n) :
    let b := width n q cap W
    let out := solve q cap w
    out.2*b ≤ wordBudget n q W*b ∧
    n^2+out.2 < 2^b ∧
    (tally w 5 es).1 < 2^b ∧ (tally (degreeAt (complete n) v) 12 es).1 < 2^b ∧
    n<2^b ∧ cap<2^b ∧ q+1<2^b ∧ W<2^b := by
  have work := (solve_spec q cap w W bound).2.2
  obtain ⟨price,degrees⟩ := sum_bounds w W bound es small v
  refine ⟨Nat.mul_le_mul_right _ work, fits ?_, fits ?_, fits ?_, fits ?_, fits ?_, fits ?_, fits ?_⟩ <;>
    unfold magnitude <;> omega

end OrdinaryFactorLocalComplexity
#print axioms OrdinaryFactorLocalComplexity.solve_spec
#print axioms OrdinaryFactorLocalComplexity.sum_bounds
#print axioms OrdinaryFactorLocalComplexity.selected_spec
#print axioms OrdinaryFactorLocalComplexity.word_and_bit_bounds
