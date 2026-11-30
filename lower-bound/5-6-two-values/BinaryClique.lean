import Std

namespace BinaryClique

/-- Covering both oriented low edges forces both copies of the neighbour
    when neither copy of the first vertex belongs to the cover. -/
theorem neighbour_of_uncovered (uL uR vL vR : Bool)
    (u : uL = false ∧ uR = false)
    (forward : uL = true ∨ vR = true) (backward : vL = true ∨ uR = true) :
    vL = true ∧ vR = true := by
  simp_all

/-- The matching deficiency from a minimum double-cover vertex cover. -/
theorem deficiency (n cover a b c deficit : Nat)
    (classes : n = a+b+c) (size : cover = 2*a+b) (matchSize : n = cover+deficit) :
    c = a+deficit := by omega

private theorem sum_zeros (xs : List Nat) (zero : ∀ t ∈ xs, t = 0) : xs.sum = 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have head := zero x (by simp)
    have tail := ih (fun t ht => zero t (by simp [ht]))
    simp [head, tail]

/-- Each component contributes at most two free slots. If distinct
    components may never both contribute, at most two slots remain. -/
theorem terminal_slots (counts : List Nat) (bounded : ∀ t ∈ counts, t ≤ 2)
    (terminal : counts.Pairwise (fun i j => i = 0 ∨ j = 0)) : counts.sum ≤ 2 := by
  induction counts with
  | nil => simp
  | cons p ps ih =>
    obtain ⟨cross, rest⟩ := List.pairwise_cons.mp terminal
    have tail := ih (fun x hx => bounded x (by simp [hx])) rest
    have hp := bounded p (by simp)
    by_cases h : p = 0
    · simpa [h] using tail
    · have zero : ∀ t ∈ ps, t = 0 := fun t ht => (cross t ht).resolve_left h
      have emptySum : ps.sum = 0 := sum_zeros ps zero
      simpa [emptySum] using hp

/-- x high S--S edges and y high S--C edges contribute 2x+y units
    in the residual objective. Every S--S merge contributes another unit. -/
theorem forest_bonus (A c s x y merges : Int)
    (slots : 2*s-2*x-y ≤ 2*merges+2)
    (score : c-s+2*x+y+merges ≤ A) : 2*c+2*x+y-2 ≤ 2*A := by omega

theorem optimum_comparison (M c x y z : Int)
    (highCount : M = x+y+z) (crossSlots : y ≤ 2*c-2*z) :
    2*(M-c) ≤ 2*x+y := by omega

/-- On the shortened cycle each surviving exceptional vertex has a high
    incidence. Removing z zero-incidence vertices therefore leaves at
    least s-a-q' clean gaps. -/
theorem clean_count (s a z q' f touch : Nat)
    (partition : s-z = q'+f+touch) (bad : touch ≤ a-z) (removed : z ≤ a) :
    s ≤ a+q'+f := by omega

/-- Insert one universal city in each available clean gap, paying the
    remaining cities into the same run. -/
theorem insert_nonempty (n s a c q q' f A : Int)
    (size : n=s+c) (kept : q ≤ q') (clean : s ≤ a+q'+f)
    (physical : q'+c+min c f-1 ≤ A) :
    min (q+2*c-1) (n-a-1) ≤ A := by
  omega

theorem insert_empty (n s a c q' A : Int)
    (size : n=s+c) (noneClean : s ≤ a+q') (physical : q'+c-3 ≤ A) :
    n-a-3 ≤ A := by omega

/-- Every residual case from the two concrete tour constructions, using
    G2 and g2 for twice the auxiliary optimum and twice the returned
    auxiliary score. The fixed prepays are 20 half-units and 7 core edges. -/
theorem endpoint (A M m a c G2 g2 Q q : Int)
    (rangeLarge : 6 ≤ M-m) (minBound : m+a ≤ c+2) (twiceClique : m ≤ 2*c+1)
    (auxUpper : 2*(M-c) ≤ G2) (auxPaid : 4*G2+min 20 G2 ≤ 5*g2)
    (first : 2*c+g2-2 ≤ 2*A)
    (coreUpper : M ≤ Q+2*c) (corePaid : 6*Q+min 7 Q ≤ 7*q)
    (second : min (q+2*c-1) (M-a-3) ≤ A) :
    5*M+m ≤ 6*A := by
  by_cases compact : G2 < 20
  · have eq : min 20 G2 = G2 := by omega
    rw [eq] at auxPaid
    omega
  · have eq : min 20 G2 = 20 := by omega
    rw [eq] at auxPaid
    by_cases exceptional : M-a-3 ≤ A
    · omega
    · have order : q+2*c-1 ≤ A := by omega
      by_cases small : Q < 7
      · have key : min 7 Q = Q := by omega
        rw [key] at corePaid
        omega
      · have key : min 7 Q = 7 := by omega
        rw [key] at corePaid
        omega

/-- The small-core construction directly meets the second alternative. -/
theorem small_core (A M m a c G2 g2 : Int)
    (rangeLarge : 6 ≤ M-m) (minBound : m+a ≤ c+2)
    (auxUpper : 2*(M-c) ≤ G2) (auxPaid : 4*G2+min 20 G2 ≤ 5*g2)
    (first : 2*c+g2-2 ≤ 2*A) (second : M-a-3 ≤ A) :
    5*M+m ≤ 6*A := by
  by_cases h : G2 < 20
  · have eq : min 20 G2 = G2 := by omega
    rw [eq] at auxPaid
    omega
  · have eq : min 20 G2 = 20 := by omega
    rw [eq] at auxPaid
    omega

/-- Red paths have two B ends, blue paths have no B ends. Mixed
    paths consume one of each and cancel from the feasibility test. -/
theorem enough_blue (red mixed blue freeC freeB : Nat)
    (bcount : freeB = 2*red+mixed) (outside : freeC ≤ 2*blue+mixed)
    (enough : freeB ≤ freeC) : red ≤ blue := by omega

/-- Nine-tenths on the majority-clique subclass. The larger core radius
    only enters through the earlier guaranteed cap on the true minimum. -/
theorem majority_endpoint (A M m n a G2 g2 : Int)
    (large : 10 ≤ M-m) (order : M ≤ n) (minimum : 2*a ≤ n-m+2)
    (compared : 2*(M-(n-a)) ≤ G2) (paid : 4*G2+min 12 G2 ≤ 5*g2)
    (tour : 2*(n-a)+g2-2 ≤ 2*A) : 9*M+m ≤ 10*A := by
  by_cases small : G2 < 12
  · have eq : min 12 G2 = G2 := by omega
    rw [eq] at paid
    omega
  · have eq : min 12 G2 = 12 := by omega
    rw [eq] at paid
    omega

end BinaryClique

#print axioms BinaryClique.neighbour_of_uncovered
#print axioms BinaryClique.terminal_slots
#print axioms BinaryClique.clean_count
#print axioms BinaryClique.endpoint
#print axioms BinaryClique.small_core
#print axioms BinaryClique.enough_blue
#print axioms BinaryClique.majority_endpoint
