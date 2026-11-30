import assignment_center
import seven_ninths

namespace FiniteGuarantee
open DifferentialTSP AssignmentCenter

private theorem shorten {k t d B : Int} (ht : 0 ≤ t) (hkt : t ≤ k)
    (hB : 0 ≤ B) (h : k*d ≤ B) : t*d ≤ B := by
  by_cases hd : 0 ≤ d
  · exact Int.le_trans (Int.mul_le_mul_of_nonneg_right hkt hd) h
  · have hn : d ≤ 0 := by omega
    have := Int.mul_le_mul_of_nonneg_left hn ht
    simpa using (Int.le_trans (by simpa using this : t*d ≤ 0) hB)

/-- n is the actual city count, Q is the returned triangle-free matching
    weight, S the completed cover weight, and T the joined-tour weight.
    All scores including the mean may be jointly scaled to integers. -/
theorem finite77 {n M m mu Q S T A : Int}
    (large : 10000 ≤ n) (lo : 0 ≤ m) (ordered : m ≤ M) (avg : mu ≤ M)
    (mean : (n-1)*(2*m-mu) ≤ 2*m)
    (ptas : 399*M ≤ 400*Q)
    (complete : (n-3)*(Q-S) ≤ Q)
    (patching : (n+12)*(3*S+mu-4*T) ≤ 123*M)
    (ordinary : 4*M ≤ 5*A) (other : T ≤ A) :
    77*M+23*m ≤ 100*A := by
  have pos : 0 ≤ M := by omega
  have posQ : 0 ≤ Q := by omega
  have hmean : 2000*(2*m-mu) ≤ 2*m := shorten (by decide) (by omega) (by omega) mean
  have hcover : 1000*(Q-S) ≤ Q := shorten (by decide) (by omega) posQ complete
  have hjoin : 10000*(3*S+mu-4*T) ≤ 123*M := shorten (by decide) (by omega) (by omega) patching
  have s : 10000*S ≥ 9965*M := by omega
  have msmall : 5*m ≤ 3*M := by omega
  have branch : 40000*A ≥ 29760*M+20000*m := by omega
  omega

/-- Cofinal sequence of target ratios 7/9 - 1/k. The matching PTAS uses
    error 1/(2k), and it is enough that n ≥ 1000k+3. In the conclusion the
    actual differential interval is used, including when it is zero. -/
theorem cofinal {k n M m mu Q S T A : Int}
    (precision : 2 ≤ k) (large : 1000*k+3 ≤ n)
    (lo : 0 ≤ m) (ordered : m ≤ M) (avg : mu ≤ M)
    (mean : (n-1)*(2*m-mu) ≤ 2*m)
    (ptas : (2*k)*(M-Q) ≤ M)
    (complete : (n-3)*(Q-S) ≤ Q)
    (patching : (n+12)*(3*S+mu-4*T) ≤ 123*M)
    (ordinary : 4*M ≤ 5*A) (other : T ≤ A) :
    (7*k-9)*(M-m) ≤ 9*k*(A-m) := by
  have kp : 0 ≤ k := by omega
  have mp : 0 ≤ M := by omega
  let q := if Q ≤ M then Q else M
  have qm : q ≤ M := by dsimp [q]; split <;> omega
  have qq : q ≤ Q := by dsimp [q]; split <;> omega
  have pt : (2*k)*(M-q) ≤ M := by
    by_cases h : Q ≤ M
    · simpa [q, h] using ptas
    · simp [q, h, mp]
  have np : 1 ≤ n-3 := by omega
  have diff : Q-q ≤ (n-3)*(Q-q) := by
    simpa using Int.mul_le_mul_of_nonneg_right np (by omega : 0 ≤ Q-q)
  have complete' : (n-3)*(q-S) ≤ M := by
    simp only [Int.mul_sub] at complete diff ⊢
    omega
  have c : (1000*k)*(q-S) ≤ M := shorten (by omega) (by omega) mp complete'
  have j : (1000*k)*(3*S+mu-4*T) ≤ 123*M := shorten (by omega) (by omega) (by omega) patching
  have b : (1000*k)*(2*m-mu) ≤ 2*m := shorten (by omega) (by omega) (by omega) mean
  have spread₀ : 6*(2*m-mu) ≤ 2*m := shorten (by decide) (by omega) (by omega) mean
  have spread : 10*m ≤ 6*M := by omega
  have ka := Int.mul_le_mul_of_nonneg_left ordinary kp
  have kt := Int.mul_le_mul_of_nonneg_left other kp
  simp only [Int.mul_assoc, Int.mul_sub, Int.sub_mul, Int.mul_add,
    Int.mul_left_comm k 2, Int.mul_left_comm k 3, Int.mul_left_comm k 4,
    Int.mul_left_comm k 5] at pt c j b ka kt ⊢
  omega

variable {V : Type}

def better (score : V → Int) (first second : V) : V :=
  if score first ≥ score second then first else second

theorem best_value (score : V → Int) (a b : V) :
    score a ≤ score (better score a b) ∧ score b ≤ score (better score a b) := by
  simp only [better]; split <;> omega

/-- A route-level assembly. lo and hi may be any two tours obeying the
    graph estimates; in particular they may be the true extremal tours.
    The conclusion concerns the selected route in the input weights.
    The remaining graph and algorithm estimates are explicit arguments. -/
theorem large_tour77 (w : V → V → Int) (u v : V → Int) (depot : V)
    {stops : List V} (lo hi a t : Tour stops) (mu Q S : Int)
    (large : 10000 ≤ (stops.length : Int)+1) :
    let score := tourCost (residual w u v) depot (stops := stops)
    0 ≤ score lo → score lo ≤ score hi → mu ≤ score hi →
    (stops.length : Int)*(2*score lo-mu) ≤ 2*score lo →
    399*score hi ≤ 400*Q →
    ((stops.length : Int)-2)*(Q-S) ≤ Q →
    ((stops.length : Int)+13)*(3*S+mu-4*score t) ≤ 123*score hi →
    4*score hi ≤ 5*score a →
    77*tourCost w depot hi + 23*tourCost w depot lo ≤
      100*tourCost w depot (better score a t) := by
  intro score nonneg ordered avg mean ptas complete patching ordinary
  apply restore77 w u v depot
  change 77*score hi + 23*score lo ≤ 100*score (better score a t)
  obtain ⟨first, second⟩ := best_value score a t
  apply finite77 (n := (stops.length : Int)+1) (mu := mu) (Q := Q) (S := S)
    (T := score t) large nonneg ordered avg
  · simpa using mean
  · exact ptas
  · rwa [show (stops.length : Int)+1-3 = (stops.length : Int)-2 by omega]
  · simpa only [Int.add_assoc, show (1:Int)+12 = 13 by decide] using patching
  · omega
  · exact second

end FiniteGuarantee
