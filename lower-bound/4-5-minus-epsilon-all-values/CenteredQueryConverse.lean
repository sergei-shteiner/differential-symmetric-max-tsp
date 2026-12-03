import CenteredQueryTours
import OrdinaryWindowContract
import OrdinaryOnLabels
import Mathlib.Tactic.Linarith

/-! Exact converse for a fixed centering parameter. Enumerating seven city
labels contracts an optimum four-edge window under one faithful guess. The
restored window pays the one-edge loss of zero padding at the reduced order.
The exact branch depends only on the fixed centering parameter. -/
namespace CenteredQueryConverse
open PathSplice TourAlgorithm FourFifthsSolver CenteredQueryPadding CenteredQueryTours
  OrdinaryWindowContract

def query (k n : Nat) (w : Weights) := clip (residual w (cappedCenter n (capacity k) w))

/-- Only ordinary scores on actual large-branch queries from symmetric,
nonnegative inputs are assumed. -/
def OnQueriesRatio (p q k : Nat) (oracle : Ordinary) : Prop :=
  ∀ n w, 3 ≤ n → cutoff k ≤ n → (∀ i j, w i j = w j i) → (∀ i j, 0 ≤ w i j) →
    let price := query k n w
    (p:Int)*cycleCost price (exact price (List.range n)).val ≤
      (q:Int)*cycleCost price (oracle (List.range n) price).val

abbrev OnQueries (k : Nat) (oracle : Ordinary) := OnQueriesRatio 4 5 k oracle

/-- Ordinary score comparison at all admissible orders. -/
def OrdinaryRatio (p q : Nat) (oracle : Ordinary) : Prop :=
  ∀ (n : Nat) (w : Weights), 3 ≤ n → (∀ i j, w i j = w j i) → (∀ i j, 0 ≤ w i j) →
    (p:Int)*cycleCost w (exact w (List.range n)).val ≤
      (q:Int)*cycleCost w (oracle (List.range n) w).val

private def guardTour (vs ts : List Nat) : Tour vs :=
  if h : ts.isPerm vs then ⟨ts,List.isPerm_iff.mp h⟩ else ⟨vs,.refl _⟩

private theorem guard_eq {vs ts : List Nat} (h : ts.Perm vs) : (guardTour vs ts).val = ts := by
  simp [guardTour,List.isPerm_iff.mpr h]

/-- At these prices centering is known to return the doubled input, allowing
the executable query constructor to skip the centering computation. -/
def paddedCall (k : Nat) (oracle : Ordinary) (vs : List Nat) (w : Weights) : Tour vs :=
  let d := capacity k
  let price := double (pad d w)
  let t := oracle (List.range ((d+1)*vs.length)) price
  guardTour vs (project d t.val)

private theorem projected_bound (p q k : Nat) (oracle : Ordinary) (ok : OnQueriesRatio p q k oracle)
    (m : Nat) (cut : max 3 (cutoff k) ≤ m) (w : Weights)
    (sym : ∀ i j, w i j=w j i) (nn : ∀ i j,0 ≤ w i j) (t : Tour (List.range m)) :
    (p:Int)*((m:Int)-1)*cycleCost w t.val ≤
      (q:Int)*(m:Int)*cycleCost w (paddedCall k oracle (List.range m) w).val := by
  let d := capacity k
  let N := (d+1)*m
  have large : 3 ≤ m := (Nat.le_max_left ..).trans cut
  have bigger : m ≤ N := by dsimp [N]; rw [Nat.add_mul,Nat.one_mul]; omega
  have hd : d < N := by
    have := Nat.mul_le_mul_left (d+1) (show 1 ≤ m by omega)
    dsimp [N]; omega
  have same := padded_query m d hd w nn
  have sym' (i j : Nat) : pad d w i j = pad d w j i := by
    simp only [pad, and_comm, sym (i/(d+1)) (j/(d+1))]
  have nn' (i j : Nat) : 0 ≤ pad d w i j := by unfold pad; split; exact nn ..; decide
  have hit := ok N (pad d w) (large.trans bigger) ((Nat.le_max_right ..).trans (cut.trans bigger)) sym' nn'
  let out := oracle (List.range N) (double (pad d w))
  change (p:Int)*cycleCost (query k N (pad d w)) _ ≤ (q:Int)*cycleCost (query k N (pad d w)) _ at hit
  have eq : query k N (pad d w) = double (pad d w) := same
  rw [eq] at hit
  obtain ⟨spans,score⟩ := recover_ratio p q m d (by omega) hd w nn out (by
    dsimp only; rw [same]; exact hit)
  have outEq : (paddedCall k oracle (List.range m) w).val = project d out.val := by
    change (guardTour (List.range m) (project d
      (oracle (List.range ((d+1)*(List.range m).length)) (double (pad d w))).val)).val = _
    rw [List.length_range]
    exact guard_eq spans
  rw [outEq]
  exact (Int.mul_le_mul_of_nonneg_left (exact_max w _ t) (mul_nonneg (Int.ofNat_nonneg p) (by omega))).trans score

private def readGuess : List Nat → Option Guess
  | [a,b,c,d,e,l,r] => some ⟨a,b,c,d,e,l,r⟩
  | _ => none

private def attempt (solver : Ordinary) (w : Weights) (vs : List Nat) (g : Guess) :=
  g.restore w (solver (g.labels vs) (g.reduced w)).val

private def inputs (vs : List Nat) := (ExactBranch.words vs 7).filterMap readGuess

private def candidates (solver : Ordinary) (w : Weights) (vs : List Nat) :=
  ((inputs vs).map (attempt solver w vs)).filter (·.isPerm vs)

def guesses (m : Nat) := (ExactBranch.words (List.range m) 7).length

theorem guess_count (m : Nat) : guesses m = m^7 := by
  simp [guesses,ExactBranch.word_count]

theorem attempts_bound (vs : List Nat) : (inputs vs).length ≤ vs.length^7 := by
  calc
    _ ≤ (ExactBranch.words vs 7).length := List.length_filterMap_le ..
    _ = _ := ExactBranch.word_count ..

theorem query_size_bound (k : Nat) (vs : List Nat) (g : Guess) :
    (capacity k+1)*(g.labels vs).length ≤ (capacity k+1)*(vs.length+1) := by
  apply Nat.mul_le_mul_left
  unfold Guess.labels
  simpa only [List.length_cons] using Nat.succ_le_succ (List.length_filter_le _ vs)

private def run (solver : Ordinary) (vs : List Nat) (w : Weights) : Tour vs :=
  let cs := candidates solver w vs
  let out := best (cycleCost w) vs cs
  ⟨out,by
    have mem := (best_spec (cycleCost w) vs cs).1
    rcases List.mem_cons.mp mem with h|h
    · change (best (cycleCost w) vs cs).Perm vs; rw [h]
    · exact List.isPerm_iff.mp (List.mem_filter.mp h).2⟩

/-- All orders below this parameter-dependent threshold are finite exceptions.
All larger orders enumerate at most m^7 padded oracle calls. -/
def fromQueries (k : Nat) (oracle : Ordinary) (vs : List Nat) (w : Weights) : Tour vs :=
  if vs.length < max 7 (max 3 (cutoff k) + 4)
  then exact w vs else run (OrdinaryOnLabels.onLabels (paddedCall k oracle)) vs w

private theorem pay (p q : Nat) (threshold : 5*p ≤ 4*q)
    (N J H S A T : Int) (more : 0 < J) (size : N=J+4) (sp : 0 ≤ S)
    (heavy : 4*H ≤ N*S) (ratio : (p:Int)*(J-1)*(H-S) ≤ (q:Int)*J*A) (paid : S+A ≤ T) :
    (p:Int)*H ≤ (q:Int)*T := by
  apply Int.le_of_mul_le_mul_left (a := J) (h := more)
  rw [size] at heavy
  have keep := mul_le_mul_of_nonneg_left paid (mul_nonneg (Int.ofNat_nonneg q) more.le)
  have saving := mul_le_mul_of_nonneg_left heavy (Int.ofNat_nonneg p)
  have extra := mul_nonneg (show 0 ≤ 4*(q:Int)-5*(p:Int) by omega) (mul_nonneg more.le sp)
  nlinarith only [saving,ratio,keep,extra]

/-- Every fixed p/q at most 4/5 passes from this one query family to general
ordinary symmetric Max-TSP at the identical ratio. -/
theorem fromQueries_ratio (p q k : Nat) (threshold : 5*p ≤ 4*q)
    (oracle : Ordinary) (ok : OnQueriesRatio p q k oracle) :
    OrdinaryRatio p q (fromQueries k oracle) := by
  intro m w hm sym nn
  let vs := List.range m
  let K := max 3 (cutoff k)
  by_cases small : m < max 7 (K+4)
  · have nonneg := cycle_mono (fun _ _ => 0) w nn (exact w vs).val
    have zero (xs : List Nat) : cycleCost (fun _ _ => 0) xs=0 := by
      have aux (i j : Nat) (ys : List Nat) : walk (fun _ _ => 0) i ys j=0 := by
        induction ys generalizing i with
        | nil => rfl
        | cons a ys ih => simpa [walk] using ih a
      cases xs with
      | nil => rfl
      | cons a xs => exact aux ..
    rw [zero] at nonneg
    change (p:Int)*cycleCost w (exact w vs).val ≤ (q:Int)*cycleCost w (fromQueries k oracle vs w).val
    rw [fromQueries,if_pos (show vs.length < _ by simpa [vs,K] using small)]
    exact Int.mul_le_mul_of_nonneg_right (by omega) nonneg
  · have bound : max 7 (K+4) ≤ m := Nat.le_of_not_gt small
    have lg : 7 ≤ m := (Nat.le_max_left ..).trans bound
    have bigger : K+4 ≤ m := (Nat.le_max_right ..).trans bound
    obtain ⟨g,⟨good⟩⟩ := witness w sym vs (List.nodup_range m) (by simpa [vs] using lg)
    let solver := OrdinaryOnLabels.onLabels (paddedCall k oracle)
    let cs := g.labels vs
    let smallw := g.reduced w
    let t := solver cs smallw
    have shortlen : cs.length + 4 = m := by
      have a := good.perm.length_eq
      have b := good.active.length_eq
      simp only [Guess.block,List.length_append,List.length_cons,List.length_nil,vs,List.length_range] at a b
      change (g.labels (List.range m)).length+4=m; omega
    let comp : Tour cs := ⟨g.a :: good.outside,good.active⟩
    have csnd := good.active.nodup good.disjoint
    have gain := OrdinaryOnLabels.transfer (paddedCall k oracle) cs csnd smallw comp
      ((p:Int)*((cs.length:Int)-1)) ((q:Int)*(cs.length:Int)) (fun s =>
        projected_bound p q k oracle ok cs.length (by omega) (OrdinaryOnLabels.costs smallw cs)
          (fun i j => OrdinaryParity.contracted_sym w sym ..)
          (fun i j => OrdinaryParity.contracted_nn w nn ..) s)
    have restored := restore_spec w sym nn g good.outside t.val
      (t.property.trans good.active.symm) good.disjoint good.size
    let candidate := attempt solver w vs g
    have valid : candidate.Perm vs := restored.1.trans good.perm
    have gm : g ∈ (ExactBranch.words vs 7).filterMap readGuess :=
      List.mem_filterMap.mpr ⟨[g.a,g.b,g.c,g.d,g.e,g.left,g.right],
        (ExactBranch.covers vs _ good.present),by cases g; rfl⟩
    have member : candidate ∈ candidates solver w vs :=
      List.mem_filter.mpr ⟨List.mem_map.mpr ⟨g,gm,rfl⟩,List.isPerm_iff.mpr valid⟩
    have bestScore := (best_spec (cycleCost w) vs (candidates solver w vs)).2 candidate
      (List.mem_cons_of_mem _ member)
    change cycleCost w candidate ≤ cycleCost w (run solver vs w).val at bestScore
    have identity := good.preserved
    change cycleCost w (exact w vs).val = g.insideBill w + cycleCost smallw comp.val at identity
    have diff : cycleCost w (exact w vs).val - g.insideBill w = cycleCost smallw comp.val := by omega
    have window := good.heavy
    rw [show vs.length=m from List.length_range _] at window
    have sp : 0 ≤ g.insideBill w := add_nonneg (add_nonneg (add_nonneg (nn ..) (nn ..)) (nn ..)) (nn ..)
    have payAll := pay p q threshold (m:Int) (cs.length:Int) (cycleCost w (exact w vs).val) (g.insideBill w)
      (cycleCost smallw t.val) (cycleCost w (run solver vs w).val)
      (by dsimp [K] at bigger; omega) (by omega) sp window (by rw [diff]; exact gain)
      (restored.2.trans bestScore)
    change (p:Int)*cycleCost w (exact w vs).val ≤ (q:Int)*cycleCost w (fromQueries k oracle vs w).val
    rw [fromQueries,if_neg (show ¬vs.length < _ by simpa [vs,K] using small)]
    exact payAll

/-- The uniform query score used by the below-endpoint differential transfer
also yields that ordinary score on general inputs, even when the uniform
hypothesis is restricted to nonnegative source instances. -/
theorem below_endpoint_converse (a b : Nat) (strict : 5*a < 4*b) (oracle : Ordinary)
    (ok : OnQueriesRatio (10*a+1) (10*b) (2*b) oracle) :
    OrdinaryRatio (10*a+1) (10*b) (fromQueries (2*b) oracle) :=
  fromQueries_ratio _ _ _ (by omega) oracle ok

theorem fromQueries_correct (k : Nat) (oracle : Ordinary) (ok : OnQueries k oracle) :
    OrdinaryGuarantee (fromQueries k oracle) :=
  fromQueries_ratio 4 5 k (by decide) oracle ok

/-- Conversely any ordinary guarantee applies to these clipped matrices. -/
theorem ordinary_on_queries_ratio (p q k : Nat) (oracle : Ordinary) (ho : OrdinaryRatio p q oracle) :
    OnQueriesRatio p q k oracle := by
  intro n w size _ sym _
  apply ho n _ size
  · intro i j
    apply congrArg (max 0)
    simp only [residual,DifferentialTSP.shifted,double,sym i j]
    omega
  · intro i j; exact Int.le_max_left ..

theorem ordinary_on_queries (k : Nat) (oracle : Ordinary) (ho : OrdinaryGuarantee oracle) :
    OnQueries k oracle :=
  ordinary_on_queries_ratio 4 5 k oracle ho

end CenteredQueryConverse
#print axioms CenteredQueryConverse.guess_count
#print axioms CenteredQueryConverse.fromQueries_ratio
#print axioms CenteredQueryConverse.below_endpoint_converse
#print axioms CenteredQueryConverse.fromQueries_correct
#print axioms CenteredQueryConverse.attempts_bound
#print axioms CenteredQueryConverse.query_size_bound
#print axioms CenteredQueryConverse.ordinary_on_queries_ratio
#print axioms CenteredQueryConverse.ordinary_on_queries
