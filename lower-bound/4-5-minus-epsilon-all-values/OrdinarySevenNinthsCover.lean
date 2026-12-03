import OrdinaryKiteFree
import Mathlib.Tactic.Linarith

/-! The maximum-cover step of Paluch, Mucha and Mądry. The square gadget
below implements the one-sided estimate of their Lemma 1 with a different
set of eight matching weights. The auxiliary vertices each have demand one.
Once the two exterior ports have been fixed, the two complementary ports
must be matched bijectively to the auxiliary vertices. -/
namespace OrdinarySevenNinthsCover
open OrdinaryKiteFree TourAlgorithm PathSplice OrdinaryColors

/-- All six choices of two exterior ports on the square A-B-C-D-A. -/
inductive Ports | ab | ac | ad | bc | bd | cd deriving DecidableEq, Repr
inductive Vertex | a | b | c | d deriving DecidableEq, Repr

def Ports.ends : Ports → Vertex × Vertex
  | .ab => (.a,.b) | .ac => (.a,.c) | .ad => (.a,.d)
  | .bc => (.b,.c) | .bd => (.b,.d) | .cd => (.c,.d)

def Ports.other : Ports → Ports
  | .ab => .cd | .ac => .bd | .ad => .bc
  | .bc => .ad | .bd => .ac | .cd => .ab

structure Square where
  ab : ℚ
  bc : ℚ
  cd : ℚ
  da : ℚ
  ac : ℚ
  bd : ℚ

namespace Square
def odd (s : Square) := s.ab + s.cd
def even (s : Square) := s.bc + s.da
def rim (s : Square) := s.odd + s.even
def low (s : Square) := min s.odd s.even
def high (s : Square) := max s.odd s.even
def gap (s : Square) := (s.high - s.low)/2

/-- Maximality of the cover implies both inequalities by independently
replacing the square by one of the other two tours on its four cities. -/
def locallyOptimal (s : Square) := s.ac+s.bd ≤ s.low

/-- The non-strict version also includes boundary cases with a cheap cut. -/
def heavy (s : Square) := 2*s.rim ≤ 9*s.ab ∧ 2*s.rim ≤ 9*s.bc ∧
  2*s.rim ≤ 9*s.cd ∧ 2*s.rim ≤ 9*s.da

/-- An adjacent fragment removes one edge. An opposite-port fragment uses
the chord between the other two vertices and removes two alternating rim edges.
The flag chooses which of the two three-edge paths to use. -/
def fragment (s : Square) (p : Ports) (first : Bool) : ℚ :=
  match p with
  | .ab => -s.ab | .ad => -s.da | .bc => -s.bc | .cd => -s.cd
  | .ac => s.bd - (if first then s.odd else s.even)
  | .bd => s.ac - (if first then s.odd else s.even)

def openFragment (s : Square) := decide (s.odd ≤ s.even)

def value (s : Square) : Ports → ℚ
  | .ab => -s.ab | .ad => -s.da | .bc => -s.bc | .cd => -s.cd
  | .ac => s.bd-s.low | .bd => s.ac-s.low

theorem fragment_optimal (s : Square) (p : Ports) (first : Bool) :
    s.fragment p first ≤ s.value p ∧ s.fragment p s.openFragment = s.value p := by
  rcases le_total s.odd s.even with h|h
  · cases p <;> cases first <;> simp [fragment,value,openFragment,low,h,min_eq_left h] <;> linarith
  · by_cases eq : s.odd = s.even
    · cases p <;> cases first <;> simp [fragment,value,openFragment,low,eq]
    · have lt := lt_of_le_of_ne h (Ne.symm eq)
      cases p <;> cases first <;> simp [fragment,value,openFragment,low,not_le.mpr lt,min_eq_right h,h] <;> linarith

theorem gap_bound (s : Square) (bad : s.heavy) :
    0 ≤ s.gap ∧ 18*s.gap ≤ s.rim := by
  obtain ⟨a,b,c,d⟩ := bad
  dsimp only [rim,odd,even] at a b c d
  rcases le_total s.odd s.even with h|h
  · simp only [gap,low,high,max_eq_right h,min_eq_left h,rim]
    dsimp only [odd,even] at h ⊢
    constructor <;> linarith
  · simp only [gap,low,high,max_eq_left h,min_eq_right h,rim]
    dsimp only [odd,even] at h ⊢
    constructor <;> linarith

/-- Subtract a port-dependent quantity between zero and half the difference
of the alternating rim sums. Both complementary adjacent-pair totals become
minus the larger alternating rim sum. -/
def adjusted (s : Square) (p : Ports) := s.value p -
  match p with
  | .ab | .cd => (s.high-s.odd)/2
  | .ad | .bc => (s.high-s.even)/2
  | .ac | .bd => s.gap

private theorem adjusted_bounds (s : Square) (p : Ports) :
    s.value p-s.gap ≤ s.adjusted p ∧ s.adjusted p ≤ s.value p := by
  rcases le_total s.odd s.even with h|h
  · cases p <;> simp only [adjusted,gap,low,high,max_eq_right h,min_eq_left h] <;> constructor <;> linarith
  · cases p <;> simp only [adjusted,gap,low,high,max_eq_left h,min_eq_right h] <;> constructor <;> linarith

/-- The two rows of the complete two-by-four matching gadget. -/
structure Rows where
  left : Vertex → ℚ
  right : Vertex → ℚ

def rowsFor (f : Ports → ℚ) : Rows where
  left
    | .a => 0 | .c => f .bc - f .ab
    | .b => f .bd - f .ad | .d => f .bd - f .ab
  right
    | .b => f .ab | .d => f .ad
    | .a => f .ac - (f .bc - f .ab) | .c => f .ac

def Rows.weight (g : Rows) (matched : Ports) (swapped : Bool) : ℚ :=
  let (x,y) := matched.ends
  if swapped then g.left y+g.right x else g.left x+g.right y

def Rows.best (g : Rows) (matched : Ports) : ℚ :=
  max (g.weight matched false) (g.weight matched true)

private theorem realizes (f : Ports → ℚ)
    (tie : f .ab + f .cd = f .ad + f .bc)
    (diag : f .ac + f .bd ≤ f .ab + f .cd) (p : Ports) :
    (rowsFor f).best p = f p := by
  cases p <;> simp only [Rows.best,Rows.weight,Ports.ends,rowsFor,Bool.false_eq_true,
    if_false,if_true,zero_add,add_zero] <;> apply le_antisymm
  all_goals first | apply max_le <;> linarith | exact le_trans (by linarith) (le_max_left ..) |
    exact le_trans (by linarith) (le_max_right ..)

/-- The gadget receives the two internally matched ports, the complement
of the outside terminals. Each of its eight rational edge prices is explicit. -/
def gadget (s : Square) := rowsFor (fun q => s.adjusted q.other)

theorem gadget_value (s : Square) (opt : s.locallyOptimal) (p : Ports) :
    s.gadget.best p.other = s.adjusted p := by
  have inv : p.other.other=p := by cases p <;> rfl
  have tie : s.adjusted .cd + s.adjusted .ab = s.adjusted .bc + s.adjusted .ad := by
    simp only [adjusted,value]
    dsimp only [odd,even]
    linarith
  have diag : s.adjusted .bd + s.adjusted .ac ≤ s.adjusted .cd + s.adjusted .ab := by
    change s.ac+s.bd ≤ s.low at opt
    rcases le_total s.odd s.even with h|h
    · simp only [adjusted,value,gap,high,low,max_eq_right h,min_eq_left h] at opt ⊢
      dsimp only [odd,even] at h opt ⊢
      linarith
    · simp only [adjusted,value,gap,high,low,max_eq_left h,min_eq_right h] at opt ⊢
      dsimp only [odd,even] at h opt ⊢
      linarith
  exact (realizes (fun q => s.adjusted q.other) tie diag p.other).trans (congrArg s.adjusted inv)

/-- Every internal assignment decodes safely. For each of the six exterior
pairs, taking the better of the two assignments loses at most 1/18 of the
square relative to *either* admissible alternating fragment. -/
theorem square_gadget (s : Square) (opt : s.locallyOptimal) (bad : s.heavy)
    (p : Ports) (assignment fragmentChoice : Bool) :
    s.gadget.weight p.other assignment ≤ s.fragment p s.openFragment ∧
    18*(s.fragment p fragmentChoice - s.gadget.best p.other) ≤ s.rim := by
  have a : s.gadget.weight p.other assignment ≤ s.gadget.best p.other := by
    cases assignment
    · exact le_max_left ..
    · exact le_max_right ..
  have eq := s.gadget_value opt p
  have bounds := s.adjusted_bounds p
  have score := s.fragment_optimal p fragmentChoice
  have b := s.gap_bound bad
  constructor <;> linarith

end Square

/-- Prices of the six physical edges in a four-city block. -/
def squareOf (w : Weights) (a b c d : Nat) : Square :=
  ⟨w a b,w b c,w c d,w d a,w a c,w b d⟩

private theorem local_move (w : Weights) (vs s : List Nat) (cs : List (List Nat)) (t : List Nat)
    (ok : MaximumCover w vs cs) (hs : s∈cs) (perm : t.Perm s) :
    cycleCost w t ≤ cycleCost w s := by
  obtain ⟨front,back,rfl⟩ := List.append_of_mem hs
  have pm : (front++t::back).flatten.Perm (front++s::back).flatten := by
    simpa only [List.flatten_append,List.flatten_cons] using
      List.Perm.append_left front.flatten (perm.append_right back.flatten)
  have size := ok.2.1 s (by simp)
  have best := ok.2.2 (front++t::back) (pm.trans ok.1) (by
    intro x hx
    rcases List.mem_append.mp hx with h|h
    · exact ok.2.1 x (by simp [h])
    · rcases List.mem_cons.mp h with rfl|h
      · simpa only [perm.length_eq] using size
      · exact ok.2.1 x (by simp [h]))
  simp only [coverValue,total_append,total] at best
  omega

theorem square_optimal (w : Weights) (sym : ∀ i j,w i j = w j i)
    (vs : List Nat) (cs : List (List Nat)) (ok : MaximumCover w vs cs)
    (a b c d : Nat) (hb : [a,b,c,d]∈cs) : (squareOf w a b c d).locallyOptimal := by
  have x := local_move w vs _ cs [a,c,b,d] ok hb ((List.Perm.swap _ _ _).cons a)
  have y := local_move w vs _ cs [a,b,d,c] ok hb (((List.Perm.swap _ _ _).cons b).cons a)
  simp only [cycleCost,walk] at x y
  rw [sym c b] at x
  rw [sym d c,sym c a] at y
  apply le_min
  · change (w a c:ℚ) + w b d ≤ w a b + w c d
    exact_mod_cast (show w a c+w b d ≤ w a b+w c d by omega)
  · change (w a c:ℚ) + w b d ≤ w b c + w d a
    exact_mod_cast (show w a c+w b d ≤ w b c+w d a by omega)

/-- Physical fragment with alternating signs starting with deletion from C.
Both three-edge choices start and end at the indicated opposite ports. -/
def fragmentPath (a b c d : Nat) (ports : Ports) (first : Bool) : List Nat :=
  match ports with
  | .ab => [a,b] | .ad => [a,d] | .bc => [b,c] | .cd => [c,d]
  | .ac => if first then [a,b,d,c] else [a,d,b,c]
  | .bd => if first then [b,a,c,d] else [b,c,a,d]

def alternating (w : Weights) : List Nat → Int
  | a::b::cs => -w a b - alternating w (b::cs)
  | _ => 0

theorem physical_fragment (w : Weights) (sym : ∀ i j,w i j = w j i)
    (a b c d : Nat) (p : Ports) (first : Bool) :
    (alternating w (fragmentPath a b c d p first) : ℚ) = (squareOf w a b c d).fragment p first := by
  cases p <;> cases first <;> simp only [fragmentPath,alternating,Square.fragment,squareOf,
    Square.odd,Square.even,Bool.false_eq_true,if_false,if_true,sub_zero,Int.cast_neg,Int.cast_sub]
  all_goals try rw [sym a d]
  all_goals try rw [sym d b]
  all_goals try rw [sym d c]
  all_goals try rw [sym b a]
  all_goals try rw [sym c a]
  all_goals linarith

theorem gadget_from_cover (w : Weights) (sym : ∀ i j,w i j = w j i)
    (vs : List Nat) (cs : List (List Nat)) (ok : MaximumCover w vs cs)
    (a b c d : Nat) (hb : [a,b,c,d]∈cs) (bad : (squareOf w a b c d).heavy)
    (p : Ports) (assignment fragmentChoice : Bool) :
    let s := squareOf w a b c d
    s.gadget.weight p.other assignment ≤ alternating w (fragmentPath a b c d p s.openFragment) ∧
    18*((alternating w (fragmentPath a b c d p fragmentChoice):ℚ)-s.gadget.best p.other)
      ≤ cycleCost w [a,b,c,d] := by
  dsimp only
  rw [physical_fragment w sym,physical_fragment w sym]
  have h := Square.square_gadget _ (square_optimal w sym vs cs ok a b c d hb) bad p assignment fragmentChoice
  have sum : (cycleCost w [a,b,c,d]:ℚ) = (squareOf w a b c d).rim := by
    simp only [cycleCost,walk,Square.rim,Square.odd,Square.even,squareOf,Int.cast_add]
    linarith
  simpa only [sum] using h

/-- A triangle uses one auxiliary node. Its unique incident matching edge
is determined by the exterior pair and pays exactly for the omitted rim edge. -/
inductive TrianglePorts | ab | ac | bc

def trianglePorts (p : TrianglePorts) (a b c : Nat) : Nat × Nat :=
  match p with | .ab => (a,b) | .ac => (a,c) | .bc => (b,c)

def triangleLegs (w : Weights) (a b c : Nat) : Fin 3 → Int :=
  fun x => if x=0 then -w b c else if x=1 then -w a c else -w a b

def triangleInternal : TrianglePorts → Fin 3
  | .ab => 2 | .ac => 1 | .bc => 0

theorem triangle_gadget (w : Weights) (a b c : Nat) (p : TrianglePorts) :
    let e := trianglePorts p a b c
    triangleLegs w a b c (triangleInternal p) = alternating w [e.1,e.2] := by
  cases p <;> simp [trianglePorts,triangleLegs,triangleInternal,alternating]

/-- The factor-only branch applies whenever every short cycle has an opening
of cost at most 2/9 of its weight. The test only inspects the cover and prices. -/
def badCycle (w : Weights) (c : List Nat) : Prop :=
  2*cycleCost w c < 9*price w (chooseCut w c)

theorem bad_is_short (w : Weights) (nn : ∀i j,0≤w i j) (c : List Nat)
    (bad : badCycle w c) : c.length ≤ 4 := by
  by_contra! h
  have ne : c≠[] := by intro eq; simp [eq] at h
  have cheap := (choose_spec w c ne).2.2
  have nnprice : 0 ≤ price w (chooseCut w c) := nn _ _
  have bound := Int.mul_le_mul_of_nonneg_right (show (5:Int)≤c.length by omega) nnprice
  unfold badCycle at bad
  omega

private theorem not_bad_loss (w : Weights) (cs : List (List Nat)) (ok : ∀ c ∈ cs, ¬badCycle w c) :
    9*loss w cs ≤ 2*coverValue w cs := by
  induction cs with
  | nil => simp [loss,opened,coverValue,total]
  | cons c cs ih =>
    have head := ok c (by simp)
    unfold badCycle at head
    have tail := ih (fun s hs => ok s (by simp [hs]))
    change 9*(price w (chooseCut w c)+loss w cs) ≤ 2*(cycleCost w c+coverValue w cs)
    omega

theorem no_bad_tour (w : Weights) (vs : List Nat) (cs : List (List Nat))
    (large : 3≤vs.length) (nn : ∀i j,0≤w i j) (maximum : MaximumCover w vs cs)
    (test : ∀ c∈cs, c.length=3 ∨ c.length=4 → ¬badCycle w c) :
    (tour w cs).Perm vs ∧ 7*cycleCost w (exact w vs).val ≤ 9*cycleCost w (tour w cs) := by
  have nonempty (c : List Nat) (hc : c∈cs) : c≠[] := by
    have := maximum.2.1 c hc
    intro eq; simp [eq] at this
  have bound := not_bad_loss w cs (by
    intro c hc bad
    have h := bad_is_short w nn c bad
    have g := maximum.2.1 c hc
    exact test c hc (by omega) bad)
  obtain ⟨perm,closed⟩ := forest_spec w cs nonempty
  have upper := upper_bound w vs cs large maximum
  have joins := OrdinaryColors.completion w nn (opened w cs)
  change _ ≤ cycleCost w (tour w cs) at joins
  exact ⟨perm.trans maximum.1,by omega⟩

end OrdinarySevenNinthsCover
#print axioms OrdinarySevenNinthsCover.square_optimal
#print axioms OrdinarySevenNinthsCover.Square.square_gadget
#print axioms OrdinarySevenNinthsCover.gadget_from_cover
#print axioms OrdinarySevenNinthsCover.triangle_gadget
#print axioms OrdinarySevenNinthsCover.no_bad_tour
