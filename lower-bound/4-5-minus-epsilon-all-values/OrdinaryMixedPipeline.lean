import OrdinaryMixedCover
import OrdinaryRainbowStart
import OrdinaryInitialPipeline
import OrdinaryRainbowTriangleSwap

/-! Test an ordinary tour before building the relaxed half-edge instance.
The first two maxima give an upper bound on every Hamiltonian tour. The
test is sound on every input, including a non-bipartite short-cycle graph.
On the favorable class the executable mixed-cover algorithm always passes.
The expensive remaining construction is called only when this test fails. -/
namespace OrdinaryMixedPipeline
open OrdinaryFactor OrdinaryInitialOptimization OrdinaryInitialPipeline OrdinaryColors TourAlgorithm
open OrdinaryRainbowNetworkInput FourFifthsSolver PathSplice

abbrev Initial (n : Nat) := First n 2 × First n 1

def cs {n : Nat} (p : Initial n) := circuits (edgeList (chosen p.1))
def ms {n : Nat} (p : Initial n) := edgeList (chosen p.2)

private theorem fullC {n} (p : Initial n) : (cs p).flatten.Perm (List.range n) := (projected_cover p.1).2.1
private theorem fullM {n} (p : Initial n) : (endpoints (ms p)).Perm (List.range n) := projected_matching p.2
private theorem pm {n} (p : Initial n) : (endpoints (ms p)).Perm (cs p).flatten := (fullM p).trans (fullC p).symm

def upper {n} (w : Weights) (p : Initial n) :=
  min (edgeWeight w ((cs p).flatMap circuit)) (2*edgeWeight w (ms p))

def candidate {n} (w : Weights) (p : Initial n) :=
  OrdinaryMixedCover.tour w (List.range n) (cs p) (ms p) (pm p) (shortRow (cs p)) (OrdinaryRainbowStart.start (pm p))

def accept {n} (w : Weights) (p : Initial n) : Option (Tour (List.range n)) :=
  let t := candidate w p
  if h : t.isPerm (List.range n) then
    if 4*upper w p ≤ 5*cycleCost w t then some ⟨t,List.isPerm_iff.mp h⟩ else none
  else none

theorem upper_bound {n} (w : Weights) (sym : ∀ i j, w i j = w j i) (large : 3 ≤ n)
    (even : n%2=0) (p : Initial n) (optC : OptimalFirst w p.1) (optM : OptimalFirst w p.2) :
    cycleCost w (exact w (List.range n)).val ≤ upper w p := by
  apply le_min
  · apply cover_bound w sym _ (by simpa using large)
    intro ts ht sz
    have same := PathSplice.total_perm (fun e : Edge => w e.1 e.2) (projected_cover p.1).1
    change edgeWeight w ((cs p).flatMap circuit) = edgeWeight w (edgeList (chosen p.1)) at same
    rw [same]
    exact cover_max w p.1 optC ts ht sz
  · exact matching_bound w sym _ (by simpa using even) (by simp; omega) _ (matching_max w sym p.2 optM)

/-- The price check compares the actual tour against an independently
computed upper bound; it is valid for every graph of short cycles. -/
theorem accepted {n} (w : Weights) (sym : ∀ i j, w i j = w j i) (large : 3 ≤ n)
    (even : n%2=0) (p : Initial n) (optC : OptimalFirst w p.1) (optM : OptimalFirst w p.2)
    (t : Tour (List.range n)) (h : accept w p = some t) :
    4*cycleCost w (exact w (List.range n)).val ≤ 5*cycleCost w t.val := by
  have cap := upper_bound w sym large even p optC optM
  dsimp only [accept] at h
  split at h <;> try contradiction
  split at h <;> try contradiction
  cases h
  change 4*cycleCost w (exact w (List.range n)).val ≤ 5*cycleCost w (candidate w p)
  omega

def Favorable {n} (p : Initial n) : Prop :=
  (∀ i : Row (cs p), ((cs p).get i).length < 5 →
    3 ≤ ((List.finRange (ms p).length).filter (touches (cs p) (ms p) i)).length) ∧
  ∃ s, ShortSides (cs p) (ms p) s

private theorem raw_nonnegative (w : Weights) (nn : ∀ i j, 0 ≤ w i j) (es : List Edge) : 0 ≤ edgeWeight w es := by
  induction es with
  | nil => exact le_rfl
  | cons e es ih => exact add_nonneg (nn e.1 e.2) ih

/-- Two supplied factors suffice to pass on the favorable class. The
weight and permutation tests themselves do not require optimality. -/
theorem favorable_accepts {n} (w : Weights) (sym : ∀ i j, w i j=w j i) (nn : ∀ i j, 0≤w i j)
    (p : Initial n) (ok : Favorable p) :
    ∃ t, accept w p = some t ∧ 5*upper w p ≤ 6*cycleCost w t.val := by
  have start := OrdinaryRainbowStart.start_proper ((fullC p).nodup_iff.mpr (List.nodup_range n)) (pm p) ok.2
  obtain ⟨spans,score⟩ := OrdinaryMixedCover.short_cover w sym nn (List.range n) (List.nodup_range n) (cs p) (ms p)
    (fullC p) (fullM p) _ ok.1 start (upper w p) (min_le_left _ _) (min_le_right _ _)
  change (candidate w p).Perm (List.range n) at spans
  change 5*upper w p ≤ 6*cycleCost w (candidate w p) at score
  have zero : 0 ≤ upper w p := le_min (raw_nonnegative w nn _) (by have := raw_nonnegative w nn (ms p); omega)
  have cut : 4*upper w p ≤ 5*cycleCost w (candidate w p) := by omega
  exact ⟨⟨_,spans⟩,by simp [accept,List.isPerm_iff.mpr spans,cut],score⟩

/-- On separated weights, all-external triangles can be mixed with arbitrary
cycles of length at least five. Optimality supplies the bipartition itself. -/
theorem triangles_accept {n} (w : Weights) (sym : ∀ i j, w i j=w j i) (nn : ∀ i j, 0≤w i j)
    (sep : OrdinaryTieBreaking.Separated n w) (p : Initial n)
    (optC : OptimalFirst w p.1) (optM : OptimalFirst w p.2)
    (lengths : ∀ i : Row (cs p), ((cs p).get i).length=3 ∨ 5≤((cs p).get i).length)
    (external : ∀ i : Row (cs p), ((cs p).get i).length=3 → ∀ e : ID (ms p),
      ((ms p).get e).1 ∈ (cs p).get i → ((ms p).get e).2 ∉ (cs p).get i) :
    ∃ t, accept w p = some t ∧ 5*upper w p ≤ 6*cycleCost w t.val := by
  have maxC : OrdinaryKiteFree.MaximumCover w (List.range n) (cs p) := by
    refine ⟨fullC p,(projected_cover p.1).2.2,?_⟩
    intro ds pd sz
    rw [OrdinaryEulerianSwap.score_cycles w sym,OrdinaryEulerianSwap.score_cycles w sym]
    have same := PathSplice.total_perm (fun e : Edge => w e.1 e.2) (projected_cover p.1).1
    change edgeWeight w ((cs p).flatMap circuit) = edgeWeight w (edgeList (chosen p.1)) at same
    rw [same]
    exact cover_max w p.1 optC ds pd sz
  have proper := OrdinaryRainbowTriangleSwap.triangle_sides w sym sep (cs p) (ms p) maxC (fullM p)
    (fun e he => (edgeList_strict _ e he).le) (matching_max w sym p.2 optM) external
  apply favorable_accepts w sym nn p
  have tri (i : Row (cs p)) (h : ((cs p).get i).length<5) : ((cs p).get i).length=3 :=
    (lengths i).resolve_right (Nat.not_le.mpr h)
  constructor
  · intro i short
    have length := tri i short
    apply (three_ids_iff ((fullC p).nodup_iff.mpr (List.nodup_range n)) (pm p) i).mpr
    have empty : ((List.finRange (ms p).length).filter (chord (cs p) (ms p) i)) = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro e _ used
      obtain ⟨a,b⟩ := of_decide_eq_true used
      exact external i length e a b
    simp only [empty,length,List.length_nil,Nat.add_zero,le_refl]
  · exact ⟨_,fun i j e diff si sj => proper i j e diff (tri i si) (tri j sj)⟩

abbrev InitialSolver := (n : Nat) → 5 ≤ n → n%2=0 → Weights → Initial n
/-- The remaining matching and its indices belong to the relaxed graph of
the very cover and matching that failed the inexpensive test. -/
structure Completion {n : Nat} (h : 5 ≤ n) (p : Initial n) where
  third : Perfect (OrdinaryRelaxedCover.network (relaxed h p.1 p.2))
    (OrdinaryRelaxedCover.required (relaxed h p.1 p.2))
  left : OrdinaryRelaxedCover.K (relaxed h p.1 p.2) → List (Fin 6)
  right : OrdinaryRelaxedCover.K (relaxed h p.1 p.2) → List (Fin 6)
  classes : List Forest

def Completion.plan {n : Nat} {h : 5 ≤ n} {p : Initial n} (c : Completion h p) : Plan n h :=
  ⟨p.1,p.2,c.third,c.left,c.right,c.classes⟩

structure Completion.Valid {n : Nat} {h : 5 ≤ n} {p : Initial n} (c : Completion h p) (w : Weights) : Prop where
  bestThird : ∀ t : Perfect (OrdinaryRelaxedCover.network c.plan.data) (OrdinaryRelaxedCover.required c.plan.data),
    matchingWeight (fun e => OrdinaryRelaxedCover.price c.plan.data w e.1 e.2) t ≤
      matchingWeight (fun e => OrdinaryRelaxedCover.price c.plan.data w e.1 e.2) c.third
  split : ∀ i, (c.left i ++ c.right i).Perm
    (OrdinaryCoverDecode.single (OrdinaryRelaxedCover.shape c.plan.data i)
      (OrdinaryCoverAssembly.restrict (chosen c.third) (some i)))
  five : c.classes.length = 5
  spans : ∀ f ∈ c.classes, (cities f).Perm (List.range n)
  partition : (c.classes.flatMap classEdges).Perm
    (c.plan.output.cover ++ c.plan.output.cover ++ c.plan.output.matching ++ c.plan.output.matching ++
      (c.plan.output.whole ++ heavier w c.plan.output.leftHalves c.plan.output.rightHalves))

private theorem Completion.checked {n} {h : 5 ≤ n} {p : Initial n} (c : Completion h p) (w : Weights)
    (first : OptimalFirst w p.1 ∧ OptimalFirst w p.2) (ok : c.Valid w) : Checked w c.plan :=
  ⟨first.1,first.2,ok.bestThird,ok.split,ok.five,ok.spans,ok.partition⟩

/-- A polynomial price test may discharge an ordinary instance before the
relaxed solver is called. The optimum occurs only in the specification. -/
abbrev Gate := {n : Nat} → Weights → Initial n → Option (Tour (List.range n))

def Sound (gate : Gate) := ∀ n (w : Weights) (p : Initial n), 5 ≤ n → n%2=0 →
  (∀ i j, w i j=w j i) → (∀ i j, 0≤w i j) →
  OptimalFirst w p.1 → OptimalFirst w p.2 → ∀ t, gate w p = some t →
  4*cycleCost w (exact w (List.range n)).val ≤ 5*cycleCost w t.val

abbrev RemainingFor (gate : Gate) := (n : Nat) → (h : 5 ≤ n) → n%2=0 → (w : Weights) →
  (p : Initial n) → gate w p = none → Completion h p

private def solveAt (gate : Gate) (initial : InitialSolver) (rest : RemainingFor (@gate)) (n : Nat) (w : Weights) : Tour (List.range n) :=
  if small : n<5 then exact w (List.range n) else
  if even : n%2=0 then
    let p := initial n (by omega) even w
    let opt := gate w p
    if present : opt.isSome then opt.get present else
      have miss : gate w p = none := by
        cases e : opt with
        | none => exact e
        | some t => simp [e] at present
      let plan := rest n (by omega) even w p miss
      let out := finish w (List.range n) plan.classes
      if hp : out.isPerm (List.range n) then ⟨out,List.isPerm_iff.mp hp⟩ else ⟨List.range n,.refl _⟩
  else ⟨List.range n,.refl _⟩

private def onList (f : ∀ n, Weights → Tour (List.range n)) : Ordinary := fun vs w =>
  let t := f vs.length w
  if h : t.val.isPerm vs then ⟨t.val,List.isPerm_iff.mp h⟩ else ⟨vs,.refl _⟩

private theorem onRange (f : ∀ n, Weights → Tour (List.range n)) (n : Nat) (w : Weights) :
    onList f (List.range n) w = f n w := by
  apply Subtype.ext
  have good : (f (List.range n).length w).val.Perm (List.range n) :=
    ((f (List.range n).length w).property).trans (by rw [List.length_range])
  simp only [onList,dif_pos (List.isPerm_iff.mpr good)]
  exact congrArg (fun k => (f k w).val) (List.length_range n)

def ordinaryWith (gate : Gate) (initial : InitialSolver) (rest : RemainingFor (@gate)) : Ordinary :=
  OrdinaryParity.fromEven (OrdinaryTieBreaking.withTieBreaking (onList (solveAt (@gate) initial rest)))

def InitialCorrect (initial : InitialSolver) := ∀ n h even w,
  (∀ i j, w i j=w j i) → (∀ i j, 0≤w i j) → OrdinaryTieBreaking.Separated n w →
  let p := initial n h even w
  OptimalFirst w p.1 ∧ OptimalFirst w p.2

def RemainingCorrectFor (gate : Gate) (initial : InitialSolver) (rest : RemainingFor (@gate)) := ∀ n h even w,
  (∀ i j, w i j=w j i) → (∀ i j, 0≤w i j) → OrdinaryTieBreaking.Separated n w →
  let p := initial n h even w
  ∀ miss : gate w p = none, (rest n h even w p miss).Valid w

private theorem evenScore (gate : Gate) (sound : Sound (@gate)) (initial : InitialSolver) (rest : RemainingFor (@gate)) (first : InitialCorrect initial)
    (fallback : RemainingCorrectFor (@gate) initial rest) (n : Nat) (w : Weights) (even : n%2=0)
    (sym : ∀ i j, w i j=w j i) (nn : ∀ i j, 0≤w i j) (sep : OrdinaryTieBreaking.Separated n w) :
    4*cycleCost w (exact w (List.range n)).val ≤ 5*cycleCost w (solveAt (@gate) initial rest n w).val := by
  by_cases small : n<5
  · have eq : clip w = w := funext (fun i => funext (fun j => max_eq_right (nn i j)))
    have nonneg := clip_nonneg w (exact w (List.range n)).val
    rw [eq] at nonneg
    simp only [solveAt,dif_pos small]; omega
  let p := initial n (by omega) even w
  obtain ⟨oc,om⟩ := first n (by omega) even w sym nn sep
  cases found : gate w p with
  | some t =>
    have good := sound n w p (by omega) even sym nn oc om t found
    simpa only [solveAt,dif_neg small,dif_pos even,←show p = initial n (by omega) even w from rfl,found,
      Option.isSome_some,dif_pos rfl,Option.get_some] using good
  | none =>
    let plan := rest n (by omega) even w p found
    have ok := plan.checked w ⟨oc,om⟩ (fallback n (by omega) even w sym nn sep found)
    obtain ⟨perm,ratio⟩ := OrdinaryInitialPipeline.finish_even w even sym nn plan.plan ok
    change (finish w (List.range n) plan.classes).Perm (List.range n) at perm
    simp only [solveAt,dif_neg small,dif_pos even,←show p = initial n (by omega) even w from rfl,found,
      Option.isSome_none,Bool.false_eq_true,dif_neg (by decide : ¬ False),
      dif_pos (List.isPerm_iff.mpr perm)]
    exact ratio

theorem ordinaryWith_correct (gate : Gate) (sound : Sound (@gate)) (initial : InitialSolver) (rest : RemainingFor (@gate)) (first : InitialCorrect initial)
    (fallback : RemainingCorrectFor (@gate) initial rest) : OrdinaryGuarantee (ordinaryWith (@gate) initial rest) := by
  apply OrdinaryParity.fromEven_correct
  intro n w hn even sym nn
  let q := OrdinaryTieBreaking.cityQuery n w
  have qs := OrdinaryTieBreaking.cityQuery_symmetric n w sym
  have qn := OrdinaryTieBreaking.cityQuery_nonnegative n w nn
  have score := evenScore (@gate) sound initial rest first fallback n q even qs qn (OrdinaryTieBreaking.cityQuery_separated n w)
  have cmp := exact_max q (List.range n) (exact w (List.range n))
  have lift := OrdinaryTieBreaking.recover_tour n w (solveAt (@gate) initial rest n q) (exact w (List.range n)) (by
    change 4*cycleCost q _ ≤ 5*cycleCost q _; omega)
  simpa only [OrdinaryTieBreaking.withTieBreaking,List.length_range,onRange] using lift

abbrev Remaining := RemainingFor (@accept)
abbrev ordinary := ordinaryWith (@accept)
abbrev RemainingCorrect := RemainingCorrectFor (@accept)

theorem ordinary_correct (initial : InitialSolver) (rest : Remaining) (first : InitialCorrect initial)
    (fallback : RemainingCorrect initial rest) : OrdinaryGuarantee (ordinary initial rest) :=
  ordinaryWith_correct (@accept) (fun _ w p large even sym _ oc om t hit =>
    accepted w sym (by omega) even p oc om t hit) initial rest first fallback

theorem differential (ε : ℚ) (pos : 0 < ε) (initial : InitialSolver) (rest : Remaining)
    (first : InitialCorrect initial) (fallback : RemainingCorrect initial rest) {n : Nat}
    (w : RationalInput.Instance n) (sym : ∀ i j, w i j=w j i) :
    RationalInput.score w (RationalInput.shortest w).val + (4/5-ε)*
      (RationalInput.score w (RationalInput.longest w).val - RationalInput.score w (RationalInput.shortest w).val)
    ≤ RationalInput.score w (DifferentialMaxTSP.approximate ε (ordinary initial rest) w).val :=
  DifferentialMaxTSP.four_fifths_minus_epsilon ε pos _ (ordinary_correct initial rest first fallback) w sym

end OrdinaryMixedPipeline
#print axioms OrdinaryMixedPipeline.favorable_accepts
#print axioms OrdinaryMixedPipeline.accepted
#print axioms OrdinaryMixedPipeline.ordinary_correct
#print axioms OrdinaryMixedPipeline.differential

#print axioms OrdinaryMixedPipeline.triangles_accept
