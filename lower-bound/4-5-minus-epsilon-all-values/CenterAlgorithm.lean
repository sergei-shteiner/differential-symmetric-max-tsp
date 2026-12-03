import CenterScan
import CenterComplete

/-! Executable capped centering for signed integer costs. Scale rational input
to common integer units first. A signed shift makes the optimizer input
nonnegative, the factor is optimized one binary digit at a time, and
tabulated Bellman–Ford on its original-cost residual graph gives prices. -/
namespace CenterAlgorithm
open CenterFactor CenterDistances CenterOptimal CenterScaling CenterComplete

variable {V : Type} [DecidableEq V]

private def peak {T : Type} (xs : List T) (f : T → Nat) :=
  xs.foldr (fun i a => max (f i) a) 0

private theorem peak_ge {T : Type} (xs : List T) (f : T → Nat) (i : T) (hi : i ∈ xs) :
    f i ≤ peak xs f := by
  induction xs with
  | nil => simp at hi
  | cons j xs ih =>
    rcases List.mem_cons.mp hi with eq | e
    · subst j; exact Nat.le_max_left _ _
    · exact Nat.le_trans (ih e) (Nat.le_max_right _ _)

def radius (vs : List V) (w : V → V → Int) : Nat :=
  peak vs (fun i => peak vs (fun j => (w i j).natAbs))

def translated (vs : List V) (w : V → V → Int) (i j : V) : Nat :=
  (w i j + (radius vs w : Int)).toNat

omit [DecidableEq V] in
private theorem translate_range (vs : List V) (w : V → V → Int) (i j : V)
    (hi : i ∈ vs) (hj : j ∈ vs) :
    (translated vs w i j : Int) = w i j + (radius vs w : Int) ∧
    translated vs w i j ≤ 2 * radius vs w := by
  have bound := Nat.le_trans (peak_ge vs (fun z => (w i z).natAbs) j hj)
    (peak_ge vs (fun i => peak vs (fun j => (w i j).natAbs)) i hi)
  have lower := Int.le_natAbs (a := -(w i j))
  rw [Int.natAbs_neg] at lower
  have upper := Int.le_natAbs (a := w i j)
  change (w i j).natAbs ≤ radius vs w at bound
  unfold translated
  omega

private def lookupD {T : Type} [DecidableEq T] (entries : List (T × Int)) (u : T) : Int :=
  (entries.lookup u).getD 0

private def table {T : Type} [DecidableEq T] (vs : List T) (f : T → Int) (i : T) : Int :=
  ((vs.map (fun x => (x,f x))).lookup i).getD 0

private theorem table_at {T : Type} [DecidableEq T] (vs : List T) (f : T → Int)
    (i : T) (hi : i ∈ vs) : table vs f i = f i := by
  induction vs with
  | nil => simp at hi
  | cons j vs ih =>
    by_cases h : i = j
    · subst j; simp [table,List.lookup_cons]
    · have a := ih ((List.mem_cons.mp hi).resolve_left h)
      simpa only [table,List.map_cons,List.lookup_cons,beq_eq_false_iff_ne.mpr h] using a

/-- The dense price calculation has no early exits. Count each call to the
adjacency predicate in the row fold. -/
private def denseRow {T : Type} (arc : T → T → Bool) (w : T → T → Int)
    (prev : T → Int) (u : T) : (xs : List T) → CenterScan.Meter xs.length Int
  | [] => ⟨0,0,Nat.zero_le _⟩
  | v :: vs =>
    let tail := denseRow arc w prev u vs
    ⟨if arc u v then min (w u v + prev v) tail.result else tail.result,
      tail.inspections+1,Nat.succ_le_succ tail.bound⟩

private theorem denseRow_eq {T : Type} (arc : T → T → Bool) (w : T → T → Int)
    (prev : T → Int) (u : T) (xs : List T) :
    (denseRow arc w prev u xs).result = relax xs arc w prev u := by
  induction xs with
  | nil => rfl
  | cons v xs ih => simp only [denseRow,relax,List.foldr_cons] at ih ⊢; rw [ih]

private def denseRows {T : Type} (vs : List T) (arc : T → T → Bool) (w : T → T → Int)
    (prev : T → Int) : (rows : List T) → CenterScan.Meter (rows.length * vs.length) (List (T × Int))
  | [] => ⟨[],0,Nat.zero_le _⟩
  | u :: us =>
    let head := denseRow arc w prev u vs
    let tail := denseRows vs arc w prev us
    ⟨(u,head.result) :: tail.result,head.inspections+tail.inspections,by
      have := Nat.add_le_add head.bound tail.bound
      simpa only [List.length_cons,Nat.succ_mul,Nat.add_comm] using this⟩

private theorem denseRows_eq {T : Type} (vs : List T) (arc : T → T → Bool) (w : T → T → Int)
    (prev : T → Int) (rows : List T) :
    (denseRows vs arc w prev rows).result = rows.map (fun u => (u,relax vs arc w prev u)) := by
  induction rows with
  | nil => rfl
  | cons u us ih => simp only [denseRows,denseRow_eq,List.map_cons,ih]

private def priceRun {T : Type} [DecidableEq T] (vs : List T) (arc : T → T → Bool)
    (w : T → T → Int) : (k : Nat) → CenterScan.Meter (k*(vs.length*vs.length)) (List (T × Int))
  | 0 => ⟨vs.map (fun i => (i,0)),0,Nat.zero_le _⟩
  | k+1 =>
    let prev := priceRun vs arc w k
    let next := denseRows vs arc w (lookupD prev.result) vs
    ⟨next.result,prev.inspections+next.inspections,by
      have := Nat.add_le_add prev.bound next.bound
      simpa only [Nat.succ_mul k (vs.length*vs.length)] using this⟩

private def distanceTable {T : Type} [DecidableEq T] (vs : List T) (arc : T → T → Bool)
    (w : T → T → Int) (k : Nat) := (priceRun vs arc w k).result

private theorem distance_at {T : Type} [DecidableEq T] (vs : List T) (all : ∀ i, i ∈ vs)
    (arc : T → T → Bool) (w : T → T → Int) (k : Nat) (u : T) :
    lookupD (distanceTable vs arc w k) u = distances vs arc w k u := by
  induction k generalizing u with
  | zero => exact table_at vs (fun _ => 0) u (all u)
  | succ k ih =>
    simp only [distanceTable,priceRun,denseRows_eq]
    change table vs _ u = _
    rw [table_at vs _ u (all u)]
    have eq := funext ih
    change relax vs arc w (lookupD (distanceTable vs arc w k)) u = _
    rw [eq]; rfl

/-- Read bits most significant first by taking quotients in the recursive
call. The integer matrices compared at every stage are the actual truncated
input entries, so their bit lengths are bounded by the input bit length. -/
def optimizeNat (vs : List V) (all : ∀ i, i ∈ vs) (d : Nat) (seed : V → V → Int) :
    Nat → (V → V → Nat) → (V → V → Int)
  | 0, _ => seed
  | k+1, w =>
    let prev := optimizeNat vs all d seed k (fun i j => w i j / 2)
    cancel (CenterScan.scan vs all) (fun i j => (w i j : Int)) (vs.length*d) prev

theorem optimizeNat_correct (vs : List V) (nd : vs.Nodup) (all : ∀ i, i ∈ vs)
    (d : Nat) (seed : V → V → Int) (feasible : Factor vs (d : Int) seed)
    (k : Nat) (w : V → V → Nat) (size : ∀ i j, w i j < 2^k) :
    let out := optimizeNat vs all d seed k w
    Factor vs (d : Int) out ∧ Optimal vs (fun i j => (w i j : Int)) out (d : Int) := by
  induction k generalizing w with
  | zero =>
    have zero {T : Type} (xs : List T) : total xs (fun _ => 0) = 0 := by
      induction xs with
      | nil => rfl
      | cons x xs ih => simpa [total] using ih
    have e (i j) : w i j = 0 := by have := size i j; simp at this; omega
    refine ⟨feasible,fun z _ => ?_⟩
    simp [objective,e,zero]
  | succ k ih =>
    let high := fun i j => w i j / 2
    let low := fun i j => ((w i j % 2 : Nat) : Int)
    have small (i j) : high i j < 2^k := by
      have z := size i j
      rw [Nat.pow_succ] at z
      dsimp [high]; omega
    obtain ⟨fy,oy⟩ := ih high small
    have digits (i j) : 2 * ((high i j : Nat) : Int) + low i j = (w i j : Int) := by
      dsimp [high,low]; omega
    have b := bit_round vs nd all (CenterScan.scan vs all) (fun i j => (high i j : Int)) low
      (optimizeNat vs all d seed k high) d fy oy
      (fun i _ j _ => by dsimp [low]; omega)
    simp only [digits] at b
    exact b

/-- The factor remains a concrete table across evaluations of scan, bit
rounds, and subsequent requests for individual matrix entries. -/
private abbrev Matrix (V : Type) := List (V × List (V × Int))

private def materialize (vs : List V) (f : V → V → Int) : Matrix V :=
  vs.map (fun i => (i,vs.map (fun j => (j,f i j))))

private def readMatrix (m : Matrix V) (i j : V) : Int :=
  lookupD ((m.lookup i).getD []) j

private theorem lookup_map {T A : Type} [DecidableEq T] (vs : List T)
    (f : T → A) (i : T) (hi : i ∈ vs) :
    (vs.map (fun x => (x,f x))).lookup i = some (f i) := by
  induction vs with
  | nil => simp at hi
  | cons j vs ih =>
    by_cases h : i = j
    · subst j; simp [List.lookup_cons]
    · simpa only [List.map_cons,List.lookup_cons,beq_eq_false_iff_ne.mpr h] using
        ih ((List.mem_cons.mp hi).resolve_left h)

private theorem read_full (vs : List V) (all : ∀ i, i ∈ vs) (f : V → V → Int) :
    readMatrix (materialize vs f) = f := by
  funext i j
  simp only [readMatrix,materialize,lookupD,lookup_map vs _ _ (all _),Option.getD_some]

/-- Work units charge one tested residual arc and one materialized factor
or cost matrix entry. A complete cancellation also materializes the n²
entries after toggling the selected cycle. -/
def scanUnit (n : Nat) := (2*n+1)*(2*n)*(2*n) + n*n

private def countedCancel (vs : List V) (all : ∀ i, i ∈ vs) (w : V → V → Int) :
    (k : Nat) → Matrix V → CenterScan.Meter (k*scanUnit vs.length) (Matrix V)
  | 0, m => ⟨m,0,Nat.zero_le _⟩
  | k+1, m =>
    let run := CenterScan.measuredScan vs all (readMatrix m) w
    match run.result with
    | .done _ => ⟨m,run.inspections,by
        have := run.bound; simp only [Nat.succ_mul k (scanUnit vs.length)]; unfold scanUnit; omega⟩
    | .improve c =>
      let next := materialize vs (toggle (readMatrix m) c.start c.interior)
      let tail := countedCancel vs all w k next
      ⟨tail.result, run.inspections + vs.length*vs.length + tail.inspections,by
        have step := Nat.add_le_add_right run.bound (vs.length*vs.length)
        have := Nat.add_le_add step tail.bound
        simp only [Nat.succ_mul k (scanUnit vs.length)]; simpa only [scanUnit,Nat.add_comm] using this⟩

private theorem cancel_table_eq (vs : List V) (all : ∀ i, i ∈ vs) (w : V → V → Int)
    (k : Nat) (m : Matrix V) :
    readMatrix (countedCancel vs all w k m).result =
      cancel (CenterScan.scan vs all) w k (readMatrix m) := by
  induction k generalizing m with
  | zero => rfl
  | succ k ih =>
    cases h : (CenterScan.measuredScan vs all (readMatrix m) w).result with
    | done _ => simp only [countedCancel,cancel,CenterScan.scan,h]
    | improve c =>
      simp only [countedCancel,cancel,CenterScan.scan,h,ih,read_full vs all]

def factorBudget (n d bits : Nat) := n*n + bits*((n*d)*scanUnit n + n*n)

private def countedOptimize (vs : List V) (all : ∀ i, i ∈ vs) (d : Nat) (seed : V → V → Int) :
    (k : Nat) → (V → V → Nat) → CenterScan.Meter (factorBudget vs.length d k) (Matrix V)
  | 0, _ => ⟨materialize vs seed,vs.length*vs.length,by simp [factorBudget]⟩
  | k+1, w =>
    let prev := countedOptimize vs all d seed k (fun i j => w i j / 2)
    let costs := materialize vs (fun i j => (w i j : Int))
    let runs := countedCancel vs all (readMatrix costs) (vs.length*d) prev.result
    ⟨runs.result, prev.inspections + vs.length*vs.length + runs.inspections,by
      have h := Nat.add_le_add prev.bound runs.bound
      simp only [factorBudget,Nat.succ_mul] at h ⊢
      omega⟩

private def optimizeTable (vs : List V) (all : ∀ i, i ∈ vs) (d : Nat) (seed : V → V → Int)
    (k : Nat) (w : V → V → Nat) := (countedOptimize vs all d seed k w).result

private theorem optimize_table_eq (vs : List V) (all : ∀ i, i ∈ vs) (d : Nat) (seed : V → V → Int)
    (k : Nat) (w : V → V → Nat) :
    readMatrix (optimizeTable vs all d seed k w) = optimizeNat vs all d seed k w := by
  unfold optimizeTable
  induction k generalizing w with
  | zero => exact read_full vs all seed
  | succ k ih => simp only [countedOptimize,optimizeNat,cancel_table_eq,read_full vs all,ih]

/-- A tabulated, one-round assignment solver for zero/one penalties.
The meter counts residual arc inspections and materialized matrix entries. -/
def binaryAssignment (vs : List V) (all : ∀ i, i ∈ vs) (seed : V → V → Int)
    (penalty : V → V → Bool) : CenterScan.Meter (factorBudget vs.length 1 1) (V → V → Int) :=
  let run := countedOptimize vs all 1 seed 1 (fun i j => (penalty i j).toNat)
  ⟨readMatrix run.result,run.inspections,run.bound⟩

theorem binaryAssignment_correct (vs : List V) (nd : vs.Nodup) (all : ∀ i, i ∈ vs)
    (seed : V → V → Int) (feasible : Factor vs 1 seed) (penalty : V → V → Bool) :
    let out := (binaryAssignment vs all seed penalty).result
    Factor vs 1 out ∧ Optimal vs (fun i j => ((penalty i j).toNat : Int)) out 1 := by
  have size (i j) : (penalty i j).toNat < 2^1 := by cases penalty i j <;> decide
  have same := optimize_table_eq vs all 1 seed 1 (fun i j => (penalty i j).toNat)
  have h := optimizeNat_correct vs nd all 1 seed feasible 1 _ size
  rw [← same] at h
  exact h

/-- Minimum factor for the original signed input. Optimization executes on
translated costs, using at most 1+log₂(2 max |w|) bit rounds. -/
def optimalFactor (n d : Nat) (vs : List (Fin n)) (all : ∀ i, i ∈ vs) (w : Fin n → Fin n → Int) :=
  readMatrix (optimizeTable vs all d (seedMatrix n d) ((2 * radius vs w).log2 + 1) (translated vs w))

theorem optimalFactor_correct (n d : Nat) (degree : d < n) (vs : List (Fin n)) (nd : vs.Nodup)
    (all : ∀ i, i ∈ vs) (w : Fin n → Fin n → Int) :
    let out := optimalFactor n d vs all w
    Factor vs (d : Int) out ∧ Optimal vs w out (d : Int) := by
  have sz (i j) := Nat.lt_of_le_of_lt (translate_range vs w i j (all i) (all j)).2
    (Nat.lt_log2_self (n := 2 * radius vs w))
  obtain ⟨fy,oy⟩ := optimizeNat_correct vs nd all d _ (seed_factor n d degree vs nd all) _ _ sz
  have same : optimalFactor n d vs all w = _ := optimize_table_eq vs all d (seedMatrix n d) ((2*radius vs w).log2+1) (translated vs w)
  rw [← same] at fy oy
  refine ⟨fy,?_⟩
  let out := optimalFactor n d vs all w
  have shift (y) (hy : Factor vs (d : Int) y) :
      objective vs (fun i j => (translated vs w i j : Int)) y =
      objective vs w y + total vs (fun _ => (radius vs w : Int) * d) := by
    have e (i j) := (translate_range vs w i j (all i) (all j)).1
    simp only [objective,e,Int.add_mul,add_total,mul_total]
    rw [total_eq vs _ _ hy.row]
  intro z hz
  have le := oy z hz
  change objective vs _ out ≤ _ at le
  rw [shift out fy,shift z hz] at le
  change objective vs w out ≤ _
  omega

def centerBudget (n d bits : Nat) := factorBudget n d bits + (2*n)*((2*n)*(2*n))

/-- The cost counter includes materialized cost/factor matrix entries and
residual adjacency inspections in both cost scaling and final price extraction.
Calls to the input-weight function and the work inside an inspection are
separate cost-model operations. -/
def measuredCenter (n d : Nat) (vs : List (Fin n)) (all : ∀ i, i ∈ vs)
    (w : Fin n → Fin n → Int) : CenterScan.Meter
      (centerBudget vs.length d ((2 * radius vs w).log2 + 1)) ((Fin n → Int) × (Fin n → Fin n → Int)) :=
  let magnitude := radius vs w
  let factor := countedOptimize vs all d (seedMatrix n d) ((2 * magnitude).log2 + 1)
    (fun i j => (w i j + (magnitude : Int)).toNat)
  let y := readMatrix factor.result
  let ns : List (Node (Fin n)) := vs.map Sum.inl ++ vs.map Sum.inr
  let final := priceRun ns (arc y) (edgePrice w) ns.length
  let pot := fun u => -lookupD final.result u
  ⟨(fun i => pot (.inr i) - pot (.inl i), fun i j => y i j + y j i),
    factor.inspections+final.inspections,by
      have len : ns.length = 2*vs.length := by simp [ns]; omega
      have bound := Nat.add_le_add factor.bound final.bound
      simpa only [centerBudget,len] using bound⟩

/-- Returns scaled vertex prices and the integral symmetric mass. -/
def center (n d : Nat) (vs : List (Fin n)) (all : ∀ i, i ∈ vs)
    (w : Fin n → Fin n → Int) : (Fin n → Int) × (Fin n → Fin n → Int) :=
  (measuredCenter n d vs all w).result

theorem center_work_bound (n d : Nat) (vs : List (Fin n)) (all : ∀ i, i ∈ vs)
    (w : Fin n → Fin n → Int) :
    (measuredCenter n d vs all w).inspections ≤ centerBudget vs.length d ((2 * radius vs w).log2 + 1) :=
  (measuredCenter n d vs all w).bound

/-- The returned signed vertex price is a difference of two residual
distances. This form can be used to bound the output bit length. -/
theorem price_as_distance (n d : Nat) (vs : List (Fin n)) (all : ∀ i, i ∈ vs)
    (w : Fin n → Fin n → Int) (i : Fin n) :
    let ns : List (Node (Fin n)) := vs.map Sum.inl ++ vs.map Sum.inr
    let dist := distances ns (arc (optimalFactor n d vs all w)) (edgePrice w) ns.length
    (center n d vs all w).1 i = dist (.inl i) - dist (.inr i) := by
  let ns : List (Node (Fin n)) := vs.map Sum.inl ++ vs.map Sum.inr
  let y := optimalFactor n d vs all w
  have full (u : Node (Fin n)) : u ∈ ns := by cases u <;> simp [ns,List.mem_map,all]
  change -lookupD (distanceTable ns (arc y) (edgePrice w) ns.length) (.inr i) -
    (-lookupD (distanceTable ns (arc y) (edgePrice w) ns.length) (.inl i)) = _
  rw [distance_at ns full (arc y) (edgePrice w) ns.length (.inr i),
      distance_at ns full (arc y) (edgePrice w) ns.length (.inl i)]
  change -distances ns (arc y) (edgePrice w) ns.length (.inr i) -
      (-distances ns (arc y) (edgePrice w) ns.length (.inl i)) =
    distances ns (arc y) (edgePrice w) ns.length (.inl i) -
      distances ns (arc y) (edgePrice w) ns.length (.inr i)
  omega

theorem center_correct (n d : Nat) (degree : d < n) (vs : List (Fin n)) (nd : vs.Nodup)
    (all : ∀ i, i ∈ vs) (w : Fin n → Fin n → Int) (sym : ∀ i j, w i j = w j i) :
    let (p,a) := center n d vs all w
    (∀ i ∈ vs, a i i = 0 ∧ total vs (a i) = 2*(d : Int)) ∧
    (∀ i ∈ vs, ∀ j ∈ vs, a i j = a j i ∧ 0 ≤ a i j ∧ a i j ≤ 2 ∧
      (i ≠ j → 2 * w i j - p i - p j < 0 → a i j = 2) ∧
      (0 < a i j → 2 * w i j - p i - p j ≤ 0)) := by
  let y := optimalFactor n d vs all w
  obtain ⟨fy,oy⟩ := optimalFactor_correct n d degree vs nd all w
  have cycles := optimal_cycles vs nd all w y _ fy oy
  let ns : List (Node (Fin n)) := vs.map Sum.inl ++ vs.map Sum.inr
  have complete (u : Node (Fin n)) : u ∈ ns := by cases u <;> simp [ns,List.mem_map,all]
  let dist := distanceTable ns (arc y) (edgePrice w) ns.length
  let pot := fun u => -lookupD dist u
  have bound (u v) (a : arc y u v = true) : pot v ≤ edgePrice w u v + pot u := by
    dsimp only [pot,dist]
    simp only [distance_at ns complete (arc y) (edgePrice w)]
    exact price_constraints ns (arc y) (edgePrice w) cycles u v (complete v) a
  apply symmetrize vs _ y w (fun i => pot (.inl i)) (fun j => pot (.inr j)) fy sym
  intro i hi j hj ne
  constructor
  · intro h
    have b := bound (.inl i) (.inr j) (by simp [arc,ne,h])
    change pot (.inr j) ≤ w i j + pot (.inl i) at b
    simp only [red]; omega
  · intro h
    have b := bound (.inr j) (.inl i) (by simp [arc,ne,h])
    change pot (.inl i) ≤ -w i j + pot (.inr j) at b
    simp only [red]; omega

/-- The scan count of the actual cancellation branches. The final successful
optimality check counts as one scan when the fuel is positive. -/
def cancelCalls (scan : (y w : V → V → Int) → Decision y w) (w : V → V → Int) :
    Nat → (V → V → Int) → Nat
  | 0, _ => 0
  | k+1, y =>
    match scan y w with
    | .done _ => 1
    | .improve c => 1 + cancelCalls scan w k (toggle y c.start c.interior)

private theorem cancelCalls_le (scan : (y w : V → V → Int) → Decision y w)
    (w y : V → V → Int) (k : Nat) : cancelCalls scan w k y ≤ k := by
  induction k generalizing y with
  | zero => exact Nat.le_refl _
  | succ k ih =>
    cases h : scan y w with
    | done _ => simp [cancelCalls,h]
    | improve c =>
      simp only [cancelCalls,h]
      have := ih (toggle y c.start c.interior)
      omega

/-- Count the scan invocations on the same matrices and branches as the
integer optimizer. Proof computations do not contribute to this count. -/
def optimizationCalls (vs : List V) (all : ∀ i, i ∈ vs) (d : Nat) (seed : V → V → Int) :
    Nat → (V → V → Nat) → Nat
  | 0, _ => 0
  | k+1, w =>
    let high := fun i j => w i j / 2
    let prev := optimizeNat vs all d seed k high
    optimizationCalls vs all d seed k high +
      cancelCalls (CenterScan.scan vs all) (fun i j => (w i j : Int)) (vs.length*d) prev

theorem optimizationCalls_bound (vs : List V) (all : ∀ i, i ∈ vs) (d : Nat)
    (seed : V → V → Int) (k : Nat) (w : V → V → Nat) :
    optimizationCalls vs all d seed k w ≤ k*(vs.length*d) := by
  induction k generalizing w with
  | zero => simp [optimizationCalls]
  | succ k ih =>
    have a := ih (fun i j => w i j / 2)
    have b := cancelCalls_le (CenterScan.scan vs all) (fun i j => (w i j : Int))
      (optimizeNat vs all d seed k (fun i j => w i j / 2)) (vs.length*d)
    simp only [optimizationCalls,Nat.succ_mul]
    omega

end CenterAlgorithm

#print axioms CenterAlgorithm.optimizeNat_correct
#print axioms CenterAlgorithm.optimalFactor_correct
#print axioms CenterAlgorithm.center_correct

#print axioms CenterAlgorithm.optimizationCalls_bound

#print axioms CenterAlgorithm.price_as_distance

#print axioms CenterAlgorithm.center_work_bound
#print axioms CenterAlgorithm.binaryAssignment_correct
