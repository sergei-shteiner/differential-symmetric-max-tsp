import CenterBitScan

/-! Concrete readers for a materialized residual graph. Vertex names are
cached binary words. Every table, row, and comparison is traversed by an
explicit structural recursion, including long unsuccessful lookups. -/
namespace CenterBitReaders
open RationalBitPreparation (Word)
open CenterBitDistances (Number val width zero nodePrice negate)
open CenterOptimal

def wordEq : Word → Word → Bool × ℕ
  | [], [] => (true,1)
  | [], _::_ | _::_, [] => (false,1)
  | a::as, b::bs =>
    if a=b then
      let tail := wordEq as bs
      (tail.1,tail.2+3)
    else (false,2)

theorem wordEq_spec (a b : Word) :
    ((wordEq a b).1=true ↔ a=b) ∧ (wordEq a b).2≤3*a.length+1 := by
  induction a generalizing b with
  | nil => cases b <;> simp [wordEq]
  | cons x xs ih =>
    cases b with
    | nil => simp [wordEq]
    | cons y ys =>
      have ⟨eq,c⟩ := ih ys
      by_cases same : x=y
      · simp [wordEq,same,eq]; omega
      · simp [wordEq,same]; omega

def lookup (fallback : A) (key : Word) : List (Word × A) → A × ℕ
  | [] => (fallback,1)
  | (k,v)::xs =>
    let same := wordEq key k
    if same.1 then (v,same.2+1)
    else let tail := lookup fallback key xs; (tail.1,same.2+tail.2+2)

theorem lookup_cost (fallback : A) (key : Word) (xs : List (Word × A)) :
    (lookup fallback key xs).2 ≤ xs.length*(3*key.length+3)+1 := by
  induction xs with
  | nil => simp [lookup]
  | cons entry xs ih =>
    cases entry with | mk k v =>
      have c := (wordEq_spec key k).2
      simp only [lookup,List.length_cons,Nat.add_mul,one_mul]; split <;> omega

private theorem lookup_from (fallback : A) (key : V → Word) (inject : Function.Injective key)
    (f : V → A) (vs : List V) (x : V) (member : x∈vs) :
    (lookup fallback (key x) (vs.map fun u => (key u,f u))).1 = f x := by
  induction vs with
  | nil => simp at member
  | cons u us ih =>
    by_cases h : x=u
    · subst u; simp [lookup,(wordEq_spec (key x) (key x)).1.mpr rfl]
    · have off : (wordEq (key x) (key u)).1 ≠ true := fun yes => h (inject ((wordEq_spec ..).1.mp yes))
      simp [lookup,off,ih ((List.mem_cons.mp member).resolve_left h)]

/-- Invalid occupancy marks an unavailable pair of directed residual arcs.
Zero and one encode the two orientations of a feasible factor. -/
def occupancy (y : ℤ) := if y=0 then some false else if y=1 then some true else none

structure Cell where
  cost : Number
  occupied : Option Bool

abbrev Cells := List (Word × List (Word × Cell))

def cells (vs : List V) (key : V → Word) (w : V → V → Number) (y : V → V → ℤ) : Cells :=
  vs.map fun i => (key i,vs.map fun j => (key j, ⟨w i j,occupancy (y i j)⟩))

def readCell (table : Cells) (u v : Word) :=
  let row := lookup [] u table
  let c := lookup (⟨zero,none⟩ : Cell) v row.1
  (c.1,row.2+c.2+2)

def readBudget (m Q : ℕ) := 2*m*(3*Q+3)+4

private theorem cell_spec (vs : List V) (key : V → Word) (inj : Function.Injective key)
    (Q : ℕ) (keys : ∀u, (key u).length ≤ Q) (w : V → V → Number) (y : V → V → ℤ)
    (u v : V) (hu : u∈vs) (hv : v∈vs) :
    let T := cells vs key w y
    (readCell T (key u) (key v)).1 = ⟨w u v,occupancy (y u v)⟩ ∧
    (readCell T (key u) (key v)).2 ≤ readBudget vs.length Q := by
  let T := cells vs key w y
  let r := vs.map (fun j => (key j, (⟨w u j,occupancy (y u j)⟩ : Cell)))
  have left : (lookup [] (key u) T).1=r := lookup_from _ _ inj _ vs u hu
  have right : (lookup (⟨zero,none⟩ : Cell) (key v) r).1 = ⟨w u v,occupancy (y u v)⟩ :=
    lookup_from _ _ inj _ vs v hv
  have ca := lookup_cost ([] : List (Word × Cell)) (key u) T
  have cb := lookup_cost (⟨zero,none⟩ : Cell) (key v) r
  have ra : T.length=vs.length := List.length_map _ _
  have rb : r.length=vs.length := List.length_map _ _
  rw [ra] at ca; rw [rb] at cb
  have aa := Nat.mul_le_mul_left vs.length (show 3*(key u).length+3 ≤ 3*Q+3 by have := keys u; omega)
  have ab := Nat.mul_le_mul_left vs.length (show 3*(key v).length+3 ≤ 3*Q+3 by have := keys v; omega)
  change _ ∧ _ ≤ readBudget vs.length Q
  simp only [readCell,left,right,readBudget]
  constructor
  · trivial
  change (lookup [] (key u) T).2 + (lookup (⟨zero,none⟩ : Cell) (key v) r).2 +2 ≤ _
  nlinarith only [ca,cb,aa,ab]

def nodeEq (key : V → Word) : Node V → Node V → Bool × ℕ
  | .inl a, .inl b | .inr a, .inr b =>
    let t := wordEq (key a) (key b)
    (t.1,t.2+1)
  | _, _ => (false,1)

def nodeRead (table : Cells) (key : V → Word) : Node V → Node V → Number × ℕ
  | .inl i, .inr j =>
    let c := readCell table (key i) (key j)
    (c.1.cost,c.2+1)
  | .inr j, .inl i =>
    let c := readCell table (key i) (key j)
    (negate c.1.cost,c.2+2)
  | _, _ => (zero,1)

private def flag (table : Cells) (a b : Word) (want : Bool) : Bool × ℕ :=
  let self := wordEq a b
  if self.1 then (false,self.2+1) else
    let c := readCell table a b
    (decide (c.1.occupied=some want),self.2+c.2+3)

def nodeArc (table : Cells) (key : V → Word) : Node V → Node V → Bool × ℕ
  | .inl i, .inr j => flag table (key i) (key j) false
  | .inr j, .inl i => flag table (key i) (key j) true
  | _, _ => (false,1)

private theorem eq_spec (key : V → Word) (inj : Function.Injective key)
    (Q : ℕ) (keys : ∀u, (key u).length≤Q) (a b : Node V) :
    ((nodeEq key a b).1=true ↔ a=b) ∧ (nodeEq key a b).2≤3*Q+2 := by
  cases a <;> cases b <;> simp only [nodeEq]
  all_goals first
    | exact ⟨by simp, by omega⟩
    | rename_i x y
      obtain ⟨ok,cost⟩ := wordEq_spec (key x) (key y)
      have := keys x
      simp only [ok,inj.eq_iff,Sum.inl.injEq,Sum.inr.injEq,iff_self,true_and]
      omega

private theorem read_spec (vs : List V) (cities : ∀x,x∈vs) (key : V → Word)
    (inj : Function.Injective key) (B Q : ℕ) (keys : ∀u, (key u).length≤Q)
    (w : V → V → Number) (bounded : ∀u v,width (w u v) ≤ B) (y : V → V → ℤ)
    (a b : Node V) :
    let read := nodeRead (cells vs key w y) key a b
    val read.1 = edgePrice (fun i j => val (w i j)) a b ∧
    width read.1 ≤ B ∧ read.2 ≤ readBudget vs.length Q+2 := by
  have access u v := cell_spec vs key inj Q keys w y u v (cities u) (cities v)
  have size (i j) : width (negate (w i j)) ≤ B := by
    change max _ _ ≤ B
    rw [max_comm]
    exact bounded i j
  cases a <;> cases b
  case inl.inl | inr.inr => simp [nodeRead,edgePrice,val,width,zero,RationalBitPreparation.value]
  case inl.inr u v =>
    obtain ⟨eq,c⟩ := access u v
    simp only [nodeRead,edgePrice,eq,le_refl,true_and]
    exact ⟨bounded u v,by omega⟩
  case inr.inl v u =>
    obtain ⟨eq,c⟩ := access u v
    simp only [nodeRead,edgePrice,eq]
    refine ⟨?_,size _ _,by omega⟩
    simp only [val,negate]; omega

private theorem flag_spec [DecidableEq V] (vs : List V) (cities : ∀x,x∈vs)
    (key : V → Word) (inj : Function.Injective key) (Q : ℕ) (keys : ∀u,(key u).length≤Q)
    (w : V → V → Number) (y : V → V → ℤ) (i j : V) (want : Bool) :
    let f := flag (cells vs key w y) (key i) (key j) want
    f.1 = decide (i ≠ j ∧ y i j = if want then 1 else 0) ∧
    f.2 ≤ readBudget vs.length Q + 3*Q+5 := by
  have ⟨eq,c⟩ := cell_spec vs key inj Q keys w y i j (cities i) (cities j)
  obtain ⟨same,compare⟩ := wordEq_spec (key i) (key j)
  have widthI := keys i
  simp only [flag]
  by_cases h : i=j
  · subst j
    rw [if_pos (same.mpr rfl)]
    exact ⟨by simp, by omega⟩
  · have off : (wordEq (key i) (key j)).1≠true := fun a => h (inj (same.mp a))
    rw [if_neg off,eq]
    simp only [h,ne_eq,not_false_eq_true,true_and]
    refine ⟨?_,by omega⟩
    cases want <;> by_cases z : y i j=0 <;> by_cases o : y i j=1 <;> simp [occupancy,z,o]

private theorem arc_spec [DecidableEq V] (vs : List V) (cities : ∀x,x∈vs)
    (key : V → Word) (inj : Function.Injective key) (Q : ℕ) (keys : ∀u,(key u).length≤Q)
    (w : V → V → Number) (y : V → V → ℤ) (a b : Node V) :
    let out := nodeArc (cells vs key w y) key a b
    out.1=arc y a b ∧ out.2≤readBudget vs.length Q+3*Q+5 := by
  cases a <;> cases b
  case inl.inl | inr.inr => simp [nodeArc,arc]
  case inl.inr i j => simpa [nodeArc,arc] using flag_spec vs cities key inj Q keys w y i j false
  case inr.inl j i => simpa [nodeArc,arc] using flag_spec vs cities key inj Q keys w y i j true

/-- Runs a complete negative-cycle scan on explicitly stored prices and
occupancies using bits and list cells. The reader costs in the abstract
scan bound have been discharged. The input supplies a cached binary name
of width at most Q for each city. No numeric matching or optimization
oracle is used. -/
def concrete (vs : List V) (key : V → Word) (table : Cells) :=
  let ns := CenterBitDistances.catalogue vs
  let run := CenterBitScan.iterateScan (nodeEq key) (nodeRead table key) (nodeArc table key)
    ns (ns.length+1)
  (CenterBitScan.detected run.1, run.2)

theorem concrete_scan {V : Type} [DecidableEq V] (vs : List V) (cities : ∀x,x∈vs)
    (key : V → Word) (inj : Function.Injective key) (B Q : ℕ) (keys : ∀u,(key u).length≤Q)
    (w : V → V → Number) (bounded : ∀u v,width (w u v)≤B) (y : V → V → ℤ) :
    let m := 2*vs.length
    let read := readBudget vs.length Q
    let out := concrete vs key (cells vs key w y)
    (out.1 = match CenterScan.scan vs cities y (fun i j => val (w i j)) with
      | .improve c => some (c.start,c.interior)
      | .done _ => none) ∧
    out.2 ≤ (m+1)*CenterBitScan.scanBudget m B (read+2) (3*Q+2) (read+3*Q+5)+1 := by
  have eq := eq_spec key inj Q keys
  have arcs := arc_spec vs cities key inj Q keys w y
  have reads := read_spec vs cities key inj B Q keys w bounded y
  let ns := CenterBitDistances.catalogue vs
  have same := CenterBitScan.scan_agrees (nodeEq key) (fun u v => (eq u v).1)
    (nodeRead (cells vs key w y) key) B _ (fun u v => (reads u v).2)
    y (fun i j => val (w i j)) (fun u v => (reads u v).1) _
    (fun u v => (arcs u v).1) vs cities
  have time := (CenterBitScan.iterateScan_poly (nodeEq key) (fun u v => (eq u v).1)
    (nodeRead (cells vs key w y) key) (nodeArc (cells vs key w y) key)
    ns (ns.length+1) B _ _ _ le_rfl (fun u v => (reads u v).2)
    (fun u v => (eq u v).2) (fun u v => (arcs u v).2)).2
  have sz : ns.length=2*vs.length := by simp [ns,CenterBitDistances.catalogue,Nat.two_mul]
  constructor
  · dsimp [concrete,CenterBitDistances.catalogue]
    dsimp only at same
    cases chk : CenterScan.scan vs cities y (fun i j => val (w i j)) <;>
      rw [chk] at same <;> exact same
  · dsimp [concrete]
    simpa only [←sz] using time

end CenterBitReaders
#print axioms CenterBitReaders.wordEq_spec
#print axioms CenterBitReaders.lookup_cost

#print axioms CenterBitReaders.concrete_scan
