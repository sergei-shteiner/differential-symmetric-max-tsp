import OperationalTrace
import OrdinaryRationalExactWork

/-! Independent finite-control machine for materializing the dense input
matrix. Key comparisons decrement unary city labels one constructor at a
time. Every search, row, and table traversal has its own transition. A key
or signed word is referenced without copying its payload. -/
namespace OperationalInputMatrix
open OperationalTrace (Within)
open OrdinaryRationalExactWork (Key)
open OrdinaryRoundedTableWork (unaryEq)
open RationalBitPreparation (SignedWord)
open CenterBitDistances (Number zero)
open OrdinaryTourBitWork (Matrix)
open private matrix fetch doubled tabulate from OrdinaryRationalExactWork

inductive Frame (n : Nat) where
  | second (x j i : Nat) (keys : List (Key n)) (v : SignedWord) (rest : List SignedWord)
  | check (first : Bool) (i j : Nat) (keys : List (Key n)) (v : SignedWord) (rest : List SignedWord)
  | nextCol (keys : List (Key n)) (vs : List SignedWord) (i j left : Nat)
  | consCell (v : Number)
  | nextRow (keys : List (Key n)) (vs : List SignedWord) (i left : Nat)
  | consRow (row : List Number)

inductive State (n : Nat) where
  | rows (keys : List (Key n)) (vs : List SignedWord) (i left : Nat) (k : List (Frame n))
  | cols (keys : List (Key n)) (vs : List SignedWord) (i j left : Nat) (k : List (Frame n))
  | search (i j : Nat) (keys : List (Key n)) (vs : List SignedWord) (k : List (Frame n))
  | cmp (x y : Nat) (k : List (Frame n))
  | flag (b : Bool) (k : List (Frame n))
  | cell (v : Number) (k : List (Frame n))
  | row (r : List Number) (k : List (Frame n))
  | table (m : Matrix) (k : List (Frame n))
  | finished (m : Matrix)
  | invalid

def start {n} (keys : List (Key n)) (vs : List SignedWord) : State n := .rows keys vs 0 n []

def step {n} : State n → State n
  | .rows _ _ _ 0 k => .table [] k
  | .rows keys vs i (left+1) k => .cols keys vs i 0 n (.nextRow keys vs (i+1) left :: k)
  | .cols _ _ _ _ 0 k => .row [] k
  | .cols keys vs i j (left+1) k => .search i j keys vs (.nextCol keys vs i (j+1) left :: k)
  | .search i j (e::es) (v::vs) k => .cmp e.1.val i (.second e.2.val j i es v vs :: k)
  | .search _ _ _ _ k => .cell zero k
  | .cmp 0 0 k => .flag true k
  | .cmp 0 (_+1) k | .cmp (_+1) 0 k => .flag false k
  | .cmp (a+1) (b+1) k => .cmp a b k
  | .flag f (.second x j i es v vs :: k) => .cmp x j (.check f i j es v vs :: k)
  | .flag true (.check true _ _ _ v _ :: k) =>
      .cell (if v.1 then ⟨[],false::v.2⟩ else ⟨false::v.2,[]⟩) k
  | .flag _ (.check _ i j es _ vs :: k) => .search i j es vs k
  | .cell v (.nextCol keys vs i j left :: k) => .cols keys vs i j left (.consCell v :: k)
  | .row r (.consCell v :: k) => .row (v::r) k
  | .row r (.nextRow keys vs i left :: k) => .rows keys vs i left (.consRow r :: k)
  | .table m (.consRow r :: k) => .table (r::m) k
  | .table m [] => .finished m
  | .finished m => .finished m
  | _ => .invalid

private theorem next {n} (s : State n) : Within step s (step s) 1 := Within.single s
private theorem push {n} (s : State n) {t : State n} {b : Nat} (h : Within step (step s) t b) :
    Within step s t (1+b) := (next s).seq h

private theorem cmp {n} (x y : Nat) (k : List (Frame n)) :
    Within step (.cmp x y k) (.flag (unaryEq x y).1 k) (unaryEq x y).2 := by
  induction x generalizing y with
  | zero => cases y <;> exact (next _).mono (by change 1≤2; decide)
  | succ x ih =>
    cases y with
    | zero => exact (next _).mono (by change 1≤2; decide)
    | succ y =>
      apply (push (.cmp (x+1) (y+1) k) (ih y)).mono
      simp only [unaryEq]; omega

private theorem lookup {n} (i j : Nat) (keys : List (Key n)) (vs : List SignedWord) (k : List (Frame n)) :
    Within step (.search i j keys vs k) (.cell (fetch i j keys vs).1 k) (fetch i j keys vs).2 := by
  induction keys generalizing vs with
  | nil => cases vs <;> exact next _
  | cons e es ih =>
    cases vs with
    | nil => exact next _
    | cons v vs =>
      let ax := unaryEq e.1.val i
      let by' := unaryEq e.2.val j
      have a := push (.search i j (e::es) (v::vs) k) (cmp e.1.val i (.second e.2.val j i es v vs :: k))
      have dispatch (f : Bool) : step (.flag f (.second e.2.val j i es v vs :: k)) =
          .cmp e.2.val j (.check f i j es v vs :: k) := by cases f <;> rfl
      have b := (Within.one (dispatch ax.1)).seq (cmp e.2.val j (.check ax.1 i j es v vs :: k))
      have c := a.seq b
      cases ha : ax.1 <;> cases hb : by'.1
      all_goals
        change Within step _ (.flag by'.1 (.check ax.1 i j es v vs :: k)) _ at c
        rw [ha,hb] at c
        dsimp only [ax] at ha
        dsimp only [by'] at hb
        simp only [fetch,ha,hb,Bool.false_and,Bool.true_and,Bool.false_eq_true,if_false,if_true]
      all_goals first
        | exact (c.seq (next _)).mono (by omega)
        | exact (c.seq (push _ (ih vs))).mono (by omega)

private theorem cols {n} (keys : List (Key n)) (vs : List SignedWord) (i j left : Nat) (k : List (Frame n)) :
    let row := tabulate (fun col => fetch i col keys vs) j left
    Within step (.cols keys vs i j left k) (.row row.1 k) (3*row.2) := by
  induction left generalizing j k with
  | zero => exact (next _).mono (by change 1≤3; decide)
  | succ left ih =>
    let head := fetch i j keys vs
    have load := push (.cols keys vs i j (left+1) k)
      (lookup i j keys vs (.nextCol keys vs i (j+1) left :: k))
    have cont := push (.cell head.1 (.nextCol keys vs i (j+1) left :: k))
      (ih (j+1) (.consCell head.1 :: k))
    apply ((load.seq cont).seq (next _)).mono
    simp only [tabulate,head]; omega

private theorem rows {n} (keys : List (Key n)) (vs : List SignedWord) (i left : Nat) (k : List (Frame n)) :
    let m := tabulate (fun idx => tabulate (fun col => fetch idx col keys vs) 0 n) i left
    Within step (.rows keys vs i left k) (.table m.1 k) (3*m.2) := by
  induction left generalizing i k with
  | zero => exact (next _).mono (by change 1≤3; decide)
  | succ left ih =>
    let row := tabulate (fun col => fetch i col keys vs) 0 n
    have load := push (.rows keys vs i (left+1) k)
      (cols keys vs i 0 n (.nextRow keys vs (i+1) left :: k))
    have cont := push (.row row.1 (.nextRow keys vs (i+1) left :: k))
      (ih (i+1) (.consRow row.1 :: k))
    apply ((load.seq cont).seq (next _)).mono
    simp only [tabulate,row]; omega

theorem matrix_steps {n} (keys : List (Key n)) (vs : List SignedWord) :
    Within step (start keys vs) (.finished (matrix keys vs).1) (4*(matrix keys vs).2) := by
  have h := (rows keys vs 0 n []).seq (next _)
  have pos : 0 < (matrix keys vs).2 := by
    unfold matrix; cases n <;> simp only [tabulate] <;> omega
  exact h.mono (by change 3*(matrix keys vs).2+1 ≤ _; omega)

end OperationalInputMatrix
#print axioms OperationalInputMatrix.matrix_steps
