import OrdinaryTransferExposure
import OrdinaryTransferMoves
import LayerAverage

/-! Choose the batches for all blocks *before* moving any edges. A city
is certainly exposed when its block uses its requested batch. For edges
between distinct blocks a conditional-expectation calculation guarantees
at least 1/q² of the total edge weight, with q score comparisons per block.
In particular the five explicit batches of `OrdinaryTransferMoves` require
no adaptive pessimistic estimators. -/
namespace OrdinaryTransferAssignment
open Finset PathSplice
abbrev Edge := Nat × Nat
variable {q : Nat}

/-- The state records the label selected for each block. Values for blocks
at or beyond the current processing index do not yet affect the estimate. -/
abbrev State (q : Nat) := Nat → Fin q

def changeAt (s : State q) (j : Nat) (i : Fin q) : State q := fun b => if b=j then i else s b

def unit (owner : Nat → Nat) (want : Nat → Fin q) (s : State q) (j v : Nat) : Int :=
  if owner v<j then if s (owner v)=want v then q else 0 else 1

def term (owner : Nat → Nat) (want : Nat → Fin q) (s : State q) (j : Nat) (e : Edge) :=
  unit owner want s j e.1*unit owner want s j e.2

private theorem keep (owner : Nat → Nat) (want : Nat → Fin q) (s : State q) (j v : Nat) (i : Fin q)
    (ne : owner v≠j) : unit owner want (changeAt s j i) (j+1) v=unit owner want s j v := by
  by_cases old : owner v<j
  · simp [unit,changeAt,ne,old,show owner v<j+1 by omega]
  · simp [unit,old,show ¬owner v<j+1 by omega]

private theorem fresh (owner : Nat → Nat) (want : Nat → Fin q) (s : State q) (j v : Nat)
    (here : owner v=j) : (∑i : Fin q,unit owner want (changeAt s j i) (j+1) v)=q*unit owner want s j v := by
  simp [unit,here,changeAt]

private theorem term_sum (owner : Nat → Nat) (want : Nat → Fin q) (s : State q) (j : Nat)
    (e : Edge) (ne : owner e.1≠owner e.2) :
    (∑i : Fin q,term owner want (changeAt s j i) (j+1) e)=q*term owner want s j e := by
  unfold term
  by_cases a : owner e.1=j
  · have b : owner e.2≠j := fun h => ne (a.trans h.symm)
    simp only [keep owner want s j e.2 _ b,←sum_mul,fresh owner want s j e.1 a,mul_assoc]
  · simp only [keep owner want s j e.1 _ a,←mul_sum]
    by_cases b : owner e.2=j
    · rw [fresh owner want s j e.2 b,mul_left_comm]
    · simp [keep owner want s j e.2 _ b,mul_left_comm]

def score (owner : Nat → Nat) (want : Nat → Fin q) (w : Edge → Int) (s : State q) (j : Nat) (es : List Edge) :=
  (es.map fun e => w e*term owner want s j e).sum

private theorem exact_sum (owner : Nat → Nat) (want : Nat → Fin q) (w : Edge → Int) (s : State q) (j : Nat)
    (es : List Edge) (cross : ∀e∈es,owner e.1≠owner e.2) :
    (∑i : Fin q,score owner want w (changeAt s j i) (j+1) es)=q*score owner want w s j es := by
  induction es with
  | nil => simp [score]
  | cons e es ih =>
    have he := cross e (.head _)
    have tail := ih (fun f h => cross f (.tail _ h))
    change (∑i : Fin q, (w e*term owner want (changeAt s j i) (j+1) e+score owner want w (changeAt s j i) (j+1) es))=_
    rw [sum_add_distrib,←mul_sum,term_sum owner want s j e he,tail]
    simp [score,mul_add,mul_left_comm]

variable [NeZero q]

/-- The selected prefix is materialized. An unevaluated function returning
its earlier prefix would repeat the previous searches at each lookup. -/
def read (xs : List (Fin q)) (v : Nat) : Fin q := xs[v]?.getD 0

def table (owner : Nat → Nat) (want : Nat → Fin q) (w : Edge → Int) (es : List Edge) : Nat → List (Fin q)
  | 0 => []
  | j+1 =>
    let xs:=table owner want w es j
    let gain:=fun i => score owner want w (changeAt (read xs) j i) (j+1) es
    xs++[best gain 0 (List.finRange q)]

def run (owner : Nat → Nat) (want : Nat → Fin q) (w : Edge → Int) (es : List Edge) (k : Nat) :=
  read (table owner want w es k)

private theorem table_size (owner : Nat → Nat) (want : Nat → Fin q) (w : Edge → Int) (es : List Edge) (k : Nat) :
    (table owner want w es k).length=k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [table,ih]

private theorem read_append (xs : List (Fin q)) (i : Fin q) :
    read (xs++[i])=changeAt (read xs) xs.length i := by
  funext v
  by_cases small : v<xs.length
  · simp [read,changeAt,List.getElem?_append_left small,Nat.ne_of_lt small]
  · have le := Nat.le_of_not_gt small
    by_cases eq : v=xs.length
    · simp [read,changeAt,eq,List.getElem?_append_right]
    · have off : 1≤v-xs.length := by omega
      have lt : xs.length≤v := by omega
      simp [read,changeAt,eq,List.getElem?_append_right le,List.getElem?_eq_none lt,List.getElem?_eq_none (l:=[i]) (by simpa using off)]

private theorem run_succ (owner : Nat → Nat) (want : Nat → Fin q) (w : Edge → Int) (es : List Edge) (j : Nat) :
    let s:=run owner want w es j
    let gain:=fun i => score owner want w (changeAt s j i) (j+1) es
    run owner want w es (j+1)=changeAt s j (best gain 0 (List.finRange q)) := by
  simp [run,table,read_append,table_size]

private theorem monotone_score (owner : Nat → Nat) (want : Nat → Fin q) (w : Edge → Int)
    (es : List Edge) (cross : ∀e∈es,owner e.1≠owner e.2) (k : Nat) :
    (es.map w).sum≤score owner want w (run owner want w es k) k es := by
  induction k with
  | zero => simp [score,term,unit]
  | succ j ih =>
    let s:=run owner want w es j
    let gain:=fun i => score owner want w (changeAt s j i) (j+1) es
    let pick:=best gain 0 (List.finRange q)
    have he (i : Fin q) : gain i≤gain pick := (best_spec gain 0 (List.finRange q)).2 _ (.tail _ (List.mem_finRange _))
    have h := Finset.sum_le_sum (s:=Finset.univ) (fun i (_ : i∈univ) => he i)
    change (∑i : Fin q,score owner want w (changeAt s j i) (j+1) es)≤_ at h
    rw [exact_sum owner want w s j es cross] at h
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at h
    have pos : 0<(q:Int) := by have := NeZero.pos q; omega
    rw [run_succ]; exact ih.trans ((le_of_mul_le_mul_left h pos))

/-- The weight bound itself also holds for signed weights. This is a
bound on the indicated certified subset, which TSP uses with nonnegative
prices so additional exposed but uncertified edges only help. -/
theorem guaranteed (owner : Nat → Nat) (want : Nat → Fin q) (w : Edge → Int)
    (es : List Edge) (k : Nat) (valid : ∀e∈es,owner e.1≠owner e.2 ∧ owner e.1<k ∧ owner e.2<k) :
    let s:=run owner want w es k
    (es.map w).sum≤(q:Int)*q*((es.filter (fun e => decide (s (owner e.1)=want e.1 ∧ s (owner e.2)=want e.2))).map w).sum := by
  let s:=run owner want w es k
  have h := monotone_score owner want w es (fun e he => (valid e he).1) k
  have finish (xs : List Edge) (small : ∀e∈xs,owner e.1<k ∧ owner e.2<k) :
      score owner want w s k xs=(q:Int)*q*((xs.filter (fun e => decide (s (owner e.1)=want e.1 ∧ s (owner e.2)=want e.2))).map w).sum := by
    induction xs with
    | nil => simp [score]
    | cons e xs ih =>
      have here := small e (.head _)
      have t := ih (fun f hf => small f (.tail _ hf))
      change w e*term owner want s k e+score owner want w s k xs=_
      rw [t]
      by_cases a : s (owner e.1)=want e.1 <;> by_cases b : s (owner e.2)=want e.2 <;>
        (simp [unit,term,a,b,here,List.filter_cons]; try ring)
  exact h.trans_eq (finish es (fun e he => (valid e he).2))

/-- Each final external edge originates in a matching worth at least half
of the external optimum. Choosing five batches preserves 1/25 of it, and
absorbing the exposed matching into two forest copies preserves half again. -/
theorem five_batch_trade (opt inside moved t₁ t₂ t₃ : Int)
    (localPaths : 4*inside≤5*t₁) (matching : opt+2*moved≤2*t₂)
    (augmented : 101*opt-inside-100*moved≤100*t₃) :
    604*opt≤805*max t₁ (max t₂ t₃) := by
  have a : t₁≤max t₁ (max t₂ t₃) := le_max_left ..
  have b : t₂≤max t₁ (max t₂ t₃) := (le_max_left ..).trans (le_max_right ..)
  have c : t₃≤max t₁ (max t₂ t₃) := (le_max_right ..).trans (le_max_right ..)
  omega

end OrdinaryTransferAssignment
#print axioms OrdinaryTransferAssignment.guaranteed
#print axioms OrdinaryTransferAssignment.five_batch_trade
