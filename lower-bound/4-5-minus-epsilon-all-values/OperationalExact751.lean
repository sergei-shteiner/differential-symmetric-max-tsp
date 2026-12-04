import OperationalBitsPrepare
import OperationalTourCatalog
import OperationalTourWinner
import Operational751Dispatch

/-! The exact branch, including the public cutoff decision. These machines
compute the itinerary without constructing the source's accounting field.
Every transition in the exact path is fixed before a budget is specified. -/
namespace OperationalExact751
open OperationalTrace (Within)
open OrdinaryTourBitWork (Matrix catalog bestBits cycleBits)
open OrdinaryRationalExactWork (Input prepare payload Represents)
open Operational751Dispatch (Leaf)
open Differential751Program (parameter)
open TourAlgorithm (cutoff)
open RationalInput (Instance score shortest longest)
open private below below_spec from Differential751Program

inductive State (n : Nat) where
  | preparing (s : OperationalBitsPrepare.State n)
  | cataloging (m : Matrix) (s : OperationalTourCatalog.State)
  | range (m : Matrix) (ts : List (List Nat)) (left : Nat) (acc : List Nat)
  | choosing (s : OperationalTourWinner.State)
  | done (tour : List Nat)

def start {n} (data : Input n) : State n := .preparing (OperationalBitsPrepare.start data)

def step {n : Nat} : State n → State n
  | .preparing (.done m) => .cataloging m (.range n [],[])
  | .preparing s => .preparing (OperationalBitsPrepare.step s)
  | .cataloging m (.halt ts,[]) => .range m ts n []
  | .cataloging m s => .cataloging m (OperationalTourCatalog.step s)
  | .range m ts 0 acc => .choosing (.best m acc ts,[])
  | .range m ts (q+1) acc => .range m ts q (q::acc)
  | .choosing (.won t _,[]) => .done t
  | .choosing s => .choosing (OperationalTourWinner.step s)
  | .done t => .done t

private theorem range_steps {n : Nat} (m : Matrix) (ts : List (List Nat)) (l : Nat) (acc : List Nat) :
    Within (step (n:=n)) (.range m ts l acc) (.choosing (.best m (List.range l ++ acc) ts,[]))
      (l+1) := by
  induction l generalizing acc with
  | zero => exact Within.single _
  | succ l ih =>
    have h := (Within.single (step := step (n:=n)) (.range m ts (l+1) acc)).seq (ih (l::acc))
    simpa [List.range_succ,List.append_assoc,Nat.add_comm 1] using h

theorem exact_steps {n : Nat} (data : Input n) :
    Within step (start data) (.done (OrdinaryRationalExactWork.exact data).1)
      (10*(OrdinaryRationalExactWork.exact data).2) := by
  let m := (prepare data).1
  let ts := (catalog (List.range n)).1
  let w := bestBits (cycleBits m) (List.range n) ts
  have a := Within.lift (outer := step) (State.preparing (n:=n))
    (fun s => by cases s <;> first | exact Or.inr rfl | exact Or.inl rfl)
    (OperationalBitsPrepare.prepare_steps data)
  have b := Within.lift (outer := step) (State.cataloging (n:=n) m)
    (fun ⟨s,k⟩ => by
      cases s <;> try exact Or.inl rfl
      cases k <;> first | exact Or.inl rfl | exact Or.inr rfl)
    (OperationalTourCatalog.catalog_steps n)
  have c := range_steps (n:=n) m ts n []
  rw [List.append_nil] at c
  have d := Within.lift (outer := step) (State.choosing (n:=n))
    (fun ⟨s,k⟩ => by
      cases s <;> try exact Or.inl rfl
      cases k <;> first | exact Or.inl rfl | exact Or.inr rfl)
    (OperationalTourWinner.winner_steps m (List.range n) ts [])
  have table := (a.seq (Within.single (step:=step (n:=n)) (.preparing (.done m)))).seq b
  have e := (table.seq (Within.single (step:=step (n:=n)) (.cataloging m (.halt ts,[])))).seq c
  have result := (e.seq d).seq (Within.single (step:=step (n:=n)) (.choosing (.won w.item w.price,[])))
  apply result.mono
  simp only [OrdinaryRationalExactWork.exact,OrdinaryTourBitWork.small,m,ts,w]
  omega

def leaf (n : Nat) : Leaf (Input n) (List Nat) where
  Memory := State n
  instruction
    | .inl data => .inl (start data)
    | .inr (.done t) => .inr t
    | .inr s => .inl (step s)

theorem call {n : Nat} (data : Input n) :
    (leaf n).Call data (OrdinaryRationalExactWork.exact data).1
      (11*(OrdinaryRationalExactWork.exact data).2) := by
  have h := Within.lift (outer := (leaf n).step) Operational751Dispatch.Port.work
    (fun s => by cases s <;> first | exact Or.inl rfl | exact Or.inr rfl) (exact_steps data)
  have res := ((Within.single (step:=(leaf n).step) (.start data)).seq h).seq
    (Within.single (step:=(leaf n).step) (.work (.done (OrdinaryRationalExactWork.exact data).1)))
  apply res.mono
  simp only [OrdinaryRationalExactWork.exact]; omega

/-- This dedicated entry point checks the same cutoff as the public program.
The large exit carries no solution and is unreachable under the theorem's
dimension hypothesis. -/
inductive Entry (n : Nat) where
  | check (input : Input n) (s : OperationalInputCutoff.State)
  | exactRun (s : State n)
  | large

def initial {n} (data : Input n) : Entry n :=
  .check data (.inspectLimit n (cutoff parameter))

def tick {n : Nat} : Entry n → Entry n
  | .check data (.done true) => .exactRun (start data)
  | .check _ (.done false) => .large
  | .check data s => .check data (OperationalInputCutoff.step s)
  | .exactRun s => .exactRun (step s)
  | .large => .large

theorem below_cutoff {n : Nat} (data : Input n) (small : n < cutoff parameter) :
    Within tick (initial data) (.exactRun (.done (Differential751Verified.run data).1))
      (10*(Differential751Verified.run data).2) := by
  have yes := (below_spec n (cutoff parameter)).1.trans (decide_eq_true small)
  have check := Within.lift (outer:=tick) (Entry.check data)
    (fun s => by cases s <;> first | exact Or.inr rfl | exact Or.inl rfl)
    (OperationalInputCutoff.within_production n (cutoff parameter))
  rw [yes] at check
  have run := Within.lift (outer:=tick) Entry.exactRun (fun _ => Or.inl rfl) (exact_steps data)
  have result := (check.seq (Within.single (step:=tick) (.check data (.done true)))).seq run
  simp only [Differential751Verified.run,Differential751Program.program,Differential751Program.runAt,yes,if_true]
  apply result.mono
  omega

/-- Uniform in the city count below the fixed target cutoff and in the
unbounded binary lengths of all rational weights. -/
theorem public_polynomial : ∃ A k : Nat, ∀ {n : Nat} (data : Input n) (w : Instance n),
    n < cutoff parameter → Represents data w → (∀ i j, w i j = w j i) →
    let t := (Differential751Verified.run data).1
    t.Perm (List.range n) ∧ score w (shortest w).val +
      (751/1000 : ℚ)*(score w (longest w).val - score w (shortest w).val) ≤ score w t ∧
    Within tick (initial data) (.exactRun (.done t)) (A*(payload data+1)^k) := by
  obtain ⟨A,k,spec⟩ := Differential751Verified.verified
  refine ⟨10*A,k,?_⟩
  intro n data w small valid sym
  obtain ⟨tour,quality,cost⟩ := spec data w valid sym
  refine ⟨tour,quality,(below_cutoff data small).mono ?_⟩
  simpa only [Nat.mul_assoc] using (Nat.mul_le_mul_left 10 cost)
end OperationalExact751
#print axioms OperationalExact751.exact_steps
#print axioms OperationalExact751.call
#print axioms OperationalExact751.below_cutoff
#print axioms OperationalExact751.public_polynomial
