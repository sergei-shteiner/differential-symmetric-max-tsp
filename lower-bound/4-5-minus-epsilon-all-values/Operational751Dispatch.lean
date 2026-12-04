import Differential751Verified
import OperationalInputCutoff

/-! Conditional small-step composition for the public 751/1000 algorithm.
The dispatcher starts a submachine by passing existing input references. It
forwards each returned value without computing an expected answer. During
a subcall one dispatcher step invokes precisely one instruction of the
supplied submachine. Those instructions require their own operational
implementations. This file does not treat an arbitrary Lean function as
a constant-time physical operation. The initial input is already a keyed
list, and the cutoff test uses the zero/successor representation. -/
namespace Operational751Dispatch

open OperationalTrace (Within)
open OrdinaryRationalExactWork (Input Represents payload)
open OrdinaryTourBitWork (Matrix)
open RationalInput (Instance score shortest longest)
open TourAlgorithm (Tour capacity cutoff)
open Differential751Program (parameter)
open private below from Differential751Program

inductive Port (I S O : Type) where
  | start (input : I)
  | work (memory : S)
  | returned (output : O)

structure Leaf (I O : Type) where
  Memory : Type
  instruction : I ⊕ Memory → Memory ⊕ O

namespace Leaf
abbrev Frame {I O : Type} (m : Leaf I O) := Port I m.Memory O

private def next {I S O : Type} : S ⊕ O → Port I S O
  | .inl s => .work s
  | .inr o => .returned o

def step {I O : Type} (m : Leaf I O) : m.Frame → m.Frame
  | .start x => next (m.instruction (.inl x))
  | .work s => next (m.instruction (.inr s))
  | .returned o => .returned o

def Call {I O : Type} (m : Leaf I O) (i : I) (o : O) (charge : Nat) : Prop :=
  Within m.step (.start i) (.returned o) charge
end Leaf

/-- Grid results are the signed and clipped matrices, in that order. City
lists and matrices cross stage boundaries by reference. -/
structure Parts where
  small : (n : Nat) → Leaf (Input n) (List Nat)
  grid : (n : Nat) → Leaf (Input n) (Matrix × Matrix)
  ordinary : (n : Nat) → Leaf Matrix (Tour (List.range n))
  repair : (n : Nat) → Leaf (Matrix × Tour (List.range n)) (List Nat)

inductive State (p : Parts) (n : Nat) where
  | cutoffTest (data : Input n) (s : OperationalInputCutoff.State)
  | small (s : (p.small n).Frame)
  | grid (s : (p.grid n).Frame)
  | ordinary (signed : Matrix) (s : (p.ordinary n).Frame)
  | repair (s : (p.repair n).Frame)
  | done (tour : List Nat)

def step (p : Parts) {n : Nat} : State p n → State p n
  | .cutoffTest data (.done true) => .small (.start data)
  | .cutoffTest data (.done false) => .grid (.start data)
  | .cutoffTest data s => .cutoffTest data (OperationalInputCutoff.step s)
  | .small (.returned tour) => .done tour
  | .small s => .small ((p.small n).step s)
  | .grid (.returned (signed,clipped)) => .ordinary signed (.start clipped)
  | .grid s => .grid ((p.grid n).step s)
  | .ordinary signed (.returned tour) => .repair (.start (signed,tour))
  | .ordinary signed s => .ordinary signed ((p.ordinary n).step s)
  | .repair (.returned tour) => .done tour
  | .repair s => .repair ((p.repair n).step s)
  | .done tour => .done tour

def initial (p : Parts) {n : Nat} (data : Input n) : State p n :=
  .cutoffTest data (.inspectLimit n (cutoff parameter))

/- Only the specifications below refer to the source stages as complete
functions. The dispatcher above never evaluates them. -/
private abbrev grids {n : Nat} (data : Input n) :=
  CenterResidualGrids.program data (capacity parameter)
private abbrev sourceTour (n : Nat) (m : Matrix) :=
  OrdinaryLargeParity.program OrdinaryLargeEven.program n m

/-- The four obligations apply only to the branch taken and its actual
intermediate values. One uniform constant pays for their instruction
counts relative to the reported source charges. -/
structure Calls (p : Parts) {n : Nat} (data : Input n) (c : Nat) : Prop where
  small : (below n (cutoff parameter)).1 = true →
    (p.small n).Call data (OrdinaryRationalExactWork.exact data).1
      (c * (OrdinaryRationalExactWork.exact data).2)
  grid : (below n (cutoff parameter)).1 = false →
    (p.grid n).Call data ((grids data).1.signed,(grids data).1.clipped) (c * (grids data).2)
  ordinary : (below n (cutoff parameter)).1 = false →
    (p.ordinary n).Call (grids data).1.clipped (sourceTour n (grids data).1.clipped).1
      (c * (sourceTour n (grids data).1.clipped).2)
  repair : (below n (cutoff parameter)).1 = false →
    let m := (grids data).1.signed
    let t := (sourceTour n (grids data).1.clipped).1
    (p.repair n).Call (m,t) (OrdinaryRepairBitWork.guarded m t).1.val
      (c * (OrdinaryRepairBitWork.guarded m t).2)

/-- A submachine may have reached its stationary state before the end of
its budget. Stop the outer trace there, before the next stage takes over. -/
private theorem liftTrace {S T : Type} (sub : S → S) (whole : T → T) (wrap : S → T)
    (terminal : S → Bool) (fixed : ∀ s, terminal s = true → sub s = s)
    (moves : ∀ s, terminal s = false → whole (wrap s) = wrap (sub s))
    {a b : S} {k : Nat} (run : Within sub a b k) : Within whole (wrap a) (wrap b) k := by
  obtain ⟨len, bound, result⟩ := run
  have along (i : Nat) (x : S) : Within whole (wrap x) (wrap (sub^[i] x)) i := by
    induction i generalizing x with
    | zero => exact OperationalTrace.Within.refl _
    | succ i ih =>
      rw [Function.iterate_succ_apply]
      cases ht : terminal x with
      | true => rw [fixed x ht]; exact (ih x).mono (by omega)
      | false => exact OperationalTrace.Within.enter (by rw [moves x ht]; exact ih _)
  exact result ▸ (along len a).mono bound

private def returned {I S O : Type} : Port I S O → Bool
  | .returned _ => true
  | _ => false

private theorem liftCall {I O T : Type} {m : Leaf I O} {i : I} {o : O} {k : Nat}
    (whole : T → T) (wrap : m.Frame → T)
    (moves : ∀ s, returned s = false → whole (wrap s) = wrap (m.step s))
    (run : m.Call i o k) : Within whole (wrap (.start i)) (wrap (.returned o)) k :=
  liftTrace m.step whole wrap returned (by intro s h; cases s <;> simp_all [returned,Leaf.step])
    moves run

private def cutoffDone : OperationalInputCutoff.State → Bool
  | .done _ => true
  | _ => false

private theorem cutoffTrace (p : Parts) {n : Nat} (data : Input n) :
    Within (step p) (initial p data) (.cutoffTest data (.done (below n (cutoff parameter)).1))
      (below n (cutoff parameter)).2 :=
  liftTrace OperationalInputCutoff.step (step p) (State.cutoffTest data) cutoffDone
    (by intro s h; cases s <;> simp_all [cutoffDone,OperationalInputCutoff.step])
    (by intro s h; cases s <;> simp_all [cutoffDone,step])
    (OperationalInputCutoff.within_production n (cutoff parameter))

/-- Conditional running time for the very tour returned by the public entry
point. Dispatch contributes two transitions on the small branch and four
on the large branch. These are already covered by its source charge. -/
theorem within_public (p : Parts) {n : Nat} (data : Input n) (c : Nat) (pos : 0 < c)
    (calls : Calls p data c) :
    Within (step p) (initial p data) (.done (Differential751Verified.run data).1)
      (c * (Differential751Verified.run data).2) := by
  let t := below n (cutoff parameter)
  have cut := cutoffTrace p data
  have paid : t.2 ≤ c*t.2 := Nat.le_mul_of_pos_left _ pos
  change Within (step p) (initial p data) (State.cutoffTest data (.done t.1)) t.2 at cut
  cases h : t.1 with
  | true =>
    rw [h] at cut
    have a := liftCall (step p) State.small (by intro s hs; cases s <;> simp_all [returned,step])
      (calls.small h)
    have route := ((cut.seq (OperationalTrace.Within.single _)).seq a).seq
      (OperationalTrace.Within.single _)
    simp only [Differential751Verified.run,Differential751Program.program,
      Differential751Program.runAt,show (below n (cutoff parameter)).1 = true from h,if_true]
    apply route.mono
    change t.2+1+c*(OrdinaryRationalExactWork.exact data).2+1 ≤
      c*(t.2+(OrdinaryRationalExactWork.exact data).2+2)
    simp only [Nat.mul_add,Nat.mul_two]; omega
  | false =>
    rw [h] at cut
    have g := liftCall (step p) State.grid (by intro s hs; cases s <;> simp_all [returned,step])
      (calls.grid h)
    have o := liftCall (step p) (State.ordinary (grids data).1.signed)
      (by intro s hs; cases s <;> simp_all [returned,step]) (calls.ordinary h)
    have r := liftCall (step p) State.repair (by intro s hs; cases s <;> simp_all [returned,step])
      (calls.repair h)
    have graph := (cut.seq (OperationalTrace.Within.single _)).seq g
    have tour := (graph.seq (OperationalTrace.Within.single _)).seq o
    have result := ((tour.seq (OperationalTrace.Within.single _)).seq r).seq
      (OperationalTrace.Within.single _)
    simp only [Differential751Verified.run,Differential751Program.program,
      Differential751Program.runAt,show (below n (cutoff parameter)).1 = false from h,
      Bool.false_eq_true,if_false]
    apply result.mono
    simp only [Nat.mul_add]
    dsimp only [t,grids,sourceTour] at *
    omega

/-- This part has no submachine, counter, or time hypothesis. -/
theorem public_quality {n : Nat} (data : Input n) (w : Instance n)
    (valid : Represents data w) (sym : ∀ i j, w i j = w j i) :
    let out := (Differential751Verified.run data).1
    out.Perm (List.range n) ∧
      score w (shortest w).val + (751/1000 : ℚ) *
        (score w (longest w).val - score w (shortest w).val) ≤ score w out := by
  obtain ⟨_,_,spec⟩ := Differential751Verified.verified
  obtain ⟨tour,quality,_⟩ := spec data w valid sym
  exact ⟨tour,quality⟩

/-- Given uniform implementations of all four stage contracts on valid
inputs, an independently stepped execution reaches that same tour after
polynomially many transitions. No claim about the latency of a leaf
instruction is implicit in this transition count. -/
theorem conditional_polynomial (p : Parts) (c : Nat) (pos : 0 < c)
    (implementations : ∀ {n : Nat} (data : Input n) (w : Instance n),
      Represents data w → (∀ i j, w i j = w j i) → Calls p data c) :
    ∃ K d : Nat, ∀ {n : Nat} (data : Input n) (w : Instance n),
      Represents data w → (∀ i j, w i j = w j i) →
      let out := (Differential751Verified.run data).1
      out.Perm (List.range n) ∧
      score w (shortest w).val + (751/1000 : ℚ) *
        (score w (longest w).val - score w (shortest w).val) ≤ score w out ∧
      Within (step p) (initial p data) (.done out) (K*(payload data+1)^d) := by
  obtain ⟨A,d,spec⟩ := Differential751Verified.verified
  refine ⟨c*A,d,?_⟩
  intro n data w valid sym
  obtain ⟨tour,quality,cost⟩ := spec data w valid sym
  refine ⟨tour,quality,(within_public p data c pos (implementations data w valid sym)).mono ?_⟩
  simpa only [Nat.mul_assoc] using Nat.mul_le_mul_left c cost

end Operational751Dispatch

#print axioms Operational751Dispatch.public_quality
#print axioms Operational751Dispatch.within_public
#print axioms Operational751Dispatch.conditional_polynomial
