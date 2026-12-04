import OperationalRepairChoices
import Operational751Dispatch

namespace OperationalRepairMachine
open OperationalTrace (Within)
open OrdinaryTourBitWork (Matrix)
open OrdinaryRepairBitWork (sign openingBits pickBits stepBits repair guarded)
open private cleanWalk clean repeatSteps lengthBits rangeFrom swapBits reverseTo from OrdinaryRepairBitWork
open private permTest from OrdinaryTourBitWork
open OrdinaryRoundedTableWork (unaryEq)

theorem swap_run (v x y : Nat) (mid : Cities) (k : List Frame) :
    Run (.swap v x y mid) (.cities (swapBits v x y mid).1) k (8*(swapBits v x y mid).2) := by
  induction mid generalizing k with
  | nil => exact (one _ _).mono (by change 1≤16; decide)
  | cons a xs ih =>
    cases xs with
    | nil => exact (one _ _).mono (by change 1≤16; decide)
    | cons b cs =>
      have t := (one (.swap v x y (a::b::cs)) k).seq (unary_run a x (.swapOne v x y a b cs::k))
      have s := (t.seq (Within.single _)).seq (unary_run b y (.swapTwo v x y a b cs (unaryEq a x).1::k))
      cases cond : (unaryEq a x).1 && (unaryEq b y).1 with
      | true =>
        have go : step (.flag (unaryEq b y).1,.swapTwo v x y a b cs (unaryEq a x).1::k)
            = (.reverse cs [b],.swapFound a v::k) := by
          change (if (unaryEq a x).1 && (unaryEq b y).1 then _ else _) = _
          simp only [cond,if_true,Bool.false_eq_true,if_false]
        have z := (s.seq (Within.one go)).seq (reverse_run cs [b] (.swapFound a v::k))
        simp only [swapBits,cond,if_true]
        apply (z.seq (Within.single _)).mono
        simp only [Nat.mul_add]; omega
      | false =>
        have go : step (.flag (unaryEq b y).1,.swapTwo v x y a b cs (unaryEq a x).1::k)
            = (.swap v x y (b::cs),.consCity a::k) := by
          change (if (unaryEq a x).1 && (unaryEq b y).1 then _ else _) = _
          simp only [cond,if_true,Bool.false_eq_true,if_false]
        have z := (s.seq (Within.one go)).seq (ih (.consCity a::k))
        simp only [swapBits,cond,Bool.false_eq_true,if_false]
        apply (z.seq (Within.single _)).mono
        simp only [Nat.mul_add]; omega

theorem update_run (m : Matrix) (xs : Cities) (k : List Frame) :
    Run (.update m xs) (.cities (stepBits m xs).1) k (8*(stepBits m xs).2) := by
  have t := (one (.update m xs) k).seq (opening_run m xs (.updateOpen m xs::k))
  cases h : (openingBits m xs).1 with
  | none =>
    rw [h] at t
    simp only [stepBits,h]
    apply (t.seq (Within.single _)).mono
    simp only [Nat.mul_add]; omega
  | some o =>
    rcases o with ⟨u,v,mid⟩
    rw [h] at t
    have z := (t.seq (Within.single _)).seq (pick_run m u v mid (.updatePick u v mid xs::k))
    cases e : (pickBits m u v mid).1 with
    | none =>
      rw [e] at z
      simp only [stepBits,h,e]
      apply (z.seq (Within.single _)).mono
      simp only [Nat.mul_add]; omega
    | some edge =>
      rcases edge with ⟨x,y⟩
      rw [e] at z
      simp only [stepBits,h,e]
      have r := (z.seq (Within.single _)).seq (swap_run v x y mid (.consCity u::k))
      apply (r.seq (Within.single _)).mono
      simp only [Nat.mul_add]; omega

theorem clean_walk_run (m : Matrix) (a z : Nat) (xs : Cities) (k : List Frame) :
    Run (.cleanWalk m a z xs) (.flag (cleanWalk m a z xs).1) k (8*(cleanWalk m a z xs).2) := by
  induction xs generalizing a k with
  | nil =>
    apply ((one (.cleanWalk m a z []) k).seq (sign_run m a z k)).mono
    simp only [cleanWalk,sign,Nat.mul_add]; omega
  | cons x xs ih =>
    have t := (one (.cleanWalk m a z (x::xs)) k).seq (sign_run m a x (.cleanOne m x z xs::k))
    have r := (t.seq (Within.single _)).seq (ih x (.cleanTail (sign m a x).1::k))
    have f := r.seq (Within.single _)
    apply f.mono
    simp only [cleanWalk,Nat.mul_add]; omega

theorem clean_run (m : Matrix) (xs : Cities) (k : List Frame) :
    Run (beginClean m xs) (.flag (clean m xs).1) k (8*(clean m xs).2) := by
  cases xs with
  | nil => exact (Within.refl _).mono (Nat.zero_le _)
  | cons a xs => exact clean_walk_run m a a xs k

theorem repeat_run (m : Matrix) (fuel : Nat) (xs : Cities) (k : List Frame) :
    Run (.repeat m fuel xs) (.cities (repeatSteps m fuel xs).1) k (8*(repeatSteps m fuel xs).2) := by
  induction fuel generalizing xs with
  | zero => exact (one _ _).mono (by change 1≤8; decide)
  | succ f ih =>
    have t := (one (.repeat m (f+1) xs) k).seq (clean_run m xs (.repeatClean m f xs::k))
    cases h : (clean m xs).1 with
    | true =>
      rw [h] at t
      simp only [repeatSteps,h,if_true]
      apply (t.seq (Within.single _)).mono
      simp only [Nat.mul_add]; omega
    | false =>
      rw [h] at t
      simp only [repeatSteps,h,Bool.false_eq_true,if_false]
      have s := (t.seq (Within.single _)).seq (update_run m xs (.repeatUpdate m f::k))
      apply ((s.seq (Within.single _)).seq (ih (stepBits m xs).1)).mono
      simp only [Nat.mul_add]; omega

theorem repair_run (m : Matrix) (xs : Cities) (k : List Frame) :
    Run (.repair m xs) (.cities (repair m xs).1) k (8*(repair m xs).2) := by
  have l := length_run xs 0 (.repairLen m xs::k)
  simp only [Nat.zero_add] at l
  have t := (one (.repair m xs) k).seq l
  apply ((t.seq (Within.single _)).seq (repeat_run m (lengthBits xs).1 xs k)).mono
  simp only [repair,Nat.mul_add]; omega

theorem guard_run (m : Matrix) {n : Nat} (xs : TourAlgorithm.Tour (List.range n)) (k : List Frame) :
    Run (.guard m n xs.val) (.cities (guarded m xs).1.val) k (8*(guarded m xs).2) := by
  let ids := (rangeFrom 0 n).1
  let out := (repair m xs.val).1
  have a := (one (.guard m n xs.val) k).seq (range_run 0 n (.guardRange m xs.val::k))
  have b := (a.seq (Within.single _)).seq (repair_run m xs.val (.guardRepair xs.val ids::k))
  have c := (b.seq (Within.single _)).seq (permutation_run out ids (.guardPerm xs.val out::k))
  cases h : (permTest out ids).1 with
  | true =>
    rw [h] at c
    simp only [guarded,show (rangeFrom 0 n).1=ids from rfl,show (repair m xs.val).1=out from rfl,h,dif_pos rfl]
    apply (c.seq (Within.single _)).mono
    simp only [Nat.mul_add]; dsimp only [ids,out] at *; omega
  | false =>
    rw [h] at c
    simp only [guarded,show (rangeFrom 0 n).1=ids from rfl,show (repair m xs.val).1=out from rfl,h,
      Bool.false_eq_true,dif_neg (by decide : ¬ false=true)]
    apply (c.seq (Within.single _)).mono
    simp only [Nat.mul_add]; dsimp only [ids,out] at *; omega

/-- Independently stepped repair slot for the public dispatcher. -/
def leaf (n : Nat) : Operational751Dispatch.Leaf (Matrix × TourAlgorithm.Tour (List.range n)) Cities where
  Memory := State
  instruction
    | .inl (m,t) => .inl (.guard m n t.val,[])
    | .inr (.cities out,[]) => .inr out
    | .inr s => .inl (step s)

/-- This discharges the repair call for any signed matrix and any valid
input tour, with one constant independent of labels, bit widths, and size. -/
theorem guarded_call {n : Nat} (m : Matrix) (t : TourAlgorithm.Tour (List.range n)) :
    (leaf n).Call (m,t) (guarded m t).1.val (16*(guarded m t).2) := by
  let wrap : State → (leaf n).Frame := Operational751Dispatch.Port.work
  have copied := OperationalTrace.Within.lift (outer := (leaf n).step) wrap (by
    rintro ⟨ctl,back⟩
    cases ctl <;> cases back <;> first | exact Or.inl rfl | exact Or.inr rfl) (guard_run m t [])
  have h := (Within.single (step := (leaf n).step) (Operational751Dispatch.Port.start (m,t))).seq copied
  apply (h.seq (Within.single _)).mono
  simp only [guarded,Nat.mul_add]; omega

end OperationalRepairMachine
#print axioms OperationalRepairMachine.guard_run
#print axioms OperationalRepairMachine.guarded_call
