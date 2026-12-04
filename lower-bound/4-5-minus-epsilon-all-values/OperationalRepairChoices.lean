import OperationalRepairLists

namespace OperationalRepairMachine
open OperationalTrace (Within)
open OrdinaryTourBitWork (Matrix read bestBits)
open CenterBitDistances (Number lessEq zero)
open OrdinaryRepairBitWork (sign openingBits pickBits)
open OrdinaryFactorLocalInput (join)
open private scanBits peel negClip edges legal from OrdinaryRepairBitWork

theorem scan_run (m : Matrix) (a b : Nat) (xs acc : Cities) (k : List Frame) :
    Run (.scan m a b xs acc) (.opened (scanBits m a b xs acc).1) k (8*(scanBits m a b xs acc).2) := by
  induction xs generalizing a acc k with
  | nil => exact (one _ _).mono (by change 1≤16; decide)
  | cons x xs ih =>
    have t := (one (.scan m a b (x::xs) acc) k).seq (sign_run m a x (.scanTest m a b x xs acc::k))
    cases h : (sign m a x).1 with
    | true =>
      rw [h] at t
      simp only [scanBits,h,if_true]
      have r := (t.seq (Within.single _)).seq (join_run acc [a] (.scanMore m x b xs::k))
      apply ((r.seq (Within.single _)).seq (ih x (join acc [a]).1 k)).mono
      simp only [Nat.mul_add]; omega
    | false =>
      rw [h] at t
      simp only [scanBits,h,Bool.false_eq_true,if_false]
      have r := (t.seq (Within.single _)).seq (join_run xs (b::acc) (.scanOut x a::k))
      apply (r.seq (Within.single _)).mono
      simp only [Nat.mul_add]; omega

theorem opening_run (m : Matrix) (xs : Cities) (k : List Frame) :
    Run (.opening m xs) (.optOpened (openingBits m xs).1) k (8*(openingBits m xs).2) := by
  cases xs with
  | nil => exact (one _ _).mono (by change 1≤8; decide)
  | cons a xs =>
    have t := (one (.opening m (a::xs)) k).seq (peel_run xs (.openLast m a::k))
    cases h : (peel xs).1 with
    | none =>
      rw [h] at t
      simp only [openingBits,h]
      apply (t.seq (Within.single _)).mono
      simp only [Nat.mul_add]; omega
    | some pair =>
      rcases pair with ⟨b,mid⟩
      rw [h] at t
      have g := (t.seq (Within.single _)).seq (sign_run m b a (.openTest m a b mid::k))
      cases cond : (sign m b a).1 with
      | false =>
        rw [cond] at g
        simp only [openingBits,h,cond,Bool.false_eq_true,if_false]
        apply (g.seq (Within.single _)).mono
        simp only [Nat.mul_add]; omega
      | true =>
        rw [cond] at g
        simp only [openingBits,h,cond,if_true]
        have v := (g.seq (Within.single _)).seq (scan_run m a b mid [] (.openSome::k))
        apply (v.seq (Within.single _)).mono
        simp only [Nat.mul_add]; omega

theorem legal_run (m : Matrix) (u v : Nat) (es : List Edge) (k : List Frame) :
    Run (.legal m u v es) (.edgeList (legal m u v es).1) k (8*(legal m u v es).2) := by
  induction es generalizing k with
  | nil => exact (one _ _).mono (by change 1≤8; decide)
  | cons e es ih =>
    have a := (one (.legal m u v (e::es)) k).seq (sign_run m v e.1 (.legalOne m u v e es::k))
    have b := (a.seq (Within.single _)).seq (sign_run m u e.2 (.legalTwo m u v e es (sign m v e.1).1::k))
    cases h : (sign m v e.1).1 && (sign m u e.2).1 with
    | true =>
      have go : step (.flag (sign m u e.2).1,.legalTwo m u v e es (sign m v e.1).1::k) =
          (.legal m u v es,.edgeCons e::k) := by
        change (if (sign m v e.1).1 && (sign m u e.2).1 then _ else _) = _
        simp only [h,if_true,Bool.false_eq_true,if_false]
      have r := (b.seq (Within.one go)).seq (ih (.edgeCons e::k))
      simp only [legal,h,if_true]
      apply (r.seq (Within.single _)).mono
      simp only [Nat.mul_add]; omega
    | false =>
      have go : step (.flag (sign m u e.2).1,.legalTwo m u v e es (sign m v e.1).1::k) =
          (.legal m u v es,k) := by
        change (if (sign m v e.1).1 && (sign m u e.2).1 then _ else _) = _
        simp only [h,if_true,Bool.false_eq_true,if_false]
      simp only [legal,h,Bool.false_eq_true,if_false]
      apply ((b.seq (Within.one go)).seq (ih k)).mono
      simp only [Nat.mul_add]; omega

theorem best_run (m : Matrix) (a : Edge) (es : List Edge) (k : List Frame) :
    let w := bestBits (negClip m) a es
    Run (.best m a es) (.bestEdge w.item w.price) k (8*w.work) := by
  induction es generalizing a k with
  | nil =>
    have s := (one (.best m a []) k).seq (clip_run m a (.bestSingle a::k))
    apply (s.seq (Within.single _)).mono
    simp only [bestBits,Nat.mul_add]; omega
  | cons b es ih =>
    let w := bestBits (negClip m) b es
    let v := negClip m a
    have r := (one (.best m a (b::es)) k).seq (ih b (.bestTail m a::k))
    have t := (r.seq (Within.single _)).seq (clip_run m a (.bestPrice a w.item w.price::k))
    have q := (t.seq (Within.single _)).seq (less_run w.price v.1 (.bestCompare a w.item v.1 w.price::k))
    cases cond : (lessEq w.price v.1).1 with
    | true =>
      rw [cond] at q
      simp only [bestBits,show bestBits (negClip m) b es = w from rfl,
        show negClip m a = v from rfl,cond,if_true]
      apply (q.seq (Within.single _)).mono
      simp only [Nat.mul_add]; dsimp only [v,w] at *; omega
    | false =>
      rw [cond] at q
      simp only [bestBits,show bestBits (negClip m) b es = w from rfl,
        show negClip m a = v from rfl,cond,Bool.false_eq_true,if_false]
      apply (q.seq (Within.single _)).mono
      simp only [Nat.mul_add]; dsimp only [v,w] at *; omega

theorem pick_run (m : Matrix) (u v : Nat) (mid : Cities) (k : List Frame) :
    Run (.pick m u v mid) (.picked (pickBits m u v mid).1) k (8*(pickBits m u v mid).2) := by
  have t := (one (.pick m u v mid) k).seq (edges_run mid (.pickEdges m u v::k))
  have g := (t.seq (Within.single _)).seq (legal_run m u v (edges mid).1 (.pickLegal m::k))
  cases h : (legal m u v (edges mid).1).1 with
  | nil =>
    rw [h] at g
    simp only [pickBits,h]
    apply (g.seq (Within.single _)).mono
    simp only [Nat.mul_add]; omega
  | cons a ts =>
    rw [h] at g
    simp only [pickBits,h]
    have w := (g.seq (Within.single _)).seq (best_run m a ts (.pickBest::k))
    apply (w.seq (Within.single _)).mono
    simp only [Nat.mul_add]; omega

end OperationalRepairMachine
#print axioms OperationalRepairMachine.opening_run
#print axioms OperationalRepairMachine.pick_run
