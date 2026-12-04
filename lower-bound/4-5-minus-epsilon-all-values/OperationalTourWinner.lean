import OperationalBitsAdd
import OrdinaryTourBitWork

/-! A first-order pointer machine that reads a signed bit matrix, scores
closed walks, and selects the production winner from a catalog. All list,
index and word traversals are explicit transitions. -/
namespace OperationalTourWinner
open OperationalTrace (Within)
open OrdinaryTourBitWork (Matrix read walkBits cycleBits bestBits Winner)
open CenterBitDistances (Number plus lessEq leDigits zero)
open RationalBitPreparation (Word add)
open private entry from OrdinaryTourBitWork
open private zeroSide tie from CenterBitDistances

abbrev Tour := List Nat
abbrev Tours := List Tour

inductive Frame where
  | edge (m : Matrix) (b z : Nat) (bs : Tour)
  | lengthOfTail (e : Number)
  | secondAdd (x y : Word)
  | number (positive : Word)
  | secondCompare (x y : Word)
  | digits (left : Word)
  | singleton (t : Tour)
  | challenger (m : Matrix) (a : Tour)
  | valueOf (a b : Tour) (previous : Number)
  | pick (a b : Tour) (v prev : Number)

inductive Control where
  | row (m : Matrix) (i j : Nat)
  | col (r : List Number) (j : Nat)
  | walk (m : Matrix) (a : Nat) (xs : Tour) (z : Nat)
  | cycle (m : Matrix) (xs : Tour)
  | sum (a b : Number)
  | less (a b : Number)
  | adding (s : OperationalBitsAdd.State)
  | compare (xs ys : Word) (low : Bool)
  | best (m : Matrix) (a : Tour) (ts : Tours)
  | num (z : Number)
  | flag (b : Bool)
  | won (t : Tour) (v : Number)
  | invalid

abbrev State := Control × List Frame

def step : State → State
  | (.row [] _ j,k) => (.col [] j,k)
  | (.row (r::_) 0 j,k) => (.col r j,k)
  | (.row (_::m) (i+1) j,k) => (.row m i j,k)
  | (.col [] _,k) => (.num zero,k)
  | (.col (z::_) 0,k) => (.num z,k)
  | (.col (_::r) (j+1),k) => (.col r j,k)
  | (.walk m a [] z,k) => (.row m a z,k)
  | (.walk m a (b::bs) z,k) => (.row m a b,.edge m b z bs :: k)
  | (.cycle _ [],k) => (.num zero,k)
  | (.cycle m (a::as),k) => (.walk m a as a,k)
  | (.num e,.edge m b z bs :: k) => (.walk m b bs z,.lengthOfTail e :: k)
  | (.num tail,.lengthOfTail e :: k) => (.sum e tail,k)
  | (.sum a b,k) => (.adding (OperationalBitsAdd.start a.pos b.pos false),.secondAdd a.neg b.neg :: k)
  | (.less a b,k) => (.adding (OperationalBitsAdd.start a.pos b.neg false),.secondCompare b.pos a.neg :: k)
  | (.adding (.done p),.secondAdd x y :: k) =>
      (.adding (OperationalBitsAdd.start x y false),.number p :: k)
  | (.adding (.done n),.number p :: k) => (.num ⟨p,n⟩,k)
  | (.adding (.done l),.secondCompare x y :: k) =>
      (.adding (OperationalBitsAdd.start x y false),.digits l :: k)
  | (.adding (.done r),.digits l :: k) => (.compare l r true,k)
  | (.adding s,k) => (.adding (OperationalBitsAdd.step s),k)
  | (.compare [] [] low,k) => (.flag low,k)
  | (.compare (x::xs) [] low,k) => (.compare xs [] (if x then false else low),k)
  | (.compare [] (y::ys) low,k) => (.compare [] ys (if y then true else low),k)
  | (.compare (x::xs) (y::ys) low,k) => (.compare xs ys (if x=y then low else !x),k)
  | (.best m a [],k) => (.cycle m a,.singleton a :: k)
  | (.best m a (b::bs),k) => (.best m b bs,.challenger m a :: k)
  | (.num v,.singleton a :: k) => (.won a v,k)
  | (.won b prev,.challenger m a :: k) => (.cycle m a,.valueOf a b prev :: k)
  | (.num v,.valueOf a b prev :: k) => (.less prev v,.pick a b v prev :: k)
  | (.flag true,.pick a _ v _ :: k) => (.won a v,k)
  | (.flag false,.pick _ b _ prev :: k) => (.won b prev,k)
  | (.num z,[]) => (.num z,[])
  | (.flag b,[]) => (.flag b,[])
  | (.won t v,[]) => (.won t v,[])
  | _ => (.invalid,[])

private abbrev Run (a b : Control) (k l : List Frame) (bound : Nat) :=
  Within step (a,k) (b,l) bound
private theorem next (s : State) : Within step s (step s) 1 := Within.single s
private theorem push (s : State) {t : State} {b : Nat} (h : Within step (step s) t b) :
    Within step s t (1+b) := (next s).seq h

private theorem rows (m : Matrix) (i j : Nat) (k : List Frame) :
    Run (.row m i j) (.col (entry [] m i).1 j) k k (entry [] m i).2 := by
  induction m generalizing i with
  | nil => exact next _
  | cons r rs ih =>
    cases i with
    | zero => exact (next _).mono (by change 1≤2; decide)
    | succ i =>
      apply (push (.row (r::rs) (i+1) j,k) (ih i)).mono
      simp only [entry]; omega

private theorem cols (r : List Number) (j : Nat) (k : List Frame) :
    Run (.col r j) (.num (entry zero r j).1) k k (entry zero r j).2 := by
  induction r generalizing j with
  | nil => exact next _
  | cons z zs ih =>
    cases j with
    | zero => exact (next _).mono (by change 1≤2; decide)
    | succ j =>
      apply (push (.col (z::zs) (j+1),k) (ih j)).mono
      simp only [entry]; omega

theorem read_steps (m : Matrix) (i j : Nat) (k : List Frame) :
    Run (.row m i j) (.num (read m i j).1) k k (read m i j).2 := by
  apply ((rows m i j k).seq (cols _ j k)).mono
  simp only [OrdinaryTourBitWork.read]; omega

private theorem add_steps (xs ys : Word) (k : List Frame) :
    Run (.adding (OperationalBitsAdd.start xs ys false))
      (.adding (.done (add xs ys false).1)) k k (2*(add xs ys false).2) := by
  apply Within.lift (fun s => (Control.adding s,k)) _ (OperationalBitsAdd.metered xs ys false)
  intro s
  cases s with
  | done w => exact Or.inr rfl
  | scan xs ys c rev => exact Or.inl rfl
  | emit rev out => exact Or.inl rfl

theorem sum_steps (a b : Number) (k : List Frame) :
    Run (.sum a b) (.num (plus a b).1) k k (3*(plus a b).2) := by
  have pos := push (.sum a b,k) (add_steps a.pos b.pos (.secondAdd a.neg b.neg :: k))
  have neg := push (.adding (.done (add a.pos b.pos false).1),.secondAdd a.neg b.neg :: k)
    (add_steps a.neg b.neg (.number (add a.pos b.pos false).1 :: k))
  apply ((pos.seq neg).seq (next _)).mono
  simp only [plus]; omega

private theorem right (xs : Word) (b : Bool) : leDigits xs [] b = zeroSide true xs b := by
  cases xs <;> rfl

private theorem compare_steps (xs ys : Word) (low : Bool) (k : List Frame) :
    Run (.compare xs ys low) (.flag (leDigits xs ys low).1) k k (leDigits xs ys low).2 := by
  induction xs generalizing ys low with
  | nil =>
    induction ys generalizing low with
    | nil => exact next _
    | cons y ys ih =>
      apply (push (.compare [] (y::ys) low,k) (ih (if y then true else low))).mono
      simp only [leDigits,zeroSide,Bool.not_false,Bool.not_true]; omega
  | cons x xs ih =>
    cases ys with
    | nil =>
      have g := ih [] (if x then false else low)
      rw [right] at g
      apply (push (.compare (x::xs) [] low,k) g).mono
      simp only [leDigits,zeroSide,Bool.not_false,Bool.not_true]; omega
    | cons y ys =>
      apply (push (.compare (x::xs) (y::ys) low,k) (ih ys (tie x y low))).mono
      simp only [leDigits]; omega

theorem less_steps (a b : Number) (k : List Frame) :
    Run (.less a b) (.flag (lessEq a b).1) k k (3*(lessEq a b).2) := by
  let l := add a.pos b.neg false
  let r := add b.pos a.neg false
  have left := push (.less a b,k) (add_steps a.pos b.neg (.secondCompare b.pos a.neg :: k))
  have right := push (.adding (.done l.1),.secondCompare b.pos a.neg :: k)
    (add_steps b.pos a.neg (.digits l.1 :: k))
  have cmp := push (.adding (.done r.1),.digits l.1 :: k) (compare_steps l.1 r.1 true k)
  apply ((left.seq right).seq cmp).mono
  simp only [lessEq,l,r]; omega

private theorem walk_steps (m : Matrix) (a : Nat) (xs : Tour) (z : Nat) (k : List Frame) :
    Run (.walk m a xs z) (.num (walkBits m a xs z).1) k k (5*(walkBits m a xs z).2) := by
  induction xs generalizing a k with
  | nil =>
    have t := push (.walk m a [] z,k) (read_steps m a z k)
    apply t.mono
    simp only [walkBits,OrdinaryTourBitWork.read]; omega
  | cons b bs ih =>
    let e := read m a b
    let tail := walkBits m b bs z
    have load := push (.walk m a (b::bs) z,k) (read_steps m a b (.edge m b z bs :: k))
    have cont := push (.num e.1,.edge m b z bs :: k) (ih b (.lengthOfTail e.1 :: k))
    have sum := push (.num tail.1,.lengthOfTail e.1 :: k) (sum_steps e.1 tail.1 k)
    apply ((load.seq cont).seq sum).mono
    simp only [walkBits,e,tail]; omega

theorem cycle_steps (m : Matrix) (xs : Tour) (k : List Frame) :
    Run (.cycle m xs) (.num (cycleBits m xs).1) k k (6*(cycleBits m xs).2) := by
  cases xs with
  | nil => exact (next _).mono (by change 1≤6; decide)
  | cons a xs =>
    apply (push (.cycle m (a::xs),k) (walk_steps m a xs a k)).mono
    have pos : 0 < (walkBits m a xs a).2 := by
      cases xs <;> simp only [walkBits,OrdinaryTourBitWork.read] <;> omega
    simp only [cycleBits]; omega

/-- This includes the actual last-to-first matrix lookup and the deterministic
tie rule. Even on malformed matrices the machine returns exactly the same
winner and signed score as the production routine. -/
theorem winner_steps (m : Matrix) (a : Tour) (ts : Tours) (k : List Frame) :
    let t := bestBits (cycleBits m) a ts
    Run (.best m a ts) (.won t.item t.price) k k (8*t.work) := by
  induction ts generalizing a k with
  | nil =>
    have h := push (.best m a [],k) (cycle_steps m a (.singleton a :: k))
    apply (h.seq (next _)).mono
    simp only [bestBits]; omega
  | cons b bs ih =>
    let w := bestBits (cycleBits m) b bs
    let v := cycleBits m a
    have h := push (.best m a (b::bs),k) (ih b (.challenger m a :: k))
    have g := push (.won w.item w.price,.challenger m a :: k) (cycle_steps m a (.valueOf a w.item w.price :: k))
    have j := push (.num v.1,.valueOf a w.item w.price :: k) (less_steps w.price v.1 (.pick a w.item v.1 w.price :: k))
    cases eq : (lessEq w.price v.1).1 <;> rw [eq] at j
    all_goals
      simp only [bestBits,←show bestBits (cycleBits m) b bs = w from rfl,←show cycleBits m a = v from rfl,
        eq,Bool.false_eq_true,if_false,if_true]
      apply ((((h.seq g).seq j).seq (next _))).mono
      dsimp only [w,v] at *; omega

end OperationalTourWinner
#print axioms OperationalTourWinner.cycle_steps
#print axioms OperationalTourWinner.winner_steps
