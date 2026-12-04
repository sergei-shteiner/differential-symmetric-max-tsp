import OperationalGridBuild
import OperationalTourWinner

/-! Block membership, masked reads, crossing-edge filtering and odd-order
contraction on a signed bit matrix. Every city comparison peels actual
unary labels. Missing-block sentinels follow the source's owner rule. -/
namespace OperationalMatrixReads
open OperationalTrace (Within)
open Operational751Dispatch (Leaf Port)
open OrdinaryTourBitWork (Matrix read)
open CenterBitDistances (Number zero)
open OrdinaryMaskBitWork (owner sameBlock maskedRead keepOutside)
open OrdinaryParityBitWork (contractRead)
open private contains from OrdinaryMaskBitWork
open private cityEq from OrdinaryTourBitWork
open private port from OrdinaryParityBitWork
abbrev Rows := List (List Nat)
abbrev Edges := List (Nat × Nat)

inductive Frame where
  | more (v : Nat) (xs : List Nat)
  | block (v : Nat) (rs : Rows)
  | succ
  | left (rs : Rows) (b : Nat)
  | right (a : Nat)
  | mask (m : Matrix) (i j : Nat)
  | edge (rs : Rows) (e : Nat×Nat) (es : Edges)
  | keep (e : Nat×Nat) (drop : Bool)
  | portL (m : Matrix) (n h r j : Nat)
  | portR (m : Matrix) (n j : Nat)
  | contractedI (m : Matrix) (n h l r i j : Nat)
  | contractedJ (m : Matrix) (n h l r i j : Nat)
inductive Control where
  | eq (a b : Nat)
  | mem (v : Nat) (xs : List Nat)
  | owner (v : Nat) (rs : Rows)
  | same (rs : Rows) (a b : Nat)
  | masked (m : Matrix) (rs : Rows) (a b : Nat)
  | outside (rs : Rows) (es : Edges)
  | port (m : Matrix) (n h l r j : Nat)
  | contract (m : Matrix) (n h l r i j : Nat)
  | load (sub : OperationalTourWinner.State)
  | idx (a : Nat)
  | bit (b : Bool)
  | value (v : Number)
  | edges (es : Edges)
  | invalid
abbrev State := Control × List Frame

def step : State → State
  | (.eq 0 0,k) => (.bit true,k)
  | (.eq 0 (_+1),k) | (.eq (_+1) 0,k) => (.bit false,k)
  | (.eq (a+1) (b+1),k) => (.eq a b,k)
  | (.mem _ [],k) => (.bit false,k)
  | (.mem v (a::as),k) => (.eq v a,.more v as :: k)
  | (.bit b,.more v as :: k) => if b then (.bit true,k) else (.mem v as,k)
  | (.owner _ [],k) => (.idx 0,k)
  | (.owner v (r::rs),k) => (.mem v r,.block v rs :: k)
  | (.bit b,.block v rs :: k) => if b then (.idx 0,k) else (.owner v rs,.succ :: k)
  | (.idx a,.succ :: k) => (.idx (a+1),k)
  | (.same rs a b,k) => (.owner a rs,.left rs b :: k)
  | (.idx v,.left rs b :: k) => (.owner b rs,.right v :: k)
  | (.idx v,.right u :: k) => (.eq u v,k)
  | (.masked m rs i j,k) => (.same rs i j,.mask m i j :: k)
  | (.bit b,.mask m i j :: k) => if b then (.value zero,k) else (.load (.row m i j,[]),k)
  | (.outside _ [],k) => (.edges [],k)
  | (.outside rs (e::es),k) => (.same rs e.1 e.2,.edge rs e es :: k)
  | (.bit b,.edge rs e es :: k) => (.outside rs es,.keep e b :: k)
  | (.edges out,.keep e drop :: k) => (.edges (if drop then out else e::out),k)
  | (.port m n h l r j,k) => (.eq l j,.portL m n h r j :: k)
  | (.bit b,.portL m n h r j :: k) =>
      if b then (.load (.row m h j,[]),k) else (.eq r j,.portR m n j :: k)
  | (.bit b,.portR m n j :: k) => if b then (.load (.row m n j,[]),k) else (.value zero,k)
  | (.contract m n h l r i j,k) => (.eq h i,.contractedI m n h l r i j :: k)
  | (.bit b,.contractedI m n h l r i j :: k) =>
      if b then (.port m n h l r j,k) else (.eq h j,.contractedJ m n h l r i j :: k)
  | (.bit b,.contractedJ m n h l r i j :: k) =>
      if b then (.port m n h l r i,k) else (.load (.row m i j,[]),k)
  | (.load (.num v,[]),k) => (.value v,k)
  | (.load sub,k) => (.load (OperationalTourWinner.step sub),k)
  | (.bit b,[]) => (.bit b,[])
  | (.idx a,[]) => (.idx a,[])
  | (.value v,[]) => (.value v,[])
  | (.edges es,[]) => (.edges es,[])
  | _ => (.invalid,[])

private abbrev Run (a b : Control) (k : List Frame) (u : Nat) := Within step (a,k) (b,k) u
private abbrev next (s : State) := Within.single (step:=step) s
private theorem push (s : State) {b : State} {u : Nat} (h : Within step (step s) b u) :
    Within step s b (u+1) := Within.enter h

private theorem eq (a b : Nat) (k : List Frame) : Run (.eq a b) (.bit (cityEq a b).1) k (cityEq a b).2 := by
  induction a generalizing b with
  | zero => cases b <;> exact (next _).mono (by change 1≤2; decide)
  | succ a ih =>
    cases b with
    | zero => exact (next _).mono (by change 1≤2; decide)
    | succ b => apply (push (.eq (a+1) (b+1),k) (ih b)).mono; simp only [cityEq]; omega

private theorem load (m : Matrix) (i j : Nat) (k : List Frame) :
    Run (.load (.row m i j,[])) (.value (read m i j).1) k ((read m i j).2+1) := by
  have t := Within.lift (outer:=step) (fun s => (Control.load s,k)) (fun ⟨s,l⟩ => by
    cases s <;> try exact Or.inl rfl
    cases l <;> first | exact Or.inr rfl | exact Or.inl rfl) (OperationalTourWinner.read_steps m i j [])
  exact t.seq (next _)

private theorem mem (v : Nat) (xs : List Nat) (k : List Frame) :
    Run (.mem v xs) (.bit (contains v xs).1) k (contains v xs).2 := by
  induction xs with
  | nil => exact next _
  | cons a xs ih =>
    have t := push (.mem v (a::xs),k) (eq v a (.more v xs :: k))
    cases h : (cityEq v a).1 with
    | true => rw [h] at t; simp only [contains,h,if_true]; apply (t.seq (next _)).mono; omega
    | false =>
      rw [h] at t
      simp only [contains,h,Bool.false_eq_true,if_false]
      apply (t.seq (push (.bit false,.more v xs :: k) ih)).mono; omega

theorem owner_steps (v : Nat) (rs : Rows) (k : List Frame) :
    Run (.owner v rs) (.idx (owner v rs).1) k (owner v rs).2 := by
  induction rs generalizing k with
  | nil => exact next _
  | cons r rs ih =>
    have t := push (.owner v (r::rs),k) (mem v r (.block v rs :: k))
    cases h : (contains v r).1 with
    | true => rw [h] at t; simp only [owner,h,if_true]; apply (t.seq (next _)).mono; omega
    | false =>
      rw [h] at t
      simp only [owner,h,Bool.false_eq_true,if_false]
      have g := push (.bit false,.block v rs :: k) (ih (.succ :: k))
      apply ((t.seq g).seq (next _)).mono; omega

private theorem same (rs : Rows) (a b : Nat) (k : List Frame) :
    Run (.same rs a b) (.bit (sameBlock rs a b).1) k (2*(sameBlock rs a b).2) := by
  let u := (owner a rs).1
  let v := (owner b rs).1
  have x := push (.same rs a b,k) (owner_steps a rs (.left rs b :: k))
  have y := push (.idx u,.left rs b :: k) (owner_steps b rs (.right u :: k))
  have z := push (.idx v,.right u :: k) (eq u v k)
  apply ((x.seq y).seq z).mono; simp only [sameBlock,u,v]; omega

theorem outside (rs : Rows) (es : Edges) (k : List Frame) :
    Run (.outside rs es) (.edges (keepOutside rs es).1) k (2*(keepOutside rs es).2) := by
  induction es generalizing k with
  | nil => exact (next _).mono (by change 1≤2; decide)
  | cons e es ih =>
    let b := (sameBlock rs e.1 e.2).1
    have t := push (.outside rs (e::es),k) (same rs e.1 e.2 (.edge rs e es :: k))
    have g := push (.bit b,.edge rs e es :: k) (ih (.keep e b :: k))
    apply ((t.seq g).seq (next _)).mono; simp only [keepOutside]; omega

private theorem masked (m : Matrix) (rs : Rows) (a b : Nat) (k : List Frame) :
    Run (.masked m rs a b) (.value (maskedRead m rs a b).1) k (3*(maskedRead m rs a b).2) := by
  have t := push (.masked m rs a b,k) (same rs a b (.mask m a b :: k))
  cases h : (sameBlock rs a b).1 with
  | true => rw [h] at t; simp only [maskedRead,h,if_true]; apply (t.seq (next _)).mono; omega
  | false =>
    rw [h] at t
    simp only [maskedRead,h,Bool.false_eq_true,if_false]
    apply (t.seq (push (.bit false,.mask m a b :: k) (load m a b k))).mono; omega

private theorem port_steps (m : Matrix) (n h l r j : Nat) (k : List Frame) :
    Run (.port m n h l r j) (.value (port m n h l r j).1) k (2*(port m n h l r j).2) := by
  have a := push (.port m n h l r j,k) (eq l j (.portL m n h r j :: k))
  cases el : (cityEq l j).1 with
  | true =>
    rw [el] at a
    simp only [port,el,if_true]
    apply (a.seq (push (.bit true,.portL m n h r j :: k) (load m h j k))).mono; omega
  | false =>
    rw [el] at a
    have b := a.seq (push (.bit false,.portL m n h r j :: k) (eq r j (.portR m n j :: k)))
    cases er : (cityEq r j).1 with
    | true =>
      rw [er] at b
      simp only [port,el,er,Bool.false_eq_true,if_false,if_true]
      apply (b.seq (push (.bit true,.portR m n j :: k) (load m n j k))).mono; omega
    | false =>
      rw [er] at b
      simp only [port,el,er,Bool.false_eq_true,if_false]
      apply (b.seq (next _)).mono; omega

private theorem contract (m : Matrix) (n h l r i j : Nat) (k : List Frame) :
    Run (.contract m n h l r i j) (.value (contractRead m n h l r i j).1) k (3*(contractRead m n h l r i j).2) := by
  have a := push (.contract m n h l r i j,k) (eq h i (.contractedI m n h l r i j :: k))
  cases e : (cityEq h i).1 with
  | true =>
    rw [e] at a
    simp only [contractRead,e,if_true]
    apply (a.seq (push (.bit true,.contractedI m n h l r i j :: k) (port_steps m n h l r j k))).mono; omega
  | false =>
    rw [e] at a
    have b := a.seq (push (.bit false,.contractedI m n h l r i j :: k) (eq h j (.contractedJ m n h l r i j :: k)))
    cases f : (cityEq h j).1 with
    | true =>
      rw [f] at b
      simp only [contractRead,e,f,Bool.false_eq_true,if_false,if_true]
      apply (b.seq (push (.bit true,.contractedJ m n h l r i j :: k) (port_steps m n h l r i k))).mono; omega
    | false =>
      rw [f] at b
      simp only [contractRead,e,f,Bool.false_eq_true,if_false]
      apply (b.seq (push (.bit false,.contractedJ m n h l r i j :: k) (load m i j k))).mono; omega

inductive Reader where
  | mask (m : Matrix) (rs : Rows)
  | contract (m : Matrix) (n h l r : Nat)

def leaf (reader : Reader) : Leaf (Nat×Nat) Number where
  Memory := State
  instruction
    | .inl (i,j) => match reader with
      | .mask m rs => .inl (.masked m rs i j,[])
      | .contract m n h l r => .inl (.contract m n h l r i j,[])
    | .inr (.value v,[]) => .inr v
    | .inr sub => .inl (step sub)

private def source (r : Reader) : Nat → Nat → Number × Nat :=
  match r with
  | .mask m rs => maskedRead m rs
  | .contract m n h l r => contractRead m n h l r

private theorem call (r : Reader) (i j : Nat) :
    (leaf r).Call (i,j) (source r i j).1 (5*(source r i j).2) := by
  let liftStep : ∀ s : State, (leaf r).step (.work s) = Port.work (step s) ∨ step s=s := by
    rintro ⟨c,k⟩
    cases c <;> try exact Or.inl rfl
    cases k <;> first | exact Or.inr rfl | exact Or.inl rfl
  cases r with
  | mask m rs =>
    have tr := Within.lift (outer:=(leaf (.mask m rs)).step) Port.work liftStep (masked m rs i j [])
    have full := ((Within.single (step:=(leaf (.mask m rs)).step) (.start (i,j))).seq tr).seq (Within.single _)
    apply full.mono
    dsimp only [source,maskedRead]; split <;> dsimp only <;> omega
  | contract m n h l r =>
    have tr := Within.lift (outer:=(leaf (.contract m n h l r)).step) Port.work liftStep (contract m n h l r i j [])
    have full := ((Within.single (step:=(leaf (.contract m n h l r)).step) (.start (i,j))).seq tr).seq (Within.single _)
    apply full.mono
    dsimp only [source,contractRead]; split <;> dsimp only <;> omega

theorem mask_grid (m : Matrix) (n : Nat) (rs : Rows) :
    let reader := leaf (.mask m rs)
    let out := OrdinaryFiniteMatrix.mask m n rs
    Within (OperationalGridBuild.step reader) (.rows n 0 n,[]) (.matrix out.1,[]) (7*out.2) :=
  OperationalGridBuild.materialize (source (.mask m rs)) _ 5 (call (.mask m rs)) n

theorem contracted_grid (m : Matrix) (n h l r : Nat) :
    let reader := leaf (.contract m n h l r)
    let out := OrdinaryFiniteMatrix.contract m n h l r
    Within (OperationalGridBuild.step reader) (.rows n 0 n,[]) (.matrix out.1,[]) (7*out.2) :=
  OperationalGridBuild.materialize (source (.contract m n h l r)) _ 5 (call (.contract m n h l r)) n

end OperationalMatrixReads
#print axioms OperationalMatrixReads.outside
#print axioms OperationalMatrixReads.mask_grid
#print axioms OperationalMatrixReads.contracted_grid
