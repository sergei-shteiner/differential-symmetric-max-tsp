import OperationalExact751
import OperationalResidualTables
import OperationalRepairGuarded

/-! Composition with two remaining implementations. Potentials and the ordinary
tour are the only externally supplied results here. All other steps, including
the signed repair and the two residual tables, use closed machines. -/
namespace Operational751Remaining
open OperationalTrace (Within)
open OrdinaryTourBitWork (Matrix)
open OrdinaryRationalExactWork (Input Represents payload prepare)
open CenterBitDistances (Number)
open TourAlgorithm (Tour capacity cutoff)
open Differential751Program (parameter)
open Operational751Dispatch (Leaf Port)
open CenterResidualGrids (materialize raw clip)
open RationalInput (Instance score shortest longest)
open private below from Differential751Program

abbrev Center := (n : Nat) → Leaf (Input n) (List Number)
abbrev Ordinary := (n : Nat) → Leaf Matrix (Tour (List.range n))

inductive GridState (center : Center) (n : Nat) where
  | preparing (data : Input n) (s : OperationalBitsPrepare.State n)
  | centering (m : Matrix) (s : (center n).Frame)
  | building (s : OperationalResidualTables.State)
  | done (signed clipped : Matrix)

def gridStep (center : Center) {n : Nat} : GridState center n → GridState center n
  | .preparing data (.done m) => .centering m (.start data)
  | .preparing data s => .preparing data (OperationalBitsPrepare.step s)
  | .centering m (.returned p) => .building (.beginGrids ⟨m,p⟩ n,[])
  | .centering m s => .centering m ((center n).step s)
  | .building (.done r c,[]) => .done r c
  | .building s => .building (OperationalResidualTables.step s)
  | .done r c => .done r c

def grid (center : Center) (n : Nat) : Leaf (Input n) (Matrix × Matrix) where
  Memory := GridState center n
  instruction
    | .inl data => .inl (.preparing data (OperationalBitsPrepare.start data))
    | .inr (.done r c) => .inr (r,c)
    | .inr s => .inl (gridStep center s)

private abbrev grids {n} (data : Input n) := CenterResidualGrids.program data (capacity parameter)
private abbrev potential {n} (data : Input n) := CenterRationalProgram.run data (capacity parameter)
private abbrev ordinaryTour (n : Nat) (m : Matrix) :=
  OrdinaryLargeParity.program OrdinaryLargeEven.program n m

theorem grid_call (center : Center) {n : Nat} (data : Input n) (u : Nat)
    (pot : (center n).Call data (potential data).1.1 u) :
    (grid center n).Call data ((grids data).1.signed,(grids data).1.clipped)
      ((16+u)*(grids data).2) := by
  let m := (prepare data).1
  let p := (potential data).1.1
  let src : CenterResidualGrids.Source := ⟨m,p⟩
  let r := materialize n (raw src)
  let c := materialize n (fun i j => clip (raw src i j))
  have a := Within.lift (outer:=gridStep center) (GridState.preparing data)
    (fun s => by cases s <;> first | exact Or.inr rfl | exact Or.inl rfl)
    (OperationalBitsPrepare.prepare_steps data)
  have b := Within.lift (outer:=gridStep center) (GridState.centering m)
    (fun s => by cases s <;> first | exact Or.inr rfl | exact Or.inl rfl) pot
  have t := Within.lift (outer:=gridStep center) (GridState.building (n:=n))
    (fun ⟨s,k⟩ => by
      cases s <;> try exact Or.inl rfl
      cases k <;> first | exact Or.inl rfl | exact Or.inr rfl)
    (OperationalResidualTables.tables src n)
  have x := (a.seq (Within.single (step:=gridStep center) (.preparing data (.done m)))).seq b
  have y := (x.seq (Within.single (step:=gridStep center) (.centering m (.returned p)))).seq t
  have z := y.seq (Within.single (step:=gridStep center (n:=n)) (.building (.done r.1 c.1,[])))
  have run := Within.lift (outer:=(grid center n).step) Port.work
    (fun s => by cases s <;> first | exact Or.inl rfl | exact Or.inr rfl) z
  have call := ((Within.single (step:=(grid center n).step) (.start data)).seq run).seq
    (Within.single (step:=(grid center n).step) (.work (.done r.1 c.1)))
  apply call.mono
  change 1 + (5*(prepare data).2+1+u+1+(5*(r.2+c.2)+3)+1)+1 ≤
    (16+u)*((prepare data).2+(potential data).2+2+r.2+c.2+3)
  rw [Nat.add_mul]
  have pay : u ≤ u*((prepare data).2+(potential data).2+2+r.2+c.2+3) :=
    Nat.le_mul_of_pos_right _ (by omega)
  omega

def parts (center : Center) (ordinary : Ordinary) : Operational751Dispatch.Parts where
  small := OperationalExact751.leaf
  grid := grid center
  ordinary := ordinary
  repair := OperationalRepairMachine.leaf

private theorem ordinary_pos (n : Nat) (m : Matrix) : 0 < (ordinaryTour n m).2 := by
  unfold ordinaryTour OrdinaryLargeParity.program
  dsimp only
  split
  · omega
  · cases n <;> dsimp only <;> omega

/-- Only the two indicated calls are assumed. In particular their step
budgets may depend polynomially on input length without being proportional
to the corresponding returned charges. -/
theorem conditional_polynomial (center : Center) (ordinary : Ordinary) (B d : Nat)
    (remaining : ∀ {n : Nat} (data : Input n) (w : Instance n),
      Represents data w → (∀ i j, w i j = w j i) →
      (below n (cutoff parameter)).1 = false →
      let u := B*(payload data+1)^d
      (center n).Call data (potential data).1.1 u ∧
        (ordinary n).Call (grids data).1.clipped (ordinaryTour n (grids data).1.clipped).1 u) :
    ∃ K e : Nat, ∀ {n : Nat} (data : Input n) (w : Instance n),
      Represents data w → (∀ i j, w i j = w j i) →
      let out := (Differential751Verified.run data).1
      out.Perm (List.range n) ∧ score w (shortest w).val +
        (751/1000 : ℚ)*(score w (longest w).val-score w (shortest w).val) ≤ score w out ∧
      Within (Operational751Dispatch.step (parts center ordinary))
        (Operational751Dispatch.initial (parts center ordinary) data) (.done out)
        (K*(payload data+1)^e) := by
  obtain ⟨A,k,ok⟩ := Differential751Verified.verified
  refine ⟨(16+B)*A,d+k,?_⟩
  intro n data w valid sym
  obtain ⟨tour,quality,charge⟩ := ok data w valid sym
  let u := B*(payload data+1)^d
  have calls : Operational751Dispatch.Calls (parts center ordinary) data (16+u) := by
    constructor
    · intro _
      exact (OperationalExact751.call data).mono (Nat.mul_le_mul_right _ (by omega))
    · intro h
      exact grid_call center data u (remaining data w valid sym h).1
    · intro h
      have pay : u ≤ u*(ordinaryTour n (grids data).1.clipped).2 :=
        Nat.le_mul_of_pos_right _ (ordinary_pos ..)
      apply ((remaining data w valid sym h).2).mono
      change u ≤ (16+u)*(ordinaryTour n (grids data).1.clipped).2
      rw [Nat.add_mul]; omega
    · intro _
      exact (OperationalRepairMachine.guarded_call _ _).mono (Nat.mul_le_mul_right _ (by omega))
  have ev := Operational751Dispatch.within_public _ data (16+u) (by omega) calls
  refine ⟨tour,quality,ev.mono ?_⟩
  have one : 1 ≤ (payload data+1)^d := Nat.one_le_pow _ _ (by omega)
  have h : 16+u ≤ (16+B)*(payload data+1)^d := by
    have := Nat.mul_le_mul_left 16 one
    dsimp only [u]; rw [Nat.add_mul]; omega
  have prod := Nat.mul_le_mul h charge
  rw [pow_add]
  exact prod.trans (le_of_eq (by ring))

end Operational751Remaining
#print axioms Operational751Remaining.grid_call
#print axioms Operational751Remaining.conditional_polynomial
