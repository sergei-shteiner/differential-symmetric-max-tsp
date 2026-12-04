import OperationalTrace
import CenterBitSeed

/-! One cell of the initial cyclic factor. The machine advances through
the prescribed shifts, explicitly compares unary city numbers and counts
hits before producing the occupancy tag. -/
namespace OperationalCenterSeedCell
open OperationalTrace (Within)
open CenterBitReaders (Cell)
open CenterBitDistances (zero)
open private cityEq walk seedCell flag from CenterBitSeed

inductive EqState where
  | test (left right : Nat)
  | done (b : Bool)

def eqStep : EqState → EqState
  | .test 0 0 => .done true
  | .test (a+1) (b+1) => .test a b
  | .test _ _ => .done false
  | .done b => .done b

private theorem compareTrace (a b : Nat) :
    Within eqStep (.test a b) (.done (cityEq a b).1) (cityEq a b).2 := by
  induction a generalizing b with
  | zero => cases b <;> exact (Within.single _).mono (by simp [cityEq])
  | succ a ih =>
    cases b with
    | zero => exact (Within.single _).mono (by simp [cityEq])
    | succ b =>
      have t := (Within.single (step := eqStep) (.test (a+1) (b+1))).seq (ih b)
      simp only [cityEq]; exact t.mono (by omega)

inductive State where
  | descend (fuel pending : Nat)
  | loop (pending city count : Nat)
  | wrap (pending city count : Nat) (sub : EqState)
  | hit (pending city count : Nat) (sub : EqState)
  | done (c : Cell)

def start (d : Nat) : State := .descend d 0
def step (n i j : Nat) : State → State
  | .descend 0 p => .loop p i 0
  | .descend (k+1) p => .descend k (p+1)
  | .loop 0 _ c => .done ⟨zero,flag c⟩
  | .loop (k+1) city c => .wrap k (city+1) c (.test (city+1) n)
  | .wrap k _ c (.done true) => .hit k 0 c (.test j 0)
  | .wrap k city c (.done false) => .hit k city c (.test j city)
  | .wrap k city c sub => .wrap k city c (eqStep sub)
  | .hit k city c (.done true) => .loop k city (c+1)
  | .hit k city c (.done false) => .loop k city c
  | .hit k city c sub => .hit k city c (eqStep sub)
  | .done c => .done c

private theorem walkTrace (n i j d k : Nat) :
    let ref := walk n i j d
    Within (step n i j) (.descend d k) (.loop k ref.city ref.count) (2*ref.work) := by
  induction d generalizing k with
  | zero => exact (Within.single _).mono (by simp [walk])
  | succ d ih =>
    let next := step n i j
    let old := walk n i j d
    let city := old.city+1
    let wrap := cityEq city n
    let move := if wrap.1 then 0 else city
    let hit := cityEq j move
    have a := (Within.single (step := next) (.descend (d+1) k)).seq (ih (k+1))
    have b := Within.lift (outer := next) (State.wrap k city old.count)
      (fun s => by cases s with
        | test _ _ => exact Or.inl rfl
        | done _ => exact Or.inr rfl)
      (compareTrace city n)
    have c := ((a.seq (Within.single (step := next) (.loop (k+1) old.city old.count)))).seq b
    have m : next (.wrap k city old.count (.done wrap.1)) = .hit k move old.count (.test j move) := by
      cases h : wrap.1 <;> simp [next,move,h,step]
    have d := Within.lift (outer := next) (State.hit k move old.count)
      (fun s => by cases s with
        | test _ _ => exact Or.inl rfl
        | done _ => exact Or.inr rfl)
      (compareTrace j move)
    have e : next (.hit k move old.count (.done hit.1)) = .loop k move (if hit.1 then old.count+1 else old.count) := by
      cases h : hit.1 <;> simp [next,h,step]
    have out := ((c.seq (Within.one m)).seq d).seq (Within.one e)
    apply out.mono
    simp only [walk]
    dsimp only [old,city,move,wrap]
    omega

theorem seed_steps {n : Nat} (i j : Fin n) (d : Nat) :
    Within (step n i.val j.val) (start d) (.done (seedCell n d i j).1) (2*(seedCell n d i j).2) := by
  let r := walk n i.val j.val d
  have out := (walkTrace n i.val j.val d 0).seq
    (Within.single (step := step n i.val j.val) (.loop 0 r.city r.count))
  exact out.mono (by simp only [seedCell]; omega)

end OperationalCenterSeedCell
#print axioms OperationalCenterSeedCell.seed_steps
