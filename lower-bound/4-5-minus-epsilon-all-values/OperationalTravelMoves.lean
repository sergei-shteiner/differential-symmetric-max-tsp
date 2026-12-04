import OperationalTwoPaths

/-! Apply the ordered left-first choice and update a batch of transfer
triples. Path extraction and orientation run in the factor decoder's
first-order path machine. -/
namespace OperationalTravelMoves
open OperationalTrace (Within)
open OrdinaryColors (Forest Edge)
open OrdinaryTransferMoves (Move Triple)
open OrdinaryTravelMoveBitWork (chooseBits runBits)
open private takeBits spliceBits finish from OrdinaryTravelMoveBitWork
abbrev P := PathSplice.Path Nat
abbrev Pick := Option (Bool × Forest)

inductive Frame where
  | finish (a b : Nat) (p : P) (side : Bool)
  | side (side : Bool)
  | left (a b c : Nat)
  | right (a c : Nat) (p : P) (tail : Forest)
  | proceed (t : Triple) (ts : List Triple)
  | link (e : Edge)
inductive Control where
  | choose (a b c : Nat) (f : Forest)
  | finish (a b : Nat) (p : P) (tail : Forest) (side : Bool)
  | path (s : OperationalTwoPaths.State)
  | taken (q : Option (P × Forest))
  | forest (f : Forest)
  | picked (p : Pick)
  | run (f : Forest) (ts : List Triple)
  | moved (m : Option Move)
  | invalid
abbrev State := Control × List Frame

def step : State → State
  | (.choose a b c f,k) => (.path (.take a f,[]),.left a b c::k)
  | (.finish a b p tail side,k) => (.path (.take b tail,[]),.finish a b p side::k)
  | (.path (.taken q,[]),k) => (.taken q,k)
  | (.path (.forest f,[]),k) => (.forest f,k)
  | (.path s,k) => (.path (OperationalTwoPaths.step s),k)
  | (.taken none,.finish _ _ _ _::k) | (.taken none,.left _ _ _::k) => (.picked none,k)
  | (.taken (some (q,rest)),.finish a b p side::k) => (.path (.splice a b p q rest,[]),.side side::k)
  | (.forest f,.side side::k) => (.picked (some (side,f)),k)
  | (.taken (some (p,tail)),.left a b c::k) => (.finish a b p tail true,.right a c p tail::k)
  | (.picked none,.right a c p tail::k) => (.finish a c p tail false,k)
  | (.picked (some out),.right _ _ _ _::k) => (.picked (some out),k)
  | (.run f [],k) => (.moved (some ⟨f,[]⟩),k)
  | (.run f (t::ts),k) => (.choose t.city t.left t.right f,.proceed t ts::k)
  | (.picked none,.proceed _ _::k) => (.moved none,k)
  | (.picked (some (side,f)),.proceed t ts::k) => (.run f ts,.link (t.city,if side then t.left else t.right)::k)
  | (.moved m,.link e::k) => (.moved (m.map (fun v => ⟨v.out,e::v.links⟩)),k)
  | (.picked z,[]) => (.picked z,[])
  | (.moved m,[]) => (.moved m,[])
  | _ => (.invalid,[])

private abbrev one (s : State) := Within.single (step:=step) s
private abbrev Run (a b : Control) (k : List Frame) (u : Nat) := Within step (a,k) (b,k) u

private theorem path {a b : OperationalTwoPaths.State} {u : Nat}
    (h : Within OperationalTwoPaths.step a b u) (k : List Frame) :
    Within step (.path a,k) (.path b,k) u :=
  Within.lift (fun s => (Control.path s,k))
    (by intro ⟨c,l⟩; cases c <;> cases l <;> first | exact Or.inl rfl | exact Or.inr rfl) h

private theorem finishing (a b : Nat) (p : P) (fs : Forest) (side : Bool) (k : List Frame) :
    Run (.finish a b p fs side) (.picked (finish a b p fs side).1) k (3*(finish a b p fs side).2) := by
  have t := (one (.finish a b p fs side,k)).seq (path (OperationalTwoPaths.take_steps b fs []) _)
  have f := t.seq (one (.path (.taken (takeBits b fs).1,[]),.finish a b p side::k))
  cases z : (takeBits b fs).1 with
  | none => rw [z] at f; simp only [finish,z]; exact (f.seq (one _)).mono (by omega)
  | some qr =>
    obtain ⟨q,rest⟩ := qr
    rw [z] at f
    have s := path (OperationalTwoPaths.splice_steps a b p q rest []) (.side side::k)
    have h := ((((f.seq (one _)).seq s).seq (one _)).seq (one _))
    simp only [finish,z]; exact h.mono (by omega)

theorem choice (a b c : Nat) (f : Forest) (k : List Frame) :
    Run (.choose a b c f) (.picked (chooseBits a b c f).1) k (4*(chooseBits a b c f).2) := by
  have t := (one (.choose a b c f,k)).seq (path (OperationalTwoPaths.take_steps a f []) _)
  have p := t.seq (one (.path (.taken (takeBits a f).1,[]),.left a b c::k))
  cases z : (takeBits a f).1 with
  | none => rw [z] at p; simp only [chooseBits,z]; exact (p.seq (one _)).mono (by omega)
  | some qr =>
    obtain ⟨q,rest⟩ := qr
    rw [z] at p
    have left := (p.seq (one _)).seq (finishing a b q rest true (.right a c q rest::k))
    cases h : (finish a b q rest true).1 with
    | none =>
      rw [h] at left; simp only [chooseBits,z,h]
      exact ((left.seq (one _)).seq (finishing a c q rest false k)).mono (by omega)
    | some out =>
      rw [h] at left; simp only [chooseBits,z,h]
      exact (left.seq (one _)).mono (by omega)

theorem run (f : Forest) (ts : List Triple) (k : List Frame) :
    Run (.run f ts) (.moved (runBits f ts).1) k (4*(runBits f ts).2) := by
  induction ts generalizing f k with
  | nil => exact (one _).mono (by decide : 1 ≤ 4*3)
  | cons t ts ih =>
    have p := (one (.run f (t::ts),k)).seq (choice t.city t.left t.right f (.proceed t ts::k))
    cases z : (chooseBits t.city t.left t.right f).1 with
    | none => rw [z] at p; simp only [runBits,z]; exact (p.seq (one _)).mono (by omega)
    | some qr =>
      obtain ⟨side,g⟩ := qr
      rw [z] at p; simp only [runBits,z]
      let e : Edge := (t.city,if side then t.left else t.right)
      have x := (p.seq (one _)).seq (ih g (.link e::k))
      have ret : step (.moved (runBits g ts).1,.link e::k) =
          (.moved ((runBits g ts).1.map fun v => ⟨v.out,e::v.links⟩),k) := by
        cases h : (runBits g ts).1 <;> rfl
      exact (x.seq (Within.one ret)).mono (by omega)

end OperationalTravelMoves
#print axioms OperationalTravelMoves.run
