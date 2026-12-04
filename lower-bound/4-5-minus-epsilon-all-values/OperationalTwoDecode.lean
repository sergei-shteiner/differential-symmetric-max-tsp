import OperationalTwoPaths

/-! Decode the selected edges into paths and cycles. Inserts process edges in
source order (tail first), starting with one singleton for each city. The
path machine finds both components, reverses and joins paths, or closes a
cycle. The trace theorem also covers malformed edge lists and failed joins. -/
namespace OperationalTwoDecode
open OperationalTrace (Within)
open PathSplice
open OrdinaryColors (Edge Forest)
open TransferCycleClasses (Class)
open OrdinaryFactorDecodeBits (decodeBits)
open private singles insertEdge from OrdinaryFactorDecodeBits
open private cityEq from OrdinaryTourBitWork
open private path from OrdinaryForestFinishWork
open private takeBits finish spliceBits from OrdinaryTravelMoveBitWork
abbrev P := PathSplice.Path Nat
inductive Frame where
  | cons (v : Nat) | initialClass | addEdge (e : Edge)
  | first (e : Edge) (c : Class) | check (e : Edge) (c : Class) (p : P) (tail : Forest)
  | close (tail : Forest) (old : List (List Nat))
  | second (e : Edge) (c : Class) (p : P) | spliced (cycles : List (List Nat))
inductive Control where
  | decode (n : Nat) (es : List Edge) | singles (v n : Nat) | insert (e : Edge) (c : Class)
  | paths (s : OperationalTwoPaths.State) | compare (s : OperationalMatchingPredicates.State)
  | forest (f : Forest) | picked (o : OperationalTwoPaths.Taken) | cities (xs : List Nat)
  | flag (b : Bool) | result (c : Class) | invalid
abbrev State := Control × List Frame
def start (n : Nat) (xs : List Edge) : State := (.decode n xs,[])
private def test (v : Nat) (p : P) : OperationalMatchingPredicates.Expr :=
  .combine .either (.eq v p.first) (.eq v p.last)

def step : State → State
  | (.decode n [],k) => (.singles 0 n,.initialClass::k)
  | (.decode n (e::es),k) => (.decode n es,.addEdge e::k)
  | (.singles _ 0,k) => (.forest [],k)
  | (.singles v (n+1),k) => (.singles (v+1) n,.cons v::k)
  | (.forest f,.cons v::k) => (.forest (.single v::f),k)
  | (.forest f,.initialClass::k) => (.result ⟨f,[]⟩,k)
  | (.result c,.addEdge e::k) => (.insert e c,k)
  | (.insert e c,k) => (.paths (.take e.1 c.paths,[]),.first e c::k)
  | (.paths (.taken o,[]),k) => (.picked o,k)
  | (.paths (.vals xs,[]),k) => (.cities xs,k)
  | (.paths (.forest ps,[]),k) => (.forest ps,k)
  | (.paths s,k) => (.paths (OperationalTwoPaths.step s),k)
  | (.picked none,.first _ c::k) | (.picked none,.second _ c _::k) => (.result c,k)
  | (.picked (some (p,tail)),.first e c::k) => (.compare (.expr (test e.2 p),[]),.check e c p tail::k)
  | (.compare (.flag b,[]),k) => (.flag b,k)
  | (.compare s,k) => (.compare (OperationalMatchingPredicates.step s),k)
  | (.flag true,.check _ c p tail::k) => (.paths (.vertices p,[]),.close tail c.cycles::k)
  | (.cities r,.close tail old::k) => (.result ⟨tail,r::old⟩,k)
  | (.flag false,.check e c p tail::k) => (.paths (.take e.2 tail,[]),.second e c p::k)
  | (.picked (some (q,rest)),.second e c p::k) => (.paths (.splice e.1 e.2 p q rest,[]),.spliced c.cycles::k)
  | (.forest f,.spliced old::k) => (.result ⟨f,old⟩,k)
  | (.result c,[]) => (.result c,[])
  | _ => (.invalid,[])
private abbrev Run (a b : Control) (k : List Frame) (u : Nat) := Within step (a,k) (b,k) u
private abbrev one (s : State) := Within.single (step:=step) s

private theorem sub {a b : OperationalTwoPaths.State} {u : Nat} (k : List Frame)
    (t : Within OperationalTwoPaths.step a b u) : Run (.paths a) (.paths b) k u := by
  apply Within.lift (fun s => (Control.paths s,k)) _ t
  rintro ⟨c,l⟩; cases c <;> cases l <;> first | exact Or.inl rfl | exact Or.inr rfl

private theorem took (v : Nat) (f : Forest) (k : List Frame) :
    Run (.paths (.take v f,[])) (.picked (takeBits v f).1) k (2*(takeBits v f).2+1) :=
  (sub k (OperationalTwoPaths.take_steps v f [])).seq (one _)
private theorem vertices (p : P) (k : List Frame) :
    Run (.paths (.vertices p,[])) (.cities (path p).1) k ((path p).2+1) :=
  (sub k (OperationalTwoPaths.vertices_steps p [])).seq (one _)
private theorem splice (a b : Nat) (p q : P) (f : Forest) (k : List Frame) :
    Run (.paths (.splice a b p q f,[])) (.forest (spliceBits a b p q f).1) k ((spliceBits a b p q f).2+1) :=
  (sub k (OperationalTwoPaths.splice_steps a b p q f [])).seq (one _)
private theorem tested (v : Nat) (p : P) (k : List Frame) :
    Run (.compare (.expr (test v p),[])) (.flag ((cityEq v p.first).1||(cityEq v p.last).1)) k
      ((cityEq v p.first).2 + (cityEq v p.last).2 + 3 + 1) := by
  have t := Within.lift (outer:=step) (fun s => (Control.compare s,k)) (by
    rintro ⟨c,l⟩; cases c <;> cases l <;> first | exact Or.inl rfl | exact Or.inr rfl)
    (OperationalMatchingPredicates.run (test v p) [])
  exact t.seq (one _)

private theorem seed (v n : Nat) (k : List Frame) : Run (.singles v n) (.forest (singles v n).1) k (singles v n).2 := by
  induction n generalizing v k with
  | zero => exact one _
  | succ n ih =>
    apply (((one (.singles v (n+1),k)).seq (ih (v+1) (.cons v::k))).seq (one _)).mono
    simp only [singles]; omega

private theorem insert (e : Edge) (c : Class) (k : List Frame) :
    Run (.insert e c) (.result (insertEdge e c).1) k (4*(insertEdge e c).2) := by
  have t := (one (.insert e c,k)).seq (took e.1 c.paths (.first e c::k))
  cases h : (takeBits e.1 c.paths).1 with
  | none =>
    rw [h] at t
    simp only [insertEdge,h]
    apply (t.seq (one _)).mono; omega
  | some hit =>
    rcases hit with ⟨p,tail⟩
    rw [h] at t
    have g := (t.seq (one _)).seq (tested e.2 p (.check e c p tail::k))
    cases yes : (cityEq e.2 p.first).1 || (cityEq e.2 p.last).1 with
    | true =>
      rw [yes] at g
      have z := (g.seq (one _)).seq (vertices p (.close tail c.cycles::k))
      simp only [insertEdge,h,yes,if_true]
      apply (z.seq (one _)).mono; omega
    | false =>
      rw [yes] at g
      have z := (g.seq (one _)).seq (took e.2 tail (.second e c p::k))
      simp only [insertEdge,h,yes,Bool.false_eq_true,if_false,finish]
      cases b : (takeBits e.2 tail).1 with
      | none =>
        rw [b] at z
        apply (z.seq (one _)).mono; dsimp only; omega
      | some qr =>
        rcases qr with ⟨q,rest⟩
        rw [b] at z
        have s := (z.seq (one _)).seq (splice e.1 e.2 p q rest (.spliced c.cycles::k))
        apply (s.seq (one _)).mono; dsimp only; omega

private theorem decode (n : Nat) (es : List Edge) (k : List Frame) :
    Run (.decode n es) (.result (decodeBits n es).1) k (4*(decodeBits n es).2) := by
  induction es generalizing k with
  | nil =>
    apply (((one (.decode n [],k)).seq (seed 0 n (.initialClass::k))).seq (one _)).mono
    simp only [decodeBits]; omega
  | cons e es ih =>
    have t := (one (.decode n (e::es),k)).seq (ih (.addEdge e::k))
    apply ((t.seq (one _)).seq (insert e (decodeBits n es).1 k)).mono
    simp only [decodeBits]; omega

theorem run (n : Nat) (es : List Edge) : Within step (start n es) (.result (decodeBits n es).1,[]) (4*(decodeBits n es).2) :=
  decode n es []
end OperationalTwoDecode
#print axioms OperationalTwoDecode.run
