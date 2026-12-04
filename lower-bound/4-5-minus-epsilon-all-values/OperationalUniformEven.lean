import OperationalTemplates
import OperationalEvenProgram
import OperationalOddParity

/-! Pay for construction of the complete fixed template library inside each
even call. The same program handles every matrix and starts with an empty
setup stack. The only remaining parameter is the exterior-tour machine. -/
namespace OperationalUniformEven
open OperationalTrace (Within)
open Operational751Dispatch (Leaf Port)
open OrdinaryTourBitWork (Matrix Fits weights)
open OrdinaryFallbackLocal (radius)
open TourAlgorithm (Tour)
open OperationalEvenProgram (Ext args)
abbrev P := OrdinaryLargeEven.program
inductive State (backend : Ext) (n : Nat) (m : Matrix) where
  | setup (s : OperationalTemplates.State)
  | computing (lib : OperationalTemplates.Library) (s : OperationalEvenProgram.State backend n m)
  | done (t : Tour (List.range n))

def start (backend : Ext) (n : Nat) (m : Matrix) : State backend n m := .setup (OperationalTemplates.start 100)
def step {n : Nat} (backend : Ext) (m : Matrix) : State backend n m → State backend n m
  | .setup (.library lib,[]) => .computing lib (OperationalEvenProgram.initial backend n m)
  | .setup s => .setup (OperationalTemplates.step s)
  | .computing _ (.done t) => .done t
  | .computing lib s => .computing lib (OperationalEvenProgram.step lib m backend s)
  | .done t => .done t

private theorem join (backend : Ext) (n : Nat) (m : Matrix) (v : Tour (List.range n)) (limit : Nat)
    (work : Within (OperationalEvenProgram.step (OrdinaryInternalRouteWork.patterns 100) m backend)
      (OperationalEvenProgram.initial backend n m) (.done v) limit) :
    Within (step backend m) (start backend n m) (.done v) (OrdinaryTemplateSetup.cost 100+limit+2) := by
  have t := Within.lift (outer:=step (n:=n) backend m) State.setup (by
    rintro ⟨c,k⟩; cases c <;> cases k <;> first | exact Or.inl rfl | exact Or.inr rfl) (OperationalTemplates.run 100)
  have w := Within.lift (outer:=step (n:=n) backend m) (State.computing (OrdinaryInternalRouteWork.patterns 100))
    (by intro s; cases s <;> first | exact Or.inl rfl | exact Or.inr rfl) work
  have z := ((t.seq (Within.single _)).seq w).seq (Within.single _)
  exact z.mono (by omega)

def family (backend : Ext) (n : Nat) : OperationalOddGuess.Even n where
  Memory := Σ m : Matrix,State backend n m
  instruction
    | .inl m => .inl ⟨m,start backend n m⟩
    | .inr ⟨_,.done t⟩ => .inr t
    | .inr ⟨m,s⟩ => .inl ⟨m,step backend m s⟩

private theorem port (backend : Ext) (n : Nat) (m : Matrix) (v : Tour (List.range n)) (work : Nat)
    (trace : Within (step backend m) (start backend n m) (.done v) work) : (family backend n).Call m v (work+2) := by
  have t := Within.lift (outer:=(family backend n).step) (fun s => Port.work ⟨m,s⟩) (by
    intro s; cases s <;> first | exact Or.inl rfl | exact Or.inr rfl) trace
  exact (((Within.single (step:=(family backend n).step) (.start m)).seq t).seq (Within.single _)).mono (by omega)

theorem metered (backend : Ext) (n B : Nat) (m : Matrix) (fit : Fits m n B) (u : Nat)
    (exterior : let a := args n m; (backend m).Call a (OrdinaryExteriorBitWork.raw m a.1 a.2.1 a.2.2).1 u) :
    (family backend n).Call m (P n m).1
      (OrdinaryTemplateSetup.cost 100+(3*OperationalFactorCompleted.budget n B+14*(P n m).2+u+15)+2+2) := by
  exact port backend n m _ _ (join backend n m _ _
    (OperationalEvenProgram.even_steps backend _ rfl n B m fit u exterior))

open private assemble from OrdinaryLargeEven

private theorem raw_le_program (n : Nat) (m : Matrix) :
    let x := args n m
    (OrdinaryExteriorBitWork.raw m x.1 x.2.1 x.2.2).2 ≤ (P n m).2 := by
  let c := OperationalEvenProgram.F n 2 m
  let rs := OperationalEvenProgram.C c.1
  let a := OperationalEvenProgram.F n 1 m
  let g := OperationalEvenProgram.G m n rs.1
  let b := OperationalEvenProgram.F n 1 g.1
  let ext := OperationalEvenProgram.O rs.1 b.1
  let work := (OrdinaryExteriorBitWork.raw m rs.1 a.1 ext.1).2
  have sub : work ≤ (OrdinaryLargeEven.finish n m rs.1 a.1 ext.1).2 := by
    dsimp only [work,OrdinaryLargeEven.finish,assemble]; omega
  change work ≤ c.2+rs.2+a.2+g.2+b.2+ext.2+(OrdinaryLargeEven.finish n m rs.1 a.1 ext.1).2+8
  omega

/-- The exterior interface is relative to the exact source routine. No
validity hypotheses on the arguments are needed by its step interpreter. -/
def ExteriorCosted (backend : Ext) : Prop := ∀ m rs a e,
  (backend m).Call (rs,a,e) (OrdinaryExteriorBitWork.raw m rs a e).1 (18*(OrdinaryExteriorBitWork.raw m rs a e).2+2)

set_option compiler.extract_closed false in
def budget (n B : Nat) := 3*OperationalFactorCompleted.budget n B+32*OrdinaryLargeEven.budget n B+OrdinaryTemplateSetup.cost 100+30

theorem even_time (backend : Ext) (ext : ExteriorCosted backend) :
    OperationalOddParity.EvenTime (family backend) P budget := by
  intro n hn he m B fit sym nn
  let x := args n m
  let raw := (OrdinaryExteriorBitWork.raw m x.1 x.2.1 x.2.2).2
  have out := metered backend n B m fit (18*raw+2) (ext m x.1 x.2.1 x.2.2)
  have charge := (OrdinaryLargeEven.correct n hn he m B fit sym nn).2
  change (P n m).2≤OrdinaryLargeEven.budget n B at charge
  have sub : raw ≤ (P n m).2 := raw_le_program n m
  apply out.mono
  change OrdinaryTemplateSetup.cost 100+(3*OperationalFactorCompleted.budget n B+14*(P n m).2+(18*raw+2)+15)+2+2≤_
  unfold budget; omega

open Differential751Polynomial in
theorem polynomial : Bounded budget := add (add (add
  (multiply (constant 3) OperationalFactorCompleted.bounded) (multiply (constant 32) Differential751Verified.even_bounded))
  (constant (OrdinaryTemplateSetup.cost 100))) (constant 30)
end OperationalUniformEven
#print axioms OperationalUniformEven.metered
#print axioms OperationalUniformEven.even_time
#print axioms OperationalUniformEven.polynomial
