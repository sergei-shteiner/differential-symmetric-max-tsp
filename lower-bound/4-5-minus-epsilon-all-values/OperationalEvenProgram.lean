import OperationalEvenAssemble
import OperationalFactorCompleted
import OperationalCircuits
import OperationalMatrixReads

/-! All three factor computations, cycle decoding, masking, and the final
choice in the even branch. Only the exterior-candidate routine is supplied. -/
namespace OperationalEvenProgram
open Operational751Dispatch (Leaf Port)
open OperationalTrace (Within)
open OrdinaryTourBitWork (Matrix Fits weights)
open OperationalEvenAssemble (Args Rows Edges Cities Lib)
open TourAlgorithm (Tour)
abbrev Ext := Matrix → Leaf Args Cities
abbrev F := OrdinaryLargeFactorWork.factor
abbrev C := OrdinaryCircuitBitWork.circuitsBits
abbrev G := OrdinaryFiniteMatrix.mask
abbrev O := OrdinaryMaskBitWork.keepOutside
abbrev P := OrdinaryLargeEven.program

def args (n : Nat) (m : Matrix) : Args :=
  let rs := (C (F n 2 m).1).1
  (rs,(F n 1 m).1,(O rs (F n 1 (G m n rs).1).1).1)

inductive State (backend : Ext) (n : Nat) (m : Matrix) where
  | factor (s : OperationalFactorCompleted.State n m)
  | circuits (s : OperationalCircuits.State)
  | matching (rs : Rows) (s : OperationalFactorCompleted.State n m)
  | mask (rs : Rows) (es : Edges) (s : OperationalGridBuild.State (OperationalMatrixReads.leaf (.mask m rs)))
  | masked (rs : Rows) (es : Edges) (g : Matrix) (s : OperationalFactorCompleted.State n g)
  | outside (rs : Rows) (es : Edges) (s : OperationalMatrixReads.State)
  | finish (s : OperationalEvenAssemble.State (backend m) n m)
  | done (t : Tour (List.range n))

def initial (backend : Ext) (n : Nat) (m : Matrix) : State backend n m := .factor (OperationalFactorCompleted.initial n 2 m)
def step {n : Nat} (lib : Lib) (m : Matrix) (backend : Ext) : State backend n m → State backend n m
  | .factor (.done es) => .circuits (OperationalCircuits.initial es)
  | .factor s => .factor (OperationalFactorCompleted.step m s)
  | .circuits (.done rs) => .matching rs (OperationalFactorCompleted.initial n 1 m)
  | .circuits s => .circuits (OperationalCircuits.step s)
  | .matching rs (.done es) => .mask rs es (.rows n 0 n,[])
  | .matching rs s => .matching rs (OperationalFactorCompleted.step m s)
  | .mask rs es (.matrix g,[]) => .masked rs es g (OperationalFactorCompleted.initial n 1 g)
  | .mask rs es s => .mask rs es (OperationalGridBuild.step _ s)
  | .masked rs es _ (.done e) => .outside rs es (.outside rs e,[])
  | .masked rs es g s => .masked rs es g (OperationalFactorCompleted.step g s)
  | .outside rs es (.edges ext,[]) => .finish (OperationalEvenAssemble.initial _ n m (rs,es,ext))
  | .outside rs es s => .outside rs es (OperationalMatrixReads.step s)
  | .finish (.done t) => .done t
  | .finish s => .finish (OperationalEvenAssemble.step lib m _ s)
  | .done t => .done t

private theorem mask_fit (m : Matrix) {n B : Nat} (fit : Fits m n B) (rs : Rows) : Fits (G m n rs).1 n B :=
  (OrdinaryFiniteMatrix.make_spec (OrdinaryMaskBitWork.maskedRead m rs) (OrdinaryTransferMatchings.masked rs (weights m))
    n B _ (fun i hi j hj => OrdinaryMaskBitWork.masked_spec m fit rs i j n rs.length rs.flatten.length
      le_rfl le_rfl hi.le hj.le)).2.1

set_option maxHeartbeats 3000000 in
theorem even_steps (backend : Ext) (lib : Lib) (fixed : lib=OrdinaryInternalRouteWork.patterns 100)
    (n B : Nat) (m : Matrix) (fit : Fits m n B) (u : Nat)
    (ext : let a := args n m
      (backend m).Call a (OrdinaryExteriorBitWork.raw m a.1 a.2.1 a.2.2).1 u) :
    Within (step lib m backend) (initial backend n m) (.done (P n m).1)
      (3*OperationalFactorCompleted.budget n B+14*(P n m).2+u+15) := by
  let st := step (n:=n) lib m backend
  let c := F n 2 m
  let rows := C c.1
  let a := F n 1 m
  let g := G m n rows.1
  let b := F n 1 g.1
  let e := O rows.1 b.1
  let last := OrdinaryLargeEven.finish n m rows.1 a.1 e.1
  have two := Within.lift (outer:=st) State.factor (fun s => by cases s <;> first | exact Or.inr rfl | exact Or.inl rfl)
    (OperationalFactorCompleted.from_matrix n 2 B (Or.inr rfl) m fit)
  have circ := Within.lift (outer:=st) State.circuits (fun s => by cases s <;> first | exact Or.inr rfl | exact Or.inl rfl)
    (OperationalCircuits.run c.1)
  have one := Within.lift (outer:=st) (State.matching rows.1) (fun s => by cases s <;> first | exact Or.inr rfl | exact Or.inl rfl)
    (OperationalFactorCompleted.from_matrix n 1 B (Or.inl rfl) m fit)
  have mask := Within.lift (outer:=st) (State.mask rows.1 a.1) (fun ⟨s,k⟩ => by
    cases s <;> try exact Or.inl rfl
    cases k <;> first | exact Or.inr rfl | exact Or.inl rfl) (OperationalMatrixReads.mask_grid m n rows.1)
  have match2 := Within.lift (outer:=st) (State.masked rows.1 a.1 g.1) (fun s => by cases s <;> first | exact Or.inr rfl | exact Or.inl rfl)
    (OperationalFactorCompleted.from_matrix n 1 B (Or.inl rfl) g.1 (mask_fit m fit rows.1))
  have outside := Within.lift (outer:=st) (State.outside rows.1 a.1) (fun ⟨s,k⟩ => by
    cases s <;> try exact Or.inl rfl
    cases k <;> first | exact Or.inr rfl | exact Or.inl rfl) (OperationalMatrixReads.outside rows.1 b.1 [])
  have finish := Within.lift (outer:=st) State.finish (fun s => by cases s <;> first | exact Or.inr rfl | exact Or.inl rfl)
    (OperationalEvenAssemble.assemble_steps lib fixed n m rows.1 a.1 e.1 (backend m) u ext)
  have x := (two.seq (Within.single (step:=st) (.factor (.done c.1)))).seq circ
  have y := (x.seq (Within.single (step:=st) (.circuits (.done rows.1)))).seq one
  have z := (y.seq (Within.single (step:=st) (.matching rows.1 (.done a.1)))).seq mask
  have i := (z.seq (Within.single (step:=st) (.mask rows.1 a.1 (.matrix g.1,[])))).seq match2
  have j := (i.seq (Within.single (step:=st) (.masked rows.1 a.1 g.1 (.done b.1)))).seq outside
  have k := (j.seq (Within.single (step:=st) (.outside rows.1 a.1 (.edges e.1,[])))).seq finish
  apply (k.seq (Within.single (step:=st) (.finish (.done last.1)))).mono
  let f := OperationalFactorCompleted.budget n B
  change f+1+8*rows.2+1+f+1+7*g.2+1+f+1+2*e.2+1+(14*last.2+u+6)+1 ≤
    3*f+14*(c.2+rows.2+a.2+g.2+b.2+e.2+last.2+8)+u+15
  omega

end OperationalEvenProgram
#print axioms OperationalEvenProgram.even_steps
