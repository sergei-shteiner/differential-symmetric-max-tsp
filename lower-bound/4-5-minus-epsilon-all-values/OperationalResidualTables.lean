import CenterResidualGrids
import OperationalTourWinner

/-! Materialize both residual grids from the doubled input matrix and the
center's potential vector. Each step reads boundedly many constructor
fields. Matrix accesses and signed arithmetic execute their own steps. -/
namespace OperationalResidualTables
open OperationalTrace (Within)
open CenterResidualGrids (Source raw clip materialize)
open CenterBitDistances (Number zero negate plus lessEq)
open OrdinaryTourBitWork (Matrix read)
open private entry from OrdinaryTourBitWork
open private tabulate from OrdinaryRationalExactWork

inductive Frame where
  | price (s : Source) (i j : Nat)
  | potentialA (ps : List Number) (j : Nat) (w : Number)
  | potentialB (w a : Number)
  | firstSum (b : Number)
  | applyClip
  | clipped (r : Number)
  | column (s : Source) (mode : Bool) (i j left : Nat)
  | cell (value : Number)
  | row (s : Source) (mode : Bool) (n i left : Nat)
  | prependRow (r : List Number)
  | signedGrid (s : Source) (n : Nat)
  | clippedGrid (r : Matrix)

inductive Control where
  | basic (s : OperationalTourWinner.State)
  | lookup (ps : List Number) (i : Nat)
  | amount (a : Number)
  | truth (b : Bool)
  | raw (s : Source) (i j : Nat)
  | cell (s : Source) (mode : Bool) (i j : Nat)
  | cols (s : Source) (mode : Bool) (i j left : Nat)
  | rows (s : Source) (mode : Bool) (n i left : Nat)
  | line (r : List Number)
  | table (m : Matrix)
  | beginGrids (s : Source) (n : Nat)
  | done (signed clipped : Matrix)
  | invalid

abbrev State := Control × List Frame

def step : State → State
  | (.basic (.num a,[]),k) => (.amount a,k)
  | (.basic (.flag b,[]),k) => (.truth b,k)
  | (.basic s,k) => (.basic (OperationalTourWinner.step s),k)
  | (.lookup [] _,k) => (.amount zero,k)
  | (.lookup (p::_) 0,k) => (.amount p,k)
  | (.lookup (_::ps) (i+1),k) => (.lookup ps i,k)
  | (.raw s i j,k) => (.basic (.row s.doubled i j,[]),.price s i j :: k)
  | (.amount w,.price s i j :: k) => (.lookup s.potentials i,.potentialA s.potentials j w :: k)
  | (.amount a,.potentialA ps j w :: k) => (.lookup ps j,.potentialB w a :: k)
  | (.amount b,.potentialB w a :: k) => (.basic (.sum w (negate a),[]),.firstSum b :: k)
  | (.amount t,.firstSum b :: k) => (.basic (.sum t (negate b),[]),k)
  | (.cell s false i j,k) => (.raw s i j,k)
  | (.cell s true i j,k) => (.raw s i j,.applyClip :: k)
  | (.amount r,.applyClip :: k) => (.basic (.less zero r,[]),.clipped r :: k)
  | (.truth b,.clipped r :: k) => (.amount (if b then r else zero),k)
  | (.cols _ _ _ _ 0,k) => (.line [],k)
  | (.cols s mode i j (l+1),k) => (.cell s mode i j,.column s mode i (j+1) l :: k)
  | (.amount a,.column s mode i j l :: k) => (.cols s mode i j l,.cell a :: k)
  | (.line r,.cell a :: k) => (.line (a::r),k)
  | (.rows _ _ _ _ 0,k) => (.table [],k)
  | (.rows s mode n i (l+1),k) => (.cols s mode i 0 n,.row s mode n (i+1) l :: k)
  | (.line r,.row s mode n i l :: k) => (.rows s mode n i l,.prependRow r :: k)
  | (.table m,.prependRow r :: k) => (.table (r::m),k)
  | (.beginGrids s n,k) => (.rows s false n 0 n,.signedGrid s n :: k)
  | (.table m,.signedGrid s n :: k) => (.rows s true n 0 n,.clippedGrid m :: k)
  | (.table c,.clippedGrid r :: k) => (.done r c,k)
  | (.done r c,k) => (.done r c,k)
  | _ => (.invalid,[])

private abbrev Run (a b : Control) (k l : List Frame) (u : Nat) := Within step (a,k) (b,l) u
private abbrev next (s : State) := Within.single (step:=step) s
private theorem push (s : State) {b : State} {u : Nat} (h : Within step (step s) b u) :
    Within step s b (u+1) := Within.enter h

private theorem basic {a b : OperationalTourWinner.State} {u : Nat} (k : List Frame)
    (trace : Within OperationalTourWinner.step a b u) :
    Run (.basic a) (.basic b) k k u :=
  Within.lift (fun t => (Control.basic t,k)) (fun ⟨s,l⟩ => by
    cases s <;> try exact Or.inl rfl
    all_goals cases l <;> try exact Or.inl rfl
    all_goals first | exact Or.inr rfl | next b => cases b <;> exact Or.inr rfl) trace

private theorem lookup (ps : List Number) (i : Nat) (k : List Frame) :
    Run (.lookup ps i) (.amount (entry zero ps i).1) k k (entry zero ps i).2 := by
  induction ps generalizing i with
  | nil => exact next _
  | cons p ps ih =>
    cases i with
    | zero => exact (next _).mono (by change 1 ≤ 2; decide)
    | succ i => exact (push (.lookup (p::ps) (i+1),k) (ih i)).mono (by simp only [entry]; omega)

private theorem loadCell (s : Source) (i j : Nat) (k : List Frame) :
    Run (.raw s i j) (.amount (raw s i j).1) k k (4*(raw s i j).2) := by
  let w := (read s.doubled i j).1
  let a := (entry zero s.potentials i).1
  let b := (entry zero s.potentials j).1
  let t := (plus w (negate a)).1
  let r := (plus t (negate b)).1
  have v := push (.raw s i j,k) (basic (.price s i j :: k)
    (OperationalTourWinner.read_steps s.doubled i j []))
  have va := (v.seq (next (.basic (.num w,[]),.price s i j :: k))).seq
    (push (.amount w,.price s i j :: k) (lookup s.potentials i (.potentialA s.potentials j w :: k)))
  have vb := va.seq (push (.amount a,.potentialA s.potentials j w :: k)
    (lookup s.potentials j (.potentialB w a :: k)))
  have l := vb.seq (push (.amount b,.potentialB w a :: k)
    (basic (.firstSum b :: k) (OperationalTourWinner.sum_steps w (negate a) [])))
  have l' := l.seq (next (.basic (.num t,[]),.firstSum b :: k))
  have last := l'.seq (push (.amount t,.firstSum b :: k)
    (basic k (OperationalTourWinner.sum_steps t (negate b) [])))
  apply (last.seq (next (.basic (.num r,[]),k))).mono
  simp only [raw,w,a,b,t,r]; omega

private def price (s : Source) (mode : Bool) (i j : Nat) :=
  if mode then clip (raw s i j) else raw s i j

private theorem cell (s : Source) (mode : Bool) (i j : Nat) (k : List Frame) :
    Run (.cell s mode i j) (.amount (price s mode i j).1) k k (5*(price s mode i j).2) := by
  let r := (raw s i j).1
  cases mode with
  | false =>
    apply (push (.cell s false i j,k) (loadCell s i j k)).mono
    simp only [price,Bool.false_eq_true,if_false,raw]; omega
  | true =>
    have v := push (.cell s true i j,k) (loadCell s i j (.applyClip :: k))
    have c := v.seq (push (.amount r,.applyClip :: k)
      (basic (.clipped r :: k) (OperationalTourWinner.less_steps zero r [])))
    let b := (lessEq zero r).1
    apply ((c.seq (next (.basic (.flag b,[]),.clipped r :: k))).seq
      (next (.truth b,.clipped r :: k))).mono
    simp only [price,if_true,clip,r]; omega

private theorem cols (s : Source) (mode : Bool) (i j l : Nat) (k : List Frame) :
    let row := tabulate (price s mode i) j l
    Run (.cols s mode i j l) (.line row.1) k k (5*row.2) := by
  induction l generalizing j k with
  | zero => exact (next _).mono (by change 1 ≤ 5; decide)
  | succ l ih =>
    let a := (price s mode i j).1
    let r := (tabulate (price s mode i) (j+1) l).1
    have head := push (.cols s mode i j (l+1),k) (cell s mode i j (.column s mode i (j+1) l :: k))
    have tail := push (.amount a,.column s mode i (j+1) l :: k) (ih (j+1) (.cell a :: k))
    apply ((head.seq tail).seq (next (.line r,.cell a :: k))).mono
    simp only [tabulate]; omega

private theorem rows (s : Source) (mode : Bool) (n i l : Nat) (k : List Frame) :
    let grid := tabulate (fun j => tabulate (price s mode j) 0 n) i l
    Run (.rows s mode n i l) (.table grid.1) k k (5*grid.2) := by
  induction l generalizing i k with
  | zero => exact (next _).mono (by change 1 ≤ 5; decide)
  | succ l ih =>
    let row := (tabulate (price s mode i) 0 n).1
    let grid := (tabulate (fun j => tabulate (price s mode j) 0 n) (i+1) l).1
    have head := push (.rows s mode n i (l+1),k) (cols s mode i 0 n (.row s mode n (i+1) l :: k))
    have tail := push (.line row,.row s mode n (i+1) l :: k) (ih (i+1) (.prependRow row :: k))
    apply ((head.seq tail).seq (next (.table grid,.prependRow row :: k))).mono
    simp only [tabulate]; omega

theorem tables (s : Source) (n : Nat) :
    let r := materialize n (raw s)
    let c := materialize n (fun i j => clip (raw s i j))
    Within step (.beginGrids s n,[]) (.done r.1 c.1,[]) (5*(r.2+c.2)+3) := by
  let r := (materialize n (raw s)).1
  let c := (materialize n (fun i j => clip (raw s i j))).1
  have hs := push (.beginGrids s n,[]) (rows s false n 0 n [.signedGrid s n])
  have hc := push (.table r,[.signedGrid s n]) (rows s true n 0 n [.clippedGrid r])
  apply ((hs.seq hc).seq (next (.table c,[.clippedGrid r]))).mono
  change (5*(materialize n (raw s)).2+1)+(5*(materialize n (fun i j => clip (raw s i j))).2+1)+1 ≤ _
  simp only [Nat.mul_add]
  omega

end OperationalResidualTables
#print axioms OperationalResidualTables.tables
