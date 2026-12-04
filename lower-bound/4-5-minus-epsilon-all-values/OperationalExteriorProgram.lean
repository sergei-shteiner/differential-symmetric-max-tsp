import OperationalAssignmentTable
import OperationalAssignmentCertified
import OperationalAbsorb
import OperationalExteriorLists
import OperationalTravel

/-! The exterior tour from the two input edge lists and the decoded cycles.
No assignment, traveling-forest, or absorption oracle is assumed. -/
namespace OperationalExteriorProgram
open Operational751Dispatch (Leaf Port)
open OperationalTrace (Within)
open OrdinaryTourBitWork (Matrix)
open OrdinaryColors (Edge Forest)
open OrdinaryTransferGeometry (Forests)
open private matching flatten from OrdinaryExteriorBitWork
open private len from OrdinaryRequestBitWork
abbrev Cities := List Nat
abbrev Rows := List Cities
abbrev Edges := List Edge
abbrev Keys := List (Fin 5)
abbrev Args := Rows × Edges × Edges

inductive State (m : Matrix) where
  | count (rs : Rows) (mat ext : Edges) (s : OperationalAssignmentLists.State Cities)
  | assign (rs : Rows) (mat ext : Edges) (s : OperationalAssignmentTable.State m rs ext)
  | certify (rs : Rows) (mat : Edges) (xs : Keys) (s : OperationalAssignmentCertified.State)
  | matching (rs : Rows) (xs : Keys) (es : Edges) (s : OperationalExteriorLists.State)
  | travel (rs : Rows) (xs : Keys) (es : Edges) (s : OperationalTravel.State)
  | absorb (rs : Rows) (red : Forest) (s : OperationalAbsorb.State)
  | flatten (red l r : Forest) (s : OperationalExteriorLists.State)
  | finish (s : OperationalExteriorLists.State)
  | done (xs : Cities)

def initial (m : Matrix) (args : Args) : State m := .count args.1 args.2.1 args.2.2 (.length args.1 0)
def step (m : Matrix) : State m → State m
  | .count rs mat ext (.size k) => .assign rs mat ext (OperationalAssignmentTable.initial k)
  | .count rs mat ext s => .count rs mat ext (OperationalAssignmentLists.step s)
  | .assign rs mat ext (.done keys) => .certify rs mat keys (.scan ext,[])
  | .assign rs mat ext s => .assign rs mat ext (OperationalAssignmentTable.step s)
  | .certify rs mat xs (.edges es,[]) => .matching rs xs es (.matching mat,[])
  | .certify rs mat xs s => .certify rs mat xs (OperationalAssignmentCertified.step rs xs s)
  | .matching rs xs es (.forest f,[]) => .travel rs xs es (OperationalTravel.initial f rs)
  | .matching rs xs es s => .matching rs xs es (OperationalExteriorLists.step m s)
  | .travel rs _ es (.done fs,[]) => .absorb rs fs.red (OperationalAbsorb.start fs.blue es)
  | .travel rs xs es s => .travel rs xs es (OperationalTravel.step rs xs s)
  | .absorb rs red (.result l r,[]) => .flatten red l r (.flat rs,[])
  | .absorb rs red s => .absorb rs red (OperationalAbsorb.step s)
  | .flatten red l r (.cities xs,[]) => .finish (OperationalExteriorLists.finishStart xs [red,red,l,r])
  | .flatten red l r s => .flatten red l r (OperationalExteriorLists.step m s)
  | .finish (.cities xs,[]) => .done xs
  | .finish s => .finish (OperationalExteriorLists.step m s)
  | .done xs => .done xs

private theorem embed_count (m : Matrix) (rs : Rows) (mat ext : Edges) {a b : OperationalAssignmentLists.State Cities} {u : Nat}
    (trace : Within (OperationalAssignmentLists.step) a b u) : Within (step m) (State.count rs mat ext a) (State.count rs mat ext b) u := by
  apply Within.lift (State.count rs mat ext) _ trace
  intro c
  cases c <;> first | exact Or.inl rfl | exact Or.inr rfl

private theorem embed_assign (m : Matrix) (rs : Rows) (mat ext : Edges) {a b : OperationalAssignmentTable.State m rs ext} {u : Nat}
    (trace : Within (OperationalAssignmentTable.step) a b u) : Within (step m) (State.assign rs mat ext a) (State.assign rs mat ext b) u := by
  apply Within.lift (State.assign rs mat ext) _ trace
  intro c
  cases c <;> first | exact Or.inl rfl | exact Or.inr rfl

private theorem embed_cert (m : Matrix) (rs : Rows) (mat : Edges) (xs : Keys) {a b : OperationalAssignmentCertified.State} {u : Nat}
    (trace : Within (OperationalAssignmentCertified.step rs xs) a b u) : Within (step m) (State.certify rs mat xs a) (State.certify rs mat xs b) u := by
  apply Within.lift (State.certify rs mat xs) _ trace
  rintro ⟨c,k⟩
  cases c <;> try exact Or.inl rfl
  all_goals cases k <;> first | exact Or.inl rfl | exact Or.inr rfl

private theorem embed_matching (m : Matrix) (rs : Rows) (xs : Keys) (es : Edges) {a b : OperationalExteriorLists.State} {u : Nat}
    (trace : Within (OperationalExteriorLists.step m) a b u) : Within (step m) (State.matching rs xs es a) (State.matching rs xs es b) u := by
  apply Within.lift (State.matching rs xs es) _ trace
  rintro ⟨c,k⟩
  cases c <;> try exact Or.inl rfl
  all_goals cases k <;> first | exact Or.inl rfl | exact Or.inr rfl

private theorem embed_travel (m : Matrix) (rs : Rows) (xs : Keys) (es : Edges) {a b : OperationalTravel.State} {u : Nat}
    (trace : Within (OperationalTravel.step rs xs) a b u) : Within (step m) (State.travel rs xs es a) (State.travel rs xs es b) u := by
  apply Within.lift (State.travel rs xs es) _ trace
  rintro ⟨c,k⟩
  cases c <;> try exact Or.inl rfl
  all_goals cases k <;> first | exact Or.inl rfl | exact Or.inr rfl

private theorem embed_absorb (m : Matrix) (rs : Rows) (red : Forest) {a b : OperationalAbsorb.State} {u : Nat}
    (trace : Within (OperationalAbsorb.step) a b u) : Within (step m) (State.absorb rs red a) (State.absorb rs red b) u := by
  apply Within.lift (State.absorb rs red) _ trace
  rintro ⟨c,k⟩
  cases c <;> try exact Or.inl rfl
  all_goals cases k <;> first | exact Or.inl rfl | exact Or.inr rfl

private theorem embed_flatten (m : Matrix) (red l r : Forest) {a b : OperationalExteriorLists.State} {u : Nat}
    (trace : Within (OperationalExteriorLists.step m) a b u) : Within (step m) (State.flatten red l r a) (State.flatten red l r b) u := by
  apply Within.lift (State.flatten red l r) _ trace
  rintro ⟨c,k⟩
  cases c <;> try exact Or.inl rfl
  all_goals cases k <;> first | exact Or.inl rfl | exact Or.inr rfl

private theorem embed_finish (m : Matrix)  {a b : OperationalExteriorLists.State} {u : Nat}
    (trace : Within (OperationalExteriorLists.step m) a b u) : Within (step m) (State.finish a) (State.finish b) u := by
  apply Within.lift (State.finish) _ trace
  rintro ⟨c,k⟩
  cases c <;> try exact Or.inl rfl
  all_goals cases k <;> first | exact Or.inl rfl | exact Or.inr rfl

/-- Glue traces with arbitrary intermediate data. Keeping these values as
parameters prevents conversion from evaluating the expensive assignment and
absorption routines while checking a handoff between two states. -/
private theorem pipeline (m : Matrix) (rs : Rows) (mat ext : Edges)
    (k : Nat×Nat) (xs : Keys×Nat) (es : Edges×Nat) (f : Forest×Nat) (z : Forests×Nat)
    (a : (Forest×Forest)×Nat) (vs fin : Cities×Nat)
    (one : Within OperationalAssignmentLists.step (.length rs 0) (.size k.1) k.2)
    (two : Within (OperationalAssignmentTable.step (m:=m) (rs:=rs) (es:=ext))
      (OperationalAssignmentTable.initial k.1) (.done xs.1) (18*xs.2+1))
    (three : Within (OperationalAssignmentCertified.step rs xs.1) (.scan ext,[]) (.edges es.1,[]) (5*es.2))
    (four : Within (OperationalExteriorLists.step m) (.matching mat,[]) (.forest f.1,[]) f.2)
    (five : Within (OperationalTravel.step rs xs.1) (OperationalTravel.initial f.1 rs) (.done z.1,[]) (5*z.2))
    (six : Within OperationalAbsorb.step (OperationalAbsorb.start z.1.blue es.1) (.result a.1.1 a.1.2,[]) (4*a.2))
    (seven : Within (OperationalExteriorLists.step m) (.flat rs,[]) (.cities vs.1,[]) vs.2)
    (eight : Within (OperationalExteriorLists.step m) (OperationalExteriorLists.finishStart vs.1 [z.1.red,z.1.red,a.1.1,a.1.2])
      (.cities fin.1,[]) (8*fin.2)) :
    Within (step m) (initial m (rs,mat,ext)) (.done fin.1) (18*(k.2+xs.2+es.2+f.2+z.2+a.2+vs.2+fin.2+16)) := by
  have count := embed_count m rs mat ext one
  have ass := embed_assign m rs mat ext two
  have cert := embed_cert m rs mat xs.1 three
  have pairs := embed_matching m rs xs.1 es.1 four
  have travels := embed_travel m rs xs.1 es.1 five
  have abs := embed_absorb m rs z.1.red six
  have flat := embed_flatten m z.1.red a.1.1 a.1.2 seven
  have endTour := embed_finish m eight
  have x := (count.seq (Within.single (step:=step m) (.count rs mat ext (.size k.1)))).seq ass
  have y := (x.seq (Within.single (step:=step m) (.assign rs mat ext (.done xs.1)))).seq cert
  have z1 := (y.seq (Within.single (step:=step m) (.certify rs mat xs.1 (.edges es.1,[])))).seq pairs
  have z2 := (z1.seq (Within.single (step:=step m) (.matching rs xs.1 es.1 (.forest f.1,[])))).seq travels
  have z3 := (z2.seq (Within.single (step:=step m) (.travel rs xs.1 es.1 (.done z.1,[])))).seq abs
  have z4 := (z3.seq (Within.single (step:=step m) (.absorb rs z.1.red (.result a.1.1 a.1.2,[])))).seq flat
  have z5 := (z4.seq (Within.single (step:=step m) (.flatten z.1.red a.1.1 a.1.2 (.cities vs.1,[])))).seq endTour
  apply (z5.seq (Within.single (step:=step m) (.finish (.cities fin.1,[])))).mono
  omega

attribute [local irreducible] len OrdinaryAssignmentBitWork.table OrdinaryExteriorBitWork.certifiedBits
  matching OrdinaryTravelBitWork.travelBits OrdinaryTravelBitWork.plan OrdinaryAbsorbBitWork.absorb
  flatten OrdinaryForestFinishWork.finishBits

private theorem raw_value (m : Matrix) (rs : Rows) (mat ext : Edges) :
    let k := len rs
    let xs := OrdinaryAssignmentBitWork.table m rs ext k.1
    let es := OrdinaryExteriorBitWork.certifiedBits rs xs.1 ext
    let f := matching mat
    let z := OrdinaryTravelBitWork.travelBits (OrdinaryTravelBitWork.plan rs xs.1) f.1 rs
    let a := OrdinaryAbsorbBitWork.absorb z.1.blue es.1
    let vs := flatten rs
    let fin := OrdinaryForestFinishWork.finishBits m vs.1 [z.1.red,z.1.red,a.1.1,a.1.2]
    OrdinaryExteriorBitWork.raw m rs mat ext = (fin.1,k.2+xs.2+es.2+f.2+z.2+a.2+vs.2+fin.2+16) := rfl

set_option maxHeartbeats 180000 in
theorem raw_steps (m : Matrix) (rs : Rows) (mat ext : Edges) :
    let out := OrdinaryExteriorBitWork.raw m rs mat ext
    Within (step m) (initial m (rs,mat,ext)) (.done out.1) (18*out.2) := by
  let k := len rs
  let xs := OrdinaryAssignmentBitWork.table m rs ext k.1
  let es := OrdinaryExteriorBitWork.certifiedBits rs xs.1 ext
  let f := matching mat
  let z := OrdinaryTravelBitWork.travelBits (OrdinaryTravelBitWork.plan rs xs.1) f.1 rs
  let a := OrdinaryAbsorbBitWork.absorb z.1.blue es.1
  let vs := flatten rs
  let fin := OrdinaryForestFinishWork.finishBits m vs.1 [z.1.red,z.1.red,a.1.1,a.1.2]
  have run := pipeline m rs mat ext k xs es f z a vs fin
    (OperationalAssignmentLists.length_steps rs) (OperationalAssignmentTable.run m rs ext k.1)
    (OperationalAssignmentCertified.certified_steps rs xs.1 ext []) (OperationalExteriorLists.matching_steps m mat [])
    (OperationalTravel.run rs xs.1 f.1 rs []) (OperationalAbsorb.absorb_steps z.1.blue es.1)
    (OperationalExteriorLists.flatten_steps m rs []) (OperationalExteriorLists.finish_steps m vs.1 [z.1.red,z.1.red,a.1.1,a.1.2])
  have eq : OrdinaryExteriorBitWork.raw m rs mat ext = (fin.1,k.2+xs.2+es.2+f.2+z.2+a.2+vs.2+fin.2+16) := raw_value m rs mat ext
  dsimp only
  rw [eq]
  exact run

def leaf (m : Matrix) : Leaf Args Cities where
  Memory := State m
  instruction
    | .inl a => .inl (initial m a)
    | .inr (.done xs) => .inr xs
    | .inr s => .inl (step m s)

theorem call (m : Matrix) (rs : Rows) (mat ext : Edges) :
    let z := OrdinaryExteriorBitWork.raw m rs mat ext
    (leaf m).Call (rs,mat,ext) z.1 (18*z.2+2) := by
  have h := Within.lift (outer:=(leaf m).step) Port.work
    (fun s => by cases s <;> first | exact Or.inl rfl | exact Or.inr rfl) (raw_steps m rs mat ext)
  exact (((Within.single (step:=(leaf m).step) (.start (rs,mat,ext))).seq h).seq (Within.single _)).mono (by omega)
end OperationalExteriorProgram
#print axioms OperationalExteriorProgram.call
