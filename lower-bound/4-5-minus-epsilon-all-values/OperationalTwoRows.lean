import OperationalTwoCuts
import OperationalRowRemove

/-! Complete signed-price-dependent row construction after a two-factor
has been decoded into path components and cycles. -/
namespace OperationalTwoRows
open OperationalTrace (Within)
open OrdinaryTourBitWork (Matrix bestBits)
open TransferCycleClasses (Class)
open OrdinaryFactorCompletionBits (rows)
open OrdinaryCycleCutBitWork (route)
open private cheapest rim remove from OrdinaryFactorCompletionBits
open private appendCount from OrdinaryParityBitWork
open private visit from OrdinaryForestFinishWork
open private lengthBits length_spec from OrdinaryRepairBitWork
abbrev Cities := List Nat
abbrev Rows := List Cities

inductive State (m : Matrix) where
  | visit (rs : Rows) (s : OperationalPathData.State)
  | branch (p : Cities) (rs : Rows)
  | cheapest (p : Cities) (rs : Rows)
  | choosing (p : Cities) (rs : Rows) (s : OperationalBest.State (OperationalTwoCuts.rimLeaf m))
  | picked (p : Cities) (rs : Rows) (w : Cities)
  | opening (p : Cities) (rs : Rows) (w : Cities) (s : OperationalTwoCuts.State m)
  | join (rs : Rows) (w : Cities) (s : OperationalPathData.State)
  | remove (first : Cities) (s : OperationalRowRemove.State)
  | result (rs : Rows)

def start (m : Matrix) (c : Class) : State m := .visit c.cycles (.visit c.paths,[])
def step (m : Matrix) : State m → State m
  | .visit rs (.cities p,[]) => .branch p rs
  | .visit rs sub => .visit rs (OperationalPathData.step sub)
  | .branch [] rs => .result rs
  | .branch (a::b::c::cs) rs => .result ((a::b::c::cs)::rs)
  | .branch p rs => .cheapest p rs
  | .cheapest p [] => .picked p [] []
  | .cheapest p (r::rs) => .choosing p (r::rs) (.descend r rs [])
  | .choosing p rs (.done w _) => .picked p rs w
  | .choosing p rs sub => .choosing p rs (OperationalBest.step (OperationalTwoCuts.rimLeaf m) sub)
  | .picked p rs w => .opening p rs w (OperationalTwoCuts.start m .route w)
  | .opening p rs w (.cities cut) => .join rs w (.append p cut,[])
  | .opening p rs w sub => .opening p rs w (OperationalTwoCuts.step m sub)
  | .join rs w (.cities head,[]) => .remove head (.remove w rs,[])
  | .join rs w sub => .join rs w (OperationalPathData.step sub)
  | .remove head (.result tail,[]) => .result (head::tail)
  | .remove head sub => .remove head (OperationalRowRemove.step sub)
  | .result rs => .result rs

def factor := 24

private theorem cheapest_steps (m : Matrix) (p : Cities) (rs : Rows) :
    Within (step m) (.cheapest p rs) (.picked p rs (cheapest m rs).1) (16*(cheapest m rs).2) := by
  cases rs with
  | nil => exact (Within.single _).mono (by change 1≤16; decide)
  | cons r rs =>
    let w := bestBits (rim m) r rs
    have choose := Within.lift (outer:=step m) (State.choosing p (r::rs))
      (fun s => by cases s <;> first | exact Or.inl rfl | exact Or.inr rfl)
      (OperationalBest.winner (rim m) _ 9 (OperationalTwoCuts.rim_call m) r rs)
    have t := ((Within.single (step:=step m) (.cheapest p (r::rs))).seq choose).seq
      (Within.single (step:=step m) (.choosing p (r::rs) (.done w.item w.price)))
    apply t.mono; simp only [cheapest]; omega

private theorem short_run (m : Matrix) (p : Cities) (rs : Rows) :
    let w := cheapest m rs
    let cut := route m w.1
    let head := appendCount p cut.1
    let tail := remove w.1 rs
    Within (step m) (.cheapest p rs) (.result (head.1::tail.1))
      (16*w.2+1+8*cut.2+1+head.2+1+tail.2+1) := by
  let w := (cheapest m rs).1
  let cut := (route m w).1
  let head := (appendCount p cut).1
  have a := Within.lift (outer:=step m) (State.opening p rs w)
    (fun s => by cases s <;> first | exact Or.inr rfl | exact Or.inl rfl)
    (OperationalTwoCuts.route_steps m w)
  have b := Within.lift (outer:=step m) (State.join rs w) (fun ⟨s,k⟩ => by
    cases s <;> try exact Or.inl rfl
    cases k <;> first | exact Or.inr rfl | exact Or.inl rfl)
    (OperationalPathData.append_steps p cut [])
  have c := Within.lift (outer:=step m) (State.remove head) (fun ⟨s,k⟩ => by
    cases s <;> try exact Or.inl rfl
    cases k <;> first | exact Or.inr rfl | exact Or.inl rfl)
    (OperationalRowRemove.remove_steps w rs [])
  have t := ((cheapest_steps m p rs).seq (Within.single (step:=step m) (.picked p rs w))).seq a
  have u := (t.seq (Within.single (step:=step m) (.opening p rs w (.cities cut)))).seq b
  have v := (u.seq (Within.single (step:=step m) (.join rs w (.cities head,[])))).seq c
  exact v.seq (Within.single (step:=step m) (.remove head (.result (remove w rs).1,[])))

theorem run (m : Matrix) (c : Class) :
    Within (step m) (start m c) (.result (rows m c).1) (factor*(rows m c).2) := by
  let p := (visit c.paths).1
  let rs := c.cycles
  have v := Within.lift (outer:=step m) (State.visit rs) (fun ⟨s,k⟩ => by
    cases s <;> try exact Or.inl rfl
    cases k <;> first | exact Or.inr rfl | exact Or.inl rfl)
    (OperationalPathData.visit_steps c.paths [])
  have fromStart := v.seq (Within.single (step:=step m) (.visit rs (.cities p,[])))
  change Within _ (start m c) (.branch p rs) (2*(visit c.paths).2+1) at fromStart
  simp only [rows,length_spec]
  dsimp only [p] at fromStart
  cases he : (visit c.paths).1 with
  | nil =>
    rw [he] at fromStart
    simp only [List.isEmpty_nil,if_true,List.length_nil]
    apply (fromStart.seq (Within.single _)).mono; dsimp only [factor]; omega
  | cons a xs =>
    cases xs with
    | nil =>
      rw [he] at fromStart
      simp only [List.isEmpty_cons,Bool.false_eq_true,if_false,List.length_cons,List.length_nil]
      have t := (fromStart.seq (Within.single (step:=step m) (.branch [a] rs))).seq (short_run m [a] rs)
      apply t.mono; dsimp only [factor,rs]; norm_num <;> omega
    | cons b ys =>
      cases ys with
      | nil =>
        rw [he] at fromStart
        simp only [List.isEmpty_cons,Bool.false_eq_true,if_false,List.length_cons,List.length_nil]
        have t := (fromStart.seq (Within.single (step:=step m) (.branch [a,b] rs))).seq (short_run m [a,b] rs)
        apply t.mono; dsimp only [factor,rs]; norm_num <;> omega
      | cons d ds =>
        rw [he] at fromStart
        have len : 3 ≤ (a::b::d::ds).length := by simp
        simp only [List.isEmpty_cons,Bool.false_eq_true,if_false,if_pos len]
        apply (fromStart.seq (Within.single _)).mono; dsimp only [factor]; omega

end OperationalTwoRows
#print axioms OperationalTwoRows.run
