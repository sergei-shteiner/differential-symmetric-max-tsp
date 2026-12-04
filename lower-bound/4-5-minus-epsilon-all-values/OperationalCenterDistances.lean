import OperationalTourWinner

/-! Bellman–Ford layers and the final difference of the two vertex-price
blocks. The residual adjacency matrix is already in memory. An absent edge,
a signed addition and a comparison each follow their actual branches. -/
namespace OperationalCenterDistances
open OperationalTrace (Within)
open CenterBitDistances (Number Matrix zero plus lessEq negate row layer run zipDifference)
abbrev Numbers := List Number
inductive Frame where
  | offer (w d : Number)
  | compare (old : Number)
  | pick (v old : Number)
  | nextRow (prev : Numbers) (rs : Matrix)
  | keep (v : Number)
  | round (rs : Matrix)
  | zipTail (as bs : Numbers)
inductive Control where
  | basic (s : OperationalTourWinner.State)
  | row (rs : List (Option Number)) (vs : Numbers)
  | layer (vs : Numbers) (rs : Matrix)
  | zeroes (rs : Matrix)
  | relax (rs : Matrix) (k : Nat)
  | zip (a b : Numbers)
  | drop (q : Nat) (all rest : Numbers)
  | number (v : Number)
  | flag (b : Bool)
  | numbers (vs : Numbers)
  | invalid
abbrev State := Control × List Frame

def step : State → State
  | (.basic (.num v,[]),k) => (.number v,k)
  | (.basic (.flag b,[]),k) => (.flag b,k)
  | (.basic sub,k) => (.basic (OperationalTourWinner.step sub),k)
  | (.row (none::rs) (_::vs),k) => (.row rs vs,k)
  | (.row ((some w)::rs) (v::vs),k) => (.row rs vs,.offer w v :: k)
  | (.row _ _,k) => (.number zero,k)
  | (.number old,.offer w d :: k) => (.basic (.sum w d,[]),.compare old :: k)
  | (.number sum,.compare old :: k) => (.basic (.less sum old,[]),.pick sum old :: k)
  | (.flag b,.pick sum old :: k) => (.number (if b then sum else old),k)
  | (.layer _ [],k) => (.numbers [],k)
  | (.layer prev (r::rs),k) => (.row r prev,.nextRow prev rs :: k)
  | (.number v,.nextRow prev rs :: k) => (.layer prev rs,.keep v :: k)
  | (.numbers vs,.keep v :: k) => (.numbers (v::vs),k)
  | (.zeroes [],k) => (.numbers [],k)
  | (.zeroes (_::rs),k) => (.zeroes rs,.keep zero :: k)
  | (.relax rs 0,k) => (.zeroes rs,k)
  | (.relax rs (j+1),k) => (.relax rs j,.round rs :: k)
  | (.numbers vs,.round rs :: k) => (.layer vs rs,k)
  | (.zip (a::as) (b::bs),k) => (.basic (.sum a (negate b),[]),.zipTail as bs :: k)
  | (.zip _ _,k) => (.numbers [],k)
  | (.number v,.zipTail as bs :: k) => (.zip as bs,.keep v :: k)
  | (.drop 0 all rest,k) => (.zip all rest,k)
  | (.drop (_+1) all [],k) => (.zip all [],k)
  | (.drop (j+1) all (_::rest),k) => (.drop j all rest,k)
  | (.numbers vs,[]) => (.numbers vs,[])
  | _ => (.invalid,[])

private abbrev Run (a b : Control) (k : List Frame) (u : Nat) := Within step (a,k) (b,k) u
private abbrev next (s : State) := Within.single (step:=step) s
private theorem push (s : State) {b : State} {u : Nat} (h : Within step (step s) b u) :
    Within step s b (u+1) := Within.enter h

private theorem basic {a b : OperationalTourWinner.State} {u : Nat} (k : List Frame)
    (trace : Within OperationalTourWinner.step a b u) : Run (.basic a) (.basic b) k u :=
  Within.lift (fun t => (Control.basic t,k)) (fun ⟨s,l⟩ => by
    cases s <;> try exact Or.inl rfl
    all_goals cases l <;> try exact Or.inl rfl
    all_goals first | exact Or.inr rfl | next b => cases b <;> exact Or.inr rfl) trace

private theorem sum (a b : Number) (k : List Frame) :
    Run (.basic (.sum a b,[])) (.number (plus a b).1) k (3*(plus a b).2+1) :=
  (basic k (OperationalTourWinner.sum_steps a b [])).seq (next _)
private theorem less (a b : Number) (k : List Frame) :
    Run (.basic (.less a b,[])) (.flag (lessEq a b).1) k (3*(lessEq a b).2+1) :=
  (basic k (OperationalTourWinner.less_steps a b [])).seq (next _)

private theorem row_steps (r : List (Option Number)) (vs : Numbers) (k : List Frame) :
    Run (.row r vs) (.number (row r vs).1) k (4*(row r vs).2) := by
  induction r generalizing vs k with
  | nil => exact (next _).mono (by change 1≤4; decide)
  | cons opt rs ih =>
    cases vs with
    | nil =>
      cases opt <;> exact (next _).mono (by change 1≤4; decide)
    | cons v vs =>
      cases opt with
      | none =>
        apply (push (.row (none::rs) (v::vs),k) (ih vs k)).mono
        simp only [row]; omega
      | some w =>
        let old := (row rs vs).1
        let z := (plus w v).1
        have r := push (.row (some w::rs) (v::vs),k) (ih vs (.offer w v :: k))
        have a := push (.number old,.offer w v :: k) (sum w v (.compare old :: k))
        have b := push (.number z,.compare old :: k) (less z old (.pick z old :: k))
        apply (((r.seq a).seq b).seq (next _)).mono
        simp only [row,z,old]; omega

private theorem layer_steps (vs : Numbers) (rs : Matrix) (k : List Frame) :
    Run (.layer vs rs) (.numbers (layer vs rs).1) k (4*(layer vs rs).2) := by
  induction rs generalizing k with
  | nil => exact (next _).mono (by change 1≤4; decide)
  | cons r rs ih =>
    have h := push (.layer vs (r::rs),k) (row_steps r vs (.nextRow vs rs :: k))
    have g := push (.number (row r vs).1,.nextRow vs rs :: k) (ih (.keep (row r vs).1 :: k))
    apply ((h.seq g).seq (next _)).mono; simp only [layer]; omega

private theorem zeros (rs : Matrix) (k : List Frame) :
    Run (.zeroes rs) (.numbers (rs.map (fun _ => zero))) k (2*rs.length+1) := by
  induction rs generalizing k with
  | nil => exact next _
  | cons r rs ih =>
    apply ((push (.zeroes (r::rs),k) (ih (.keep zero :: k))).seq (next _)).mono
    simp only [List.length_cons]; omega

theorem distances (rs : Matrix) (j : Nat) (k : List Frame) :
    Run (.relax rs j) (.numbers (run rs j).1) k (5*(run rs j).2) := by
  induction j generalizing k with
  | zero =>
    apply (push (.relax rs 0,k) (zeros rs k)).mono
    simp only [run]; omega
  | succ j ih =>
    have t := push (.relax rs (j+1),k) (ih (.round rs :: k))
    apply (t.seq (push (.numbers (run rs j).1,.round rs :: k) (layer_steps _ rs k))).mono
    simp only [run]; omega

private theorem zip_steps (as bs : Numbers) (k : List Frame) :
    Run (.zip as bs) (.numbers (zipDifference as bs).1) k (4*(zipDifference as bs).2) := by
  induction as generalizing bs k with
  | nil => exact (next _).mono (by change 1≤4; decide)
  | cons a as ih =>
    cases bs with
    | nil => exact (next _).mono (by change 1≤4; decide)
    | cons b bs =>
      let v := (plus a (negate b)).1
      have z := push (.zip (a::as) (b::bs),k) (sum a (negate b) (.zipTail as bs :: k))
      have t := push (.number v,.zipTail as bs :: k) (ih bs (.keep v :: k))
      apply ((z.seq t).seq (next _)).mono; simp only [zipDifference]; omega

private theorem drop_steps (n : Nat) (all rest : Numbers) (k : List Frame) :
    Within step (.drop n all rest,k) (.zip all (rest.drop n),k) (n+1) := by
  induction n generalizing rest with
  | zero => exact next _
  | succ n ih =>
    cases rest with
    | nil => exact (next _).mono (by omega)
    | cons _ rest => exact push _ (ih rest)

theorem differences (n : Nat) (vs : Numbers) (k : List Frame) :
    let ds := zipDifference vs (vs.drop n)
    Run (.drop n vs vs) (.numbers ds.1) k (n+1+4*ds.2) :=
  (drop_steps n vs vs k).seq (zip_steps vs (vs.drop n) k)

end OperationalCenterDistances
#print axioms OperationalCenterDistances.distances
#print axioms OperationalCenterDistances.differences
