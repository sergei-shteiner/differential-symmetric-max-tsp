import uniform_selector

/-! The two physical prices are 2D (signals) and 2R (rails). In a mixed
contact, port 0 or 2 supplies a signal and port 1 or 3 supplies a rail. -/
namespace MixedContact
open RailTransfer

abbrev Mask := Fin 512
abbrev Digits := Fin 81
def signal (i : Nat) := i == 0 || i == 2
def heavy (e : Edge) := e.1 == 0 || e.1 == 2 || e == (4,5)
def edges (m : Mask) := selected m.val selector
def internal (m : Mask) (h : Bool) := ((edges m).filter (fun e => heavy e == h)).length
def exterior (d : Digits) (h : Bool) :=
  (((List.range 4).filter (fun i => signal i == h)).map (socket d.val)).sum
def errors (d : Digits) (top h : Bool) :=
  ((List.range 4).filter (fun i => signal i == h &&
    socket d.val i % 2 != UniformWeightedSelector.predicted top i)).length
def pick (d : Digits) :=
  decide (errors d true true < errors d false true ∨
    (errors d true true = errors d false true ∧ errors d true false ≤ errors d false false))
def coefficient (m : Mask) (d : Digits) (h : Bool) :=
  2*internal m h + exterior d h + errors d (pick d) h
def portLegal (d : Digits) :=
  (List.range 4).all (fun i => socket d.val i ≤ if signal i then 2 else 1)
def feasible (m : Mask) (d : Digits) := acyclicFrom (List.range 8) (edges m) &&
  selectorValid (edges m) d.val && portLegal d

private def room (m : Mask) : Digits :=
  let r := fun i => 2-degree (edges m) i
  ⟨(r 0 + 3*r 1 + 9*r 2 + 27*r 3)%81, Nat.mod_lt _ (by decide)⟩
private def fits (d q : Digits) : Prop := ∀ i : Fin 4, socket d.val i.val ≤ socket q.val i.val
private instance (d q : Digits) : Decidable (fits d q) :=
  inferInstanceAs (Decidable (∀ i : Fin 4, socket d.val i.val ≤ socket q.val i.val))
private def cap (h : Bool) (q : Digits) : Nat :=
  let values : List Nat := if h then [
    4,4,3,4,4,3,4,4,3,4,3,2,4,3,2,4,3,2,3,2,1,3,2,1,3,2,1,
    4,4,3,4,4,3,4,4,3,4,3,2,4,3,2,4,3,2,3,2,1,3,2,1,3,2,1,
    4,4,3,4,4,3,4,4,3,4,3,2,4,3,2,4,3,2,3,2,1,3,2,1,3,2,1]
  else [
    7,7,6,7,7,6,6,6,5,7,6,5,6,6,5,5,5,4,6,5,4,5,5,4,4,4,3,
    7,6,5,6,6,5,5,5,4,7,6,5,6,5,4,5,4,3,6,5,4,5,4,3,4,3,2,
    6,5,4,5,5,4,4,4,3,6,5,4,5,4,3,4,3,2,5,4,3,4,3,2,3,2,1]
  values[q.val]?.getD 0

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem forest_table : ∀ m : Mask, acyclicFrom (List.range 8) (edges m) = true →
    selectorValid (edges m) 0 = true →
    (∀ i : Fin 4, degree (edges m) i.val + socket (room m).val i.val = 2) ∧
    internal m true ≤ cap true (room m) ∧
    internal m true + internal m false ≤ cap false (room m) := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem monotone_table : ∀ (q c : Digits), fits q c →
    cap true c ≤ cap true q ∧ cap false c ≤ cap false q := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem degrees_table : ∀ d : Digits, portLegal d = true →
    2*cap true d + exterior d true + errors d (pick d) true ≤ 9 ∧
    2*cap false d + exterior d true + exterior d false +
      errors d (pick d) true + errors d (pick d) false ≤ 16 := by decide

private theorem feasible_caps (m : Mask) (d : Digits) (valid : feasible m d = true) :
    portLegal d = true ∧ internal m true ≤ cap true d ∧
    internal m true + internal m false ≤ cap false d := by
  obtain ⟨forest, legal⟩ := Bool.and_eq_true_iff.mp valid
  obtain ⟨acyclic, deg⟩ := Bool.and_eq_true_iff.mp forest
  have degrees : ∀ i ∈ List.range 8, degree (edges m) i + socket d.val i ≤ 2 := by
    simpa [selectorValid, List.all_eq_true] using deg
  have empty : selectorValid (edges m) 0 = true := by
    simp only [selectorValid, List.all_eq_true, decide_eq_true_eq]
    intro i hi
    have := degrees i hi
    have noPorts : socket 0 i = 0 := by simp [socket]
    omega
  obtain ⟨rooms, w1, w2⟩ := forest_table m acyclic empty
  have enough : fits d (room m) := by
    intro i
    have r := rooms i
    have b := degrees i.val (List.mem_range.mpr (by omega))
    omega
  obtain ⟨a,b⟩ := monotone_table _ _ enough
  exact ⟨legal, Nat.le_trans w1 a, Nat.le_trans w2 b⟩

theorem endpoints (m : Mask) (d : Digits) (valid : feasible m d = true) :
    coefficient m d true ≤ 9 ∧ coefficient m d true + coefficient m d false ≤ 16 := by
  obtain ⟨legal,a,b⟩ := feasible_caps m d valid
  obtain ⟨c,e⟩ := degrees_table d legal
  unfold coefficient
  omega

theorem local_account (R D : Nat) (m : Mask) (d : Digits)
    (prices : R ≤ D) (valid : feasible m d = true) :
    D*coefficient m d true + R*coefficient m d false ≤ D*9 + R*7 := by
  obtain ⟨a,b⟩ := endpoints m d valid
  exact UniformWeightedSelector.interpolate R D _ _ 9 7 prices a b

/-- Absolute deviation of the used exterior degrees from a spanning-path profile. -/
def degreeErrors (d : Digits) (top side : Bool) : Nat :=
  (((List.range 4).filter (fun i => signal i == side)).map (fun i =>
    let actual := socket d.val i
    let wanted := UniformWeightedSelector.predicted top i
    (actual - wanted) + (wanted - actual))).sum

def degreeMode (d : Digits) := decide
  (degreeErrors d true true < degreeErrors d false true ∨
    (degreeErrors d true true = degreeErrors d false true ∧
     degreeErrors d true false ≤ degreeErrors d false false))

def degreeCoefficient (m : Mask) (d : Digits) (side : Bool) :=
  2*internal m side + exterior d side + degreeErrors d (degreeMode d) side

set_option maxRecDepth 12000 in
private theorem degree_error_table : ∀ d : Digits, portLegal d = true →
    2*cap true d + exterior d true + degreeErrors d (degreeMode d) true ≤ 9 ∧
    2*cap false d + exterior d true + exterior d false +
      degreeErrors d (degreeMode d) true + degreeErrors d (degreeMode d) false ≤ 16 := by decide

theorem absolute_degree_account (R D : Nat) (m : Mask) (d : Digits)
    (prices : R ≤ D) (valid : feasible m d = true) :
    D*degreeCoefficient m d true + R*degreeCoefficient m d false ≤ D*9 + R*7 := by
  obtain ⟨legal,a,b⟩ := feasible_caps m d valid
  obtain ⟨c,e⟩ := degree_error_table d legal
  apply UniformWeightedSelector.interpolate R D _ _ 9 7 prices <;>
    unfold degreeCoefficient <;> omega

theorem honest_paths : ∀ top : Bool,
    let o := UniformWeightedSelector.honest true top
    let path := if top then UniformWeightedSelector.topPath else UniformWeightedSelector.bottomPath
    let f := edges o.mask
    path.length = 8 ∧ (List.range 8).all path.contains ∧
    (UniformWeightedSelector.pathEdges path).length = f.length ∧
    (UniformWeightedSelector.pathEdges path).all f.contains ∧
    feasible o.mask o.digits = true ∧ pick o.digits = top ∧
    errors o.digits top true = 0 ∧ errors o.digits top false = 0 ∧
    coefficient o.mask o.digits true = 9 ∧ coefficient o.mask o.digits false = 7 := by decide

end MixedContact
