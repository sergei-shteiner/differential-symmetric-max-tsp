import OperationalCenterFactorPolynomial
import OperationalCenterSeed
import OperationalCenterOutputs

/-! Operational execution of the complete integer center on a dense
signed-word chart. Both the signed potentials and the integral mass
matrix agree as stored values, including their list representation. -/
namespace OperationalCenterProgram
open OperationalTrace (Within)
open RationalBitPreparation (SignedWord)
open CenterBitDistances (Number zero)
open CenterBitReaders (Cells cells)
open CenterBitTranslation (Input chart factor)
open CenterBitSeed (key seedProgram)
open CenterBitFull (program finalPrices packed mass)
open FourFifthsSolver (vertices vertices_nodup vertex_mem)
open Differential751Polynomial (Bounded)

inductive State (n : Nat) (tbl : Input) where
  | seed (s : OperationalCenterSeed.State)
  | factor (t : Cells) (s : OperationalCenterFactor.State n)
  | outputs (t : Cells) (s : OperationalCenterOutputs.State tbl t)
  | done (out : List Number × List (List Nat))

def start (n : Nat) (tbl : Input) : State n tbl := .seed (OperationalCenterSeed.start n)
def step (n d : Nat) (tbl : Input) : State n tbl → State n tbl
  | .seed (.done t) => .factor t (OperationalCenterFactor.start tbl)
  | .seed s => .seed (OperationalCenterSeed.step n d s)
  | .factor _ (.done t) => .outputs t (.names (OperationalCityNames.start n))
  | .factor t s => .factor t (OperationalCenterFactor.step n d tbl t s)
  | .outputs _ (.done p a) => .done (p,a)
  | .outputs t s => .outputs t (OperationalCenterOutputs.step tbl t s)
  | .done out => .done out

def budget (n d B : Nat) := OperationalCenterSeed.budget n d+OperationalCenterFactor.budget n d B+
    OperationalCityNames.budget n+7*CenterBitFull.budget n d B+6

theorem program_steps (n d B : Nat) (degree : d<n) (w : Fin n → Fin n → SignedWord)
    (bounded : ∀ i j,(w i j).2.length≤B) :
    let tbl := chart (vertices n) key w
    Within (step n d tbl) (start n tbl) (.done (program n d tbl).1) (budget n d B) := by
  let vs := vertices n
  let tbl := chart vs key w
  let base := (seedProgram n d).1
  let matched := (factor vs key d base tbl).1
  let p := finalPrices vs key tbl matched
  let a := packed vs (fun i j => mass matched (key i) (key j))
  have seed := Within.lift (outer := step n d tbl) State.seed
    (fun s => by cases s <;> first | exact Or.inl rfl | exact Or.inr rfl) (OperationalCenterSeed.seed_steps n d degree)
  have shape := (CenterBitSeed.seed_spec n d degree).1
  have feasible := CenterComplete.seed_factor n d degree vs (vertices_nodup n) vertex_mem
  have run := OperationalCenterFactor.factor_steps n d B w bounded _ feasible (fun _ _ => zero)
  dsimp only at run
  rw [←shape] at run
  have opt := Within.lift (outer := step n d tbl) (State.factor base)
    (fun s => by cases s <;> first | exact Or.inl rfl | exact Or.inr rfl) run
  have finish := Within.lift (outer := step n d tbl) (State.outputs matched)
    (fun s => by cases s <;> first | exact Or.inl rfl | exact Or.inr rfl)
    (OperationalCenterOutputs.outputs n tbl matched)
  have h := (((((seed.seq (Within.single (step := step n d tbl) (.seed (.done base)))).seq opt).seq
    (Within.single (step := step n d tbl) (.factor base (.done matched)))).seq finish).seq
    (Within.single (step := step n d tbl) (.outputs matched (.done p.1 a.1))))
  have cap := (CenterBitFull.center_spec n d B degree w bounded).2.2
  change (seedProgram n d).2+(factor vs key d base tbl).2+p.2+a.2+3*n+5≤CenterBitFull.budget n d B at cap
  apply h.mono
  change _+1+_+1+(OperationalCityNames.budget n+7*p.2+6*a.2+3)+1≤_
  unfold budget; omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem polynomial {cities degree bits : Nat → Nat → Nat}
    (nc : Bounded cities) (dc : Bounded degree) (bc : Bounded bits) :
    Bounded (fun n U => budget (cities n U) (degree n U) (bits n U)) := by
  have init : Bounded (fun n U => OperationalCenterSeed.budget (cities n U) (degree n U)) := by
    dsimp only [OperationalCenterSeed.budget,OperationalCityNames.budget,CenterBitSeed.cellBudget]
    checked_poly
  have names : Bounded (fun n U => OperationalCityNames.budget (cities n U)) := by
    dsimp only [OperationalCityNames.budget]; checked_poly
  have tariff : Bounded (fun n U => CenterBitFull.budget (cities n U) (degree n U) (bits n U)) := by
    dsimp only [CenterBitFull.budget,CenterBitSeed.budget,CenterBitSeed.rowBudget,CenterBitSeed.cellBudget,CenterBitSeed.codeBudget,
      CenterBitTranslation.factorBudget,CenterBitTranslation.sourceBudget,CenterBitScaling.scaleUnit,
      CenterBitScaling.roundUnit,CenterBitScaling.passCost,CenterBitScan.scanBudget,CenterBitScan.cellBudget,
      CenterBitScaling.gridCost,CenterBitScaling.updateBudget,CenterBitReaders.readBudget,CenterBitFull.packBudget,
      CenterBitFull.priceBudget,CenterBitFull.edgeBudget]
    checked_poly
  exact Differential751Polynomial.add (Differential751Polynomial.add (Differential751Polynomial.add
    (Differential751Polynomial.add init (OperationalCenterFactor.polynomial nc dc bc)) names)
    (Differential751Polynomial.multiply (Differential751Polynomial.constant 7) tariff))
    (Differential751Polynomial.constant 6)
end OperationalCenterProgram
#print axioms OperationalCenterProgram.program_steps
#print axioms OperationalCenterProgram.polynomial
