import Differential751Program

/-! Polynomial closure for bounds on city dimension and word width. The
final theorem bounds the cumulative number of charged operations in terms
of the rational payload alone, including constant-size exact search. -/
namespace Differential751Polynomial

def Bounded (f : Nat → Nat → Nat) : Prop :=
  ∃ A k, ∀ n U, f n U ≤ A*(n+U+1)^k

theorem constant (c : Nat) : Bounded (fun _ _ => c) :=
  ⟨c,0,by simp⟩

theorem firstVar : Bounded (fun n _ => n) :=
  ⟨1,1,fun n U => by simp; omega⟩

theorem secondVar : Bounded (fun _ U => U) :=
  ⟨1,1,fun n U => by simp; omega⟩

theorem add {f g} (a : Bounded f) (b : Bounded g) :
    Bounded (fun n U => f n U+g n U) := by
  obtain ⟨A,k,fa⟩ := a
  obtain ⟨B,l,gb⟩ := b
  refine ⟨A+B,k+l,fun n U => ?_⟩
  have x := Nat.pow_le_pow_right (show 0<n+U+1 by omega) (show k≤k+l by omega)
  have y := Nat.pow_le_pow_right (show 0<n+U+1 by omega) (show l≤k+l by omega)
  simpa only [Nat.add_mul] using Nat.add_le_add
    ((fa n U).trans (Nat.mul_le_mul_left A x)) ((gb n U).trans (Nat.mul_le_mul_left B y))

theorem multiply {f g} (a : Bounded f) (b : Bounded g) :
    Bounded (fun n U => f n U*g n U) := by
  obtain ⟨A,k,fa⟩ := a
  obtain ⟨B,l,gb⟩ := b
  refine ⟨A*B,k+l,fun n U => ?_⟩
  calc f n U*g n U ≤ (A*(n+U+1)^k)*(B*(n+U+1)^l) := Nat.mul_le_mul (fa ..) (gb ..)
       _ = _ := by rw [pow_add]; ring

theorem power {f} (k : Nat) (a : Bounded f) : Bounded (fun n U => (f n U)^k) := by
  obtain ⟨A,d,fa⟩ := a
  refine ⟨A^k,d*k,fun n U => ?_⟩
  simpa only [mul_pow,←pow_mul] using Nat.pow_le_pow_left (fa n U) k

theorem smaller {f g} (le : ∀ n U, f n U≤g n U) (poly : Bounded g) : Bounded f := by
  obtain ⟨A,k,h⟩ := poly; exact ⟨A,k,fun n U => (le n U).trans (h n U)⟩

theorem subtract {f : Nat → Nat → Nat} (g : Nat → Nat → Nat) (a : Bounded f) :
    Bounded (fun n U => f n U-g n U) := smaller (fun _ _ => Nat.sub_le ..) a

theorem divide {f : Nat → Nat → Nat} (g : Nat → Nat → Nat) (a : Bounded f) :
    Bounded (fun n U => f n U/g n U) := smaller (fun _ _ => Nat.div_le_self ..) a

theorem maximum {f g : Nat → Nat → Nat} (a : Bounded f) (b : Bounded g) :
    Bounded (fun n U => max (f n U) (g n U)) :=
  smaller (fun _ _ => max_le (Nat.le_add_right ..) (Nat.le_add_left ..)) (add a b)

theorem compose {h f g} (alg : Bounded h) (a : Bounded f) (b : Bounded g) :
    Bounded (fun n U => h (f n U) (g n U)) := by
  obtain ⟨A,k,cap⟩ := alg
  exact smaller (fun n U => cap (f n U) (g n U)) (multiply (constant A) (power k (add (add a b) (constant 1))))

/-- Close nonnegative-polynomial expressions. Parameters independent of
both variables are constants regardless of their numerical magnitude. -/
macro "bound_poly" : tactic => `(tactic|
  repeat' first | assumption | apply constant | exact firstVar | exact secondVar
                | apply add | apply multiply | apply power)

open Lean Meta Elab Tactic in
private partial def certifyExpression (x y e : Expr) : MetaM Expr := do
  let e := e.headBeta
  if e == x then return mkConst ``firstVar
  if e == y then return mkConst ``secondVar
  if (e.find? fun a => a == x || a == y).isNone then
    return mkApp (mkConst ``constant) e
  let F (z : Expr) := mkLambdaFVars #[x,y] z
  let args := e.getAppArgs
  let head := e.getAppFn.constName?
  if head == some ``HSub.hSub || head == some ``HDiv.hDiv then
    let a := args[args.size-2]!
    let b := args.back!
    let th := if head == some ``HSub.hSub then ``subtract else ``divide
    return mkApp3 (mkConst th) (←F a) (←F b) (←certifyExpression x y a)
  if head == some ``HAdd.hAdd || head == some ``HMul.hMul || head == some ``Max.max then
    let a := args[args.size-2]!
    let b := args.back!
    let th := if head == some ``HAdd.hAdd then ``add else if head == some ``Max.max then ``maximum else ``multiply
    return mkApp4 (mkConst th) (←F a) (←F b) (←certifyExpression x y a) (←certifyExpression x y b)
  if head == some ``HPow.hPow then
    let a := args[args.size-2]!
    return mkApp3 (mkConst ``power) (←F a) args.back! (←certifyExpression x y a)
  let want := mkApp (mkConst ``Bounded) (←F e)
  for decl in ←getLCtx do
    if decl.type.isAppOf ``Bounded && (←isDefEq decl.type want) then return decl.toExpr
  throwError "missing a bound for {e}"

open Lean Meta Elab Tactic in
elab "checked_poly" : tactic => liftMetaTactic1 fun goal => goal.withContext do
  let t ← goal.getType
  let f := t.appArg!
  withLocalDeclD `city (mkConst ``Nat) fun x =>
    withLocalDeclD `payload (mkConst ``Nat) fun y => do
      let e := (mkApp2 f x y).headBeta
      let bound ← certifyExpression x y e
      goal.assign bound
      return none

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem fixed_budget (precision : Nat) {P : Nat → Nat → Nat} (backend : Bounded P) :
    Bounded (Differential751Program.budgetAt precision P) := by
  let W := fun n U => CenterResidualGrids.wordBound n U+2
  have pw : Bounded W := by dsimp only [W,CenterResidualGrids.wordBound]; bound_poly
  have core : Bounded (fun n U => P n (CenterResidualGrids.wordBound n U+2)) := compose backend firstVar pw
  change Bounded (fun n U => Differential751Program.budgetAt precision P n U)
  dsimp only [Differential751Program.budgetAt,OrdinaryRationalExactWork.exactBudget,OrdinaryRationalExactWork.prepareBudget,
    OrdinaryTourBitWork.walkCharge,CenterResidualGrids.budget,CenterResidualGrids.sourceBudget,
    CenterRationalProgram.budget,CenterRationalChart.budget,CenterRationalChart.chartBound,CenterRationalChart.rowBound,
    CenterBitFull.budget,CenterBitSeed.budget,CenterBitSeed.rowBudget,CenterBitSeed.cellBudget,CenterBitSeed.codeBudget,
    CenterBitTranslation.factorBudget,CenterBitTranslation.sourceBudget,CenterBitScaling.scaleUnit,
    CenterBitScaling.roundUnit,CenterBitScaling.passCost,CenterBitScan.scanBudget,CenterBitScan.cellBudget,
    CenterBitScaling.gridCost,CenterBitScaling.updateBudget,CenterBitReaders.readBudget,CenterBitFull.packBudget,
    CenterBitFull.priceBudget,CenterBitFull.edgeBudget,CenterResidualGrids.matrixBudget,CenterResidualGrids.rawBudget,
    CenterResidualGrids.clippedBudget,OrdinaryRepairBitWork.guardBudget,OrdinaryRepairBitWork.repairBudget,
    OrdinaryRepairBitWork.passBudget,OrdinaryRepairBitWork.stepBudget,OrdinaryRepairBitWork.openingBudget,
    OrdinaryRepairBitWork.pickBudget,OrdinaryRepairBitWork.signBudget,CenterResidualGrids.wordBound]
  checked_poly

theorem shell_budget {P : Nat → Nat → Nat} (backend : Bounded P) :
    Bounded (Differential751Program.budget P) :=
  fixed_budget Differential751Program.parameter backend

open OrdinaryRationalExactWork (Input Represents payload)
open RationalInput (Instance score shortest longest)
open private num_cells from OrdinaryRationalExactWork

theorem city_count {n : Nat} (data : Input n) (w : Instance n) (valid : Represents data w) :
    n≤payload data+1 := by
  obtain ⟨nd,full,_⟩ := valid
  have num : (data.map Prod.fst).length=n*n := by rw [←List.toFinset_card_of_nodup nd,full]; simp
  have limit : data.length≤payload data := by simpa [payload] using num_cells (data.map Prod.snd)
  rw [List.length_map] at num
  have : n≤n*n+1 := by cases n <;> nlinarith
  omega

/-- At fixed precision the entire computation, including preparation and
guarded repair, admits a polynomial payload bound as soon as the ordinary
backend's own displayed tariff does. Coefficients and degree are uniform
over all input rational matrices and city counts. -/
theorem full_bound (f : Differential751Program.Backend) (P : Nat → Nat → Nat)
    (correct : Differential751Program.Correct f P) (poly : Bounded P) :
    ∃ A k, ∀ {n : Nat} (data : Input n) (w : Instance n) (_ : Represents data w)
      (_ : ∀ i j,w i j=w j i),
      let t := Differential751Program.program f data
      t.1.Perm (List.range n) ∧
      score w (shortest w).val+(751/1000 : ℚ)*(score w (longest w).val-score w (shortest w).val)≤score w t.1 ∧
      t.2≤A*(payload data+1)^k := by
  obtain ⟨A,k,tariff⟩ := shell_budget poly
  refine ⟨A*2^k,k,?_⟩
  intro n data w valid sym
  obtain ⟨perm,ratio,c⟩ := Differential751Program.differential f P correct data w valid sym
  have size := city_count data w valid
  have l : n+payload data+1≤2*(payload data+1) := by omega
  have b := (c.trans (tariff n (payload data))).trans (Nat.mul_le_mul_left A (Nat.pow_le_pow_left l k))
  exact ⟨perm,ratio,by simpa only [mul_pow,←Nat.mul_assoc] using b⟩

end Differential751Polynomial
#print axioms Differential751Polynomial.full_bound
