import OperationalCenterChart

/-! Compare the operational chart construction with the production
charge on the same input. Both visit every fetch on the same cleared
key/value stream. The comparison retains these individual fetch costs. -/
namespace OperationalCenterChart
open OperationalTrace (Within)
open OrdinaryRationalExactWork (Input Key Represents)
open RationalInput (Instance)
open RationalBitPreparation (SignedWord clearRows)
open CenterBitScaling (mapMeter)
open FourFifthsSolver (vertices vertex_values)
open private matrix tabulate fetch splitInput from OrdinaryRationalExactWork
open private makeRow from CenterRationalChart
open private ids ids_spec code from CenterBitSeed

private def charges (xs : List α) (f : α → Nat) := (xs.map f).sum

private theorem chargeLe (xs : List α) (f g : α → Nat) (h : ∀x, f x≤g x) : charges xs f ≤ charges xs g := by
  induction xs with
  | nil => rfl
  | cons x xs ih => exact Nat.add_le_add (h x) ih

private theorem chargeConst (xs : List α) (k : Nat) : charges xs (fun _ => k) = xs.length*k := by
  induction xs with
  | nil => simp [charges]
  | cons x xs h => change k + charges xs _ = _; rw [h]; simp [Nat.succ_mul,Nat.add_comm]

private theorem chargeShift (xs : List α) (f : α → Nat) (k : Nat) :
    charges xs (fun x => f x + k) = charges xs f + xs.length*k := by
  induction xs with
  | nil => simp [charges]
  | cons x xs h =>
    change (f x+k)+charges xs _ = (f x+charges xs f)+(xs.length+1)*k
    rw [h,Nat.succ_mul]; omega

private theorem tabCharge (f : Nat → α × Nat) (start k : Nat) :
    (tabulate f start k).2 = charges (List.range' start k) (fun i => (f i).2+5) + 1 := by
  induction k generalizing start with
  | zero => rfl
  | succ k ih =>
    simp only [tabulate,List.range'_succ,ih]
    change _ = ((f start).2+5+charges _ _)+1
    omega

private theorem mapCharge (f : α → β × Nat) (xs : List α) :
    (mapMeter f xs).2 = charges xs (fun i => (f i).2+2) + 1 := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    simp only [mapMeter,ih]
    change _ = ((f i).2+2+charges _ _)+1
    omega

private theorem chargeRange (n : Nat) (f : Nat → Nat) :
    charges (List.range' 0 n) f = charges (vertices n) (fun i => f i.val) := by
  simp [←List.range_eq_range',←vertex_values n,charges,List.map_map,Function.comp_def]

private def physical {n} (ks : List (Key n)) (vs : List SignedWord) (i : Nat) :=
  tabulate (fun j => fetch i j ks vs) 0 n

private def annotated {n} (ks : List (Key n)) (vs : List SignedWord) :=
  mapMeter (fun i => let r := makeRow ks vs (vertices n) i; let k := code i.val
                     ((k.1,r.1),r.2+k.2+1)) (vertices n)

private theorem rowTime {n} (ks : List (Key n)) (vs : List SignedWord) (i : Fin n) :
    (physical ks vs i.val).2 ≤ (makeRow ks vs (vertices n) i).2 ∧ 6*n ≤ (makeRow ks vs (vertices n) i).2 := by
  let t (j : Fin n) := (code j.val).2+(fetch i.val j.val ks vs).2+4+2
  have size : (vertices n).length=n := by simpa using congrArg List.length (vertex_values n)
  have top : (makeRow ks vs (vertices n) i).2=charges (vertices n) t+1 := by
    unfold makeRow; rw [mapCharge]
  have core := chargeLe (vertices n) (fun j => (fetch i.val j.val ks vs).2+5) t
    (fun j => by dsimp [t]; omega)
  have low := chargeLe (vertices n) (fun _ => 6) t (fun j => by dsimp [t]; omega)
  rw [chargeConst,size] at low
  rw [top,physical,tabCharge,chargeRange]
  exact ⟨Nat.add_le_add_right core 1,by omega⟩

private theorem tableTime {n} (ks : List (Key n)) (vs : List SignedWord) :
    (matrix ks vs).2 ≤ (annotated ks vs).2+2*n ∧ n*(6*n+3) ≤ (annotated ks vs).2 := by
  let t (i : Fin n) := (makeRow ks vs (vertices n) i).2+(code i.val).2+1+2
  have size : (vertices n).length=n := by simpa using congrArg List.length (vertex_values n)
  have cc : (annotated ks vs).2=charges (vertices n) t+1 := by unfold annotated; rw [mapCharge]
  have a := chargeLe (vertices n) (fun i => (physical ks vs i.val).2+5) (fun i => t i+2)
    (fun i => by have h := (rowTime ks vs i).1; dsimp [t]; omega)
  have b := chargeLe (vertices n) (fun _ => 6*n+3) t
    (fun i => by have h := (rowTime ks vs i).2; dsimp [t]; omega)
  rw [chargeShift (vertices n) t 2,size] at a
  rw [chargeConst,size] at b
  change (tabulate (physical ks vs) 0 n).2 ≤ _ ∧ _
  rw [cc,tabCharge,chargeRange]
  constructor <;> omega

/-- Uniform multiplier for the actual counter on this input, including
small or tied instances and all bit widths. -/
theorem metered {n} (data : Input n) (w : Instance n) (valid : Represents data w) :
    Within step (start data) (.done (CenterRationalChart.prepare data).1) (8*(CenterRationalChart.prepare data).2) := by
  let s := splitInput data
  let a := clearRows [] s.1.2
  let m := matrix s.1.1 a.1
  let c := annotated s.1.1 a.1
  have old : (OrdinaryRationalExactWork.prepare data).2=s.2+a.2+m.2+5 := rfl
  have chart : (CenterRationalChart.prepare data).2=s.2+a.2+(3*n+1)+c.2+4 := by
    simp only [CenterRationalChart.prepare,(ids_spec n).1,(ids_spec n).2]
    rfl
  obtain ⟨a1,a2⟩ := tableTime s.1.1 a.1
  change m.2≤c.2+2*n at a1
  change n*(6*n+3)≤c.2 at a2
  apply (prepare_charge data w valid).mono
  rw [old,chart]
  unfold OperationalCityNames.budget
  nlinarith only [a1,a2,Nat.zero_le s.2,Nat.zero_le a.2,Nat.zero_le n,Nat.zero_le (n*n)]

end OperationalCenterChart
#print axioms OperationalCenterChart.metered
