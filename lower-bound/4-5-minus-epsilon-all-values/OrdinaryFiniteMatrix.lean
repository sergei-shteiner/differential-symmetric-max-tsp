import OrdinaryFiniteOracle
import CenterResidualGrids
import OrdinaryMaskBitWork
import OrdinaryParityBitWork
import OrdinaryRepairBitWork

/-! Finite matrix construction at the two query boundaries. Only entries in
the active square are evaluated. A contracted graph can therefore forget
its deleted city immediately after its incident prices have been read. -/
namespace OrdinaryFiniteMatrix
open OrdinaryTourBitWork TourAlgorithm
open CenterBitDistances (Number zero val width)
open OrdinaryFiniteOracle (normal)
open CenterResidualGrids (materialize matrixBudget)
open private dense dense_val dense_fit tabulate from OrdinaryRationalExactWork
open private entry entry_spec permTest perm_eq from OrdinaryTourBitWork
open private rangeFrom rangeFrom_spec from OrdinaryRepairBitWork

theorem normal_matrix (m : Matrix) {n B : Nat} (fit : Fits m n B) : normal n (weights m)=weights m := by
  funext i j
  by_cases ok : i<n ∧ j<n
  · simp [normal,ok]
  · have outer := (entry_spec [] m i).1
    unfold normal weights OrdinaryTourBitWork.read
    simp only [if_neg ok,outer,(entry_spec zero _ j).1]
    by_cases hi : i<n
    · have h : n≤j := by omega
      have r : m[i]?.getD [] = [] ∨ m[i]?.getD [] ∈ m := by
        cases e : m[i]? with
        | none => exact Or.inl rfl
        | some a => exact Or.inr (List.mem_iff_getElem?.mpr ⟨i,e⟩)
      have len : (m[i]?.getD []).length≤n := by
        rcases r with eq|hit
        · simp [eq]
        · exact (fit.2 _ hit).1
      rw [List.getElem?_eq_none (len.trans h)]
      rfl
    · rw [List.getElem?_eq_none (fit.1.trans (Nat.le_of_not_gt hi))]
      rfl

private theorem tabulate_window {α : Type} (f : Nat → α × Nat) (k s C : Nat)
    (room : ∀ (i : Nat), (s ≤ i) → (i < s+k) → (f i).2 ≤ C) :
    (tabulate f s k).2≤k*(C+5)+1 := by
  induction k generalizing s with
  | zero => simp [tabulate]
  | succ k ih =>
    have head := room s (by omega) (by omega)
    have tail := ih (s+1) (fun i a b => room i (by omega) (by omega))
    simp only [tabulate,Nat.succ_mul k]
    omega

theorem make_spec (f : Nat → Nat → Number × Nat) (w : Weights) (n B C : Nat)
    (inside : ∀i<n,∀j<n,val (f i j).1=w i j ∧ width (f i j).1≤B ∧ (f i j).2≤C) :
    weights (materialize n f).1=normal n w ∧ Fits (materialize n f).1 n B ∧
    (materialize n f).2≤matrixBudget n C := by

  have grid : (materialize n f).1=dense n (fun i j => (f i j).1) := by
    have H {α : Type} (g : Nat → α × Nat) (k s : Nat) :
        (tabulate g s k).1=(List.range' s k).map (fun i => (g i).1) := by
      induction k generalizing s with
      | zero => simp [tabulate]
      | succ k ih => simp [tabulate,List.range'_succ,ih]
    simp only [materialize,H,dense,←List.range_eq_range']
  refine ⟨?_,?_,?_⟩
  · funext i j; rw [grid,dense_val]; unfold normal
    split
    · rename_i h; exact (inside i h.1 j h.2).1
    · rfl
  · rw [grid]
    refine ⟨by simp [dense],?_⟩
    intro row hr
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hr
    refine ⟨by simp,?_⟩
    intro v hv
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hv
    exact (inside i (List.mem_range.mp hi) j (List.mem_range.mp hj)).2.1
  · apply tabulate_window
    intro i _ hi
    apply tabulate_window
    intro j _ hj
    exact (inside i (by omega) j (by omega)).2.2

def contract (m : Matrix) (n h l r : Nat) :=
  materialize n (OrdinaryParityBitWork.contractRead m n h l r)

theorem contract_spec (m : Matrix) (n h l r B : Nat) (fit : Fits m (n+1) B)
    (hh : h<n) (lh : l<n) (rh : r<n) :
    weights (contract m n h l r).1 = normal n (OrdinaryParity.contracted (weights m) n h l r) ∧
    Fits (contract m n h l r).1 n B ∧ (contract m n h l r).2≤matrixBudget n (12*n+30) := by
  apply make_spec
  intro i _ j _
  exact OrdinaryParityBitWork.contract_spec m n h l r i j B fit hh lh rh

def mask (m : Matrix) (n : Nat) (rs : List (List Nat)) :=
  materialize n (OrdinaryMaskBitWork.maskedRead m rs)

def maskBudget (n : Nat) := matrixBudget n (OrdinaryMaskBitWork.testBudget n n n+4*n+7)

theorem mask_spec (m : Matrix) {n B : Nat} (fit : Fits m n B) (rs : List (List Nat))
    (rows : rs.length≤n) (size : rs.flatten.length≤n) :
    weights (mask m n rs).1=OrdinaryTransferMatchings.masked rs (weights m) ∧
    Fits (mask m n rs).1 n B ∧ (mask m n rs).2≤maskBudget n := by
  have h := make_spec (OrdinaryMaskBitWork.maskedRead m rs) (OrdinaryTransferMatchings.masked rs (weights m))
    n B _ (fun i hi j hj => OrdinaryMaskBitWork.masked_spec m fit rs i j n n n rows size hi.le hj.le)
  refine ⟨h.1.trans ?_,h.2⟩
  funext i j
  by_cases inside : i<n ∧ j<n
  · simp [normal,inside]
  · have w := congrFun (congrFun (normal_matrix m fit) i) j
    simp only [normal,if_neg inside] at w ⊢
    unfold OrdinaryTransferMatchings.masked; split <;> first | rfl | exact w

/-- Validate a list of city labels and return a dependent tour in both cases. -/
def check (n : Nat) (out : List Nat) : Tour (List.range n) × Nat :=
  let ids := rangeFrom 0 n
  let c := permTest out ids.1
  let t : Tour (List.range n) := if ok : c.1 then ⟨out,by
    apply List.isPerm_iff.mp
    simpa only [c,ids,perm_eq,rangeFrom_spec,←List.range_eq_range'] using ok⟩
    else ⟨ids.1,by simp [ids,rangeFrom_spec,←List.range_eq_range']⟩
  (t,ids.2+c.2+3)

def checkBudget (n : Nat) := 5*n+6+n*(n*(2*(n+1)+3)+3)

theorem check_spec (n : Nat) (out : List Nat) (hp : out.Perm (List.range n)) :
    (check n out).1.val=out ∧ (check n out).2≤checkBudget n := by
  have len := hp.length_eq.trans (List.length_range n)
  have bound : OrdinaryRepairBitWork.Within n out := fun a ha => (List.mem_range.mp (hp.mem_iff.mp ha)).le
  have h := OrdinaryRepairBitWork.permutation_budget out (List.range n) n n bound (List.length_range n).le
  rw [len] at h
  simp only [check,rangeFrom_spec,←List.range_eq_range',perm_eq,dif_pos (List.isPerm_iff.mpr hp)]
  unfold checkBudget
  exact ⟨by trivial,by omega⟩

end OrdinaryFiniteMatrix
#print axioms OrdinaryFiniteMatrix.contract_spec
#print axioms OrdinaryFiniteMatrix.mask_spec
#print axioms OrdinaryFiniteMatrix.check_spec
