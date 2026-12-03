import OrdinaryFiniteMatrix
import Differential751Program

/-! The ordinary tour on a large graph, including each freshly constructed
contracted matrix and all odd-order guesses. Its only parameter is the even
constructor on a finite, nonnegative, symmetric matrix of sufficient size. -/
namespace OrdinaryLargeParity
open OrdinaryTourBitWork (Matrix weights Fits)
open OrdinaryFiniteOracle (even ordinary normal)
open OrdinaryFiniteMatrix (contract check)
open OrdinaryParityBitWork (oddTour)
open OrdinaryFallbackLocal (radius)
open Differential751Program (Backend)
open TourAlgorithm (Tour)
open private odd odd_spec from OrdinaryParity

def EvenCorrect (f : Backend) (P : Nat → Nat → Nat) : Prop :=
  ∀ n, radius≤n → n%2=0 → ∀ (m : Matrix) B, Fits m n B →
    (∀ i j,weights m i j=weights m j i) → (∀i j,0≤weights m i j) →
    (f n m).1 = even (List.range n) (weights m) ∧ (f n m).2≤P n B

private def parity : Nat → Bool × Nat
  | 0 => (true,1)
  | k+1 => let t := parity k; (!t.1,t.2+3)

private theorem parity_spec (n : Nat) : (parity n).1=decide (n%2=0) ∧ (parity n).2=3*n+1 := by
  induction n with
  | zero => exact ⟨rfl,rfl⟩
  | succ n ih =>
    have h : (n+1)%2=0 ↔ ¬n%2=0 := by omega
    by_cases q : n%2=0 <;> simp [parity,ih.1,ih.2,h,q,Nat.mul_add,Nat.add_assoc]

def trial (f : Backend) (m : Matrix) (n h l r : Nat) :=
  let g := contract m n h l r
  let z := f n g.1
  (z.1,g.2+z.2+2)

def trialBudget (P : Nat → Nat → Nat) (n B : Nat) :=
  CenterResidualGrids.matrixBudget n (12*n+30)+P n B+2

private theorem trial_spec (f : Backend) (P : Nat → Nat → Nat) (ok : EvenCorrect f P)
    (m : Matrix) {n B : Nat} (fit : Fits m (n+1) B) (large : radius≤n) (evenN : n%2=0)
    (sym : ∀ i j,weights m i j=weights m j i) (nn : ∀i j,0≤weights m i j)
    (h l r : Nat) (hh : h<n) (lh : l<n) (rh : r<n) :
    (trial f m n h l r).1 = even (List.range n) (OrdinaryParity.contracted (weights m) n h l r) ∧
    (trial f m n h l r).2≤trialBudget P n B := by
  obtain ⟨eq,hf,c⟩ := OrdinaryFiniteMatrix.contract_spec m n h l r B fit hh lh rh
  let w := OrdinaryParity.contracted (weights m) n h l r
  have hs := OrdinaryFiniteOracle.symmetric n w (OrdinaryParity.contracted_sym _ sym n h l r)
  have hn := OrdinaryFiniteOracle.nonnegative n w (OrdinaryParity.contracted_nn _ nn n h l r)
  have ⟨e,b⟩ := ok n large evenN _ B hf (eq ▸ hs) (eq ▸ hn)
  constructor
  · change (f _ _).1=_
    rw [e,eq]
    simp only [even,List.length_range,OrdinaryFiniteOracle.idempotent]
  · change (contract m n h l r).2+(f n _).2+2≤_
    exact Nat.add_le_add_right (Nat.add_le_add c b) 2

def program (f : Backend) : Backend := fun n m =>
  let p := parity n
  if p.1 then let z := f n m; (z.1,p.2+z.2+2)
  else
    match n with
    | 0 => (⟨[],.nil⟩,p.2+2)
    | k+1 =>
      let o := oddTour m k (trial f m k)
      let t := check (k+1) o.1
      (t.1,p.2+o.2+t.2+4)

def budget (P : Nat → Nat → Nat) (n B : Nat) :=
  3*n+1+P n B+
    OrdinaryParityBitWork.oddBound (n-1) B (trialBudget P (n-1) B)+OrdinaryFiniteMatrix.checkBudget n+4

theorem correct (f : Backend) (P : Nat → Nat → Nat) (ok : EvenCorrect f P) :
    Differential751Program.Correct (program f) (budget P) := by
  intro n hn m B fit sym nn
  have radiusRoom : radius+1≤TourAlgorithm.cutoff Differential751Program.parameter := by
    norm_num [TourAlgorithm.cutoff,TourAlgorithm.capacity,TourAlgorithm.layers,Differential751Program.parameter]
  have dim := radiusRoom.trans hn
  have ext := OrdinaryFiniteMatrix.normal_matrix m fit
  have p := parity_spec n
  by_cases evenN : n%2=0
  · have ⟨eq,b⟩ := ok n (by omega) evenN m B fit sym nn
    simp only [program,p.1,decide_eq_true evenN,if_true,p.2,ordinary,
      OrdinaryParity.fromEven,List.length_range,if_pos evenN,ext,eq]
    exact ⟨by trivial,by unfold budget; omega⟩
  · cases n with
    | zero => simp at evenN
    | succ k =>
      have room : radius≤k := by omega
      have ke : k%2=0 := by omega
      have size : 3≤k := by change 1000000≤k at room; omega
      obtain ⟨er,c⟩ := OrdinaryParityBitWork.odd_spec m k B (trialBudget P k B) fit even (trial f m k)
        (fun h hh l lh r rh => trial_spec f P ok m fit room ke sym nn h l r hh lh rh)
      have good := (odd_spec 7511 10000 (by decide) even OrdinaryFiniteOracle.even_ratio
        (weights m) sym nn k size ke).1
      obtain ⟨ec,cc⟩ := OrdinaryFiniteMatrix.check_spec _ _ (er ▸ good)
      have enough : ¬k+1<5 := by change 1000000≤k at room; omega
      constructor
      · apply Subtype.ext
        simp only [program,p.1,decide_eq_false_iff_not.mpr evenN,Bool.false_eq_true,if_false,ec,er,
          ordinary,OrdinaryParity.fromEven,List.length_range,ext,if_neg evenN,if_neg enough,
          Nat.add_sub_cancel,dif_pos (List.isPerm_iff.mpr good)]
        exact (OrdinaryFiniteMatrix.check_spec _ _ good).1
      · simp only [program,p.1,decide_eq_false_iff_not.mpr evenN,Bool.false_eq_true,if_false,p.2]
        unfold budget
        simp only [Nat.add_sub_cancel]
        omega

end OrdinaryLargeParity
#print axioms OrdinaryLargeParity.correct
