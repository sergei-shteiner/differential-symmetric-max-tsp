import OperationalCenterOptimize
import OperationalCenterRadius

/-! End-to-end signed cost-scaling factor on a dense binary chart. The
cancel budget is constructed by nested unary counters before the first
scale. The transition has no abstract optimization or lookup operations. -/
namespace OperationalCenterFactor
open OperationalTrace (Within)
open RationalBitPreparation (SignedWord Word signedValue value)
open CenterBitDistances (Number)
open CenterBitReaders (Cells cells)
open CenterBitSeed (key)
open CenterBitTranslation (Input chart radius rounds source sourceBudget factor)
open CenterFactor (Factor)
open FourFifthsSolver (vertices vertex_mem vertex_values)
open private peak peak_ge from CenterAlgorithm
open private abs_signed from CenterBitTranslation

inductive State (n : Nat) where
  | radiusStep (s : OperationalCenterRadius.State)
  | outer (r : Word) (k remain total : Nat)
  | inner (r : Word) (k remain counter total : Nat)
  | opt (r : Word) (fuel : Nat) (s : OperationalCenterOptimize.State n)
  | done (t : Cells)

def start {n : Nat} (tbl : Input) : State n := .radiusStep (OperationalCenterRadius.start tbl)
def step (n d : Nat) (tbl : Input) (seed : Cells) : State n → State n
  | .radiusStep (.done r k) => .outer r k d 0
  | .radiusStep s => .radiusStep (OperationalCenterRadius.step s)
  | .outer r k 0 a => .opt r a (.descend k 0 seed)
  | .outer r k (i+1) a => .inner r k i n a
  | .inner r k i 0 a => .outer r k i a
  | .inner r k i (j+1) a => .inner r k i j (a+1)
  | .opt _ _ (.done t) => .done t
  | .opt r f s => .opt r f (OperationalCenterOptimize.step tbl r f s)
  | .done t => .done t

private theorem innerTrace (n d : Nat) (tbl : Input) (seed : Cells) (r : Word) (k rem m a : Nat) :
    Within (step n d tbl seed) (.inner r k rem m a) (.outer r k rem (a+m)) (m+1) := by
  induction m generalizing a with
  | zero => exact Within.single _
  | succ m ih =>
    have h := (Within.single (step := step n d tbl seed) (.inner r k rem (m+1) a)).seq (ih (a+1))
    simpa only [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using h

private theorem countTrace (n d : Nat) (tbl : Input) (seed : Cells) (r : Word) (k rem a : Nat) :
    Within (step n d tbl seed) (.outer r k rem a) (.opt r (n*rem+a) (.descend k 0 seed)) (rem*(n+2)+1) := by
  induction rem generalizing a with
  | zero => simpa only [Nat.mul_zero,Nat.zero_add,Nat.zero_mul] using Within.single (step := step n d tbl seed) (.outer r k 0 a)
  | succ m ih =>
    have h := ((Within.single (step := step n d tbl seed) (.outer r k (m+1) a)).seq
      (innerTrace n d tbl seed r k m n a)).seq (ih (a+n))
    simpa only [Nat.mul_succ,Nat.succ_mul,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using h

def budget (n d B : Nat) :=
  3*(n^2*(40*(B+1)+6)+n+3)+2*(B+2)+d*(n+2)+
    (B+3)*OperationalCenterOptimize.unit n d (2*B+1) (sourceBudget n n B)+5

theorem factor_steps (n d B : Nat) (w : Fin n → Fin n → SignedWord) (bounded : ∀ i j,(w i j).2.length≤B)
    (y : Fin n → Fin n → Int) (hy : Factor (vertices n) d y) (previous : Fin n → Fin n → Number) :
    let vs := vertices n
    let tbl := chart vs key w
    let seed := cells vs key previous y
    Within (step n d tbl seed) (start tbl) (.done (factor vs key d seed tbl).1) (budget n d B) := by
  let vs := vertices n
  let tbl := chart vs key w
  let seed := cells vs key previous y
  let r := (radius tbl).1
  let z := fun i j => signedValue (w i j)
  have size : vs.length=n := by simpa [vs] using congrArg List.length (vertex_values n)
  have ⟨eq,rw',rc⟩ := CenterBitTranslation.radius_spec vs key w B bounded
  change value r=CenterAlgorithm.radius vs z at eq
  change r.length≤B at rw'
  change (radius tbl).2≤_ at rc
  rw [size] at rc
  have ks := (CenterBitTranslation.rounds_spec r).2
  have info (i j : Fin n) : (source key tbl r i j).1.length≤2*B+1 ∧
      (source key tbl r i j).2+rounds r≤sourceBudget n n B := by
    have mag : value (w i j).2≤value r := by
      rw [eq,←abs_signed]
      exact (peak_ge vs (fun v => (z i v).natAbs) j (vertex_mem j)).trans
        (peak_ge vs (fun u => peak vs (fun v => (z u v).natAbs)) i (vertex_mem i))
    have ⟨entry,read⟩ := CenterBitTranslation.get_spec vs vertex_mem key (CenterBitSeed.key_injective n)
      n CenterBitSeed.key_length w i j
    have ⟨_,a,b⟩ := CenterBitTranslation.shifted_spec r (w i j) B rw' (bounded i j) mag
    rw [size] at read
    change (CenterBitTranslation.get tbl (key i) (key j)).1=w i j at entry
    dsimp only [source]; rw [entry]
    refine ⟨a,?_⟩
    unfold sourceBudget
    change (CenterBitTranslation.get tbl (key i) (key j)).2≤_ at read
    omega
  have radiusTrace := Within.lift (outer := step n d tbl seed) State.radiusStep
    (fun s => by cases s <;> first | exact Or.inl rfl | exact Or.inr rfl) (OperationalCenterRadius.radius_steps tbl)
  have optTrace := Within.lift (outer := step n d tbl seed) (State.opt r (n*d))
    (fun s => by cases s <;> first | exact Or.inl rfl | exact Or.inr rfl)
    (OperationalCenterOptimize.optimize_steps n d (2*B+1) (sourceBudget n n B) tbl r y hy previous (rounds r) info)
  have count := countTrace n d tbl seed r (rounds r) d 0
  simp only [Nat.add_zero] at count
  let out := CenterBitScaling.optimize vs key d seed (rounds r) (source key tbl r)
  have h := ((((radiusTrace.seq (Within.single (step := step n d tbl seed) (.radiusStep (.done r (rounds r))))).seq
    count).seq optTrace).seq (Within.single (step := step n d tbl seed) (.opt r (n*d) (.done out.1))))
  apply h.mono
  have cost := Nat.mul_le_mul_right (OperationalCenterOptimize.unit n d (2*B+1) (sourceBudget n n B))
    (show rounds r+1≤B+3 by omega)
  unfold budget
  change _+1+(d*(n+2)+1)+((rounds r+1)*_+1)+1≤_
  change (radius tbl).1.length≤B at rw'
  omega
end OperationalCenterFactor
#print axioms OperationalCenterFactor.factor_steps
