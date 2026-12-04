import OperationalFactorAlphabet
import OperationalFactorGrid
import OperationalFactorRound

/-! Prepare every rounded factor price from the signed binary matrix.
The alphabet, maximum, cell accesses and quotient loops are all stepped. -/
namespace OperationalFactorPrices
open OperationalTrace (Within)
open OrdinaryInitialOptimization (EdgeId label complete)
open OrdinaryTourBitWork (Matrix)
open CenterBitDistances (Number)
open OrdinaryRoundedTableWork (Table cell maximum prepare)
open OrdinaryFactorLocalInput (alphabet)
open OrdinaryFactorLocalComplexity (wrap)
open private build from OrdinaryRoundedTableWork
open private wrap_spec from OrdinaryFactorLocalComplexity

inductive State (n : Nat) where
  | alphabet (s : OperationalFactorAlphabet.State n)
  | maximum (ids : List (EdgeId n)) (s : OperationalFactorGrid.State)
  | build (d : Number) (es : List (EdgeId n)) (saved : Table n)
  | cell (d : Number) (e : EdgeId n) (es : List (EdgeId n)) (saved : Table n) (s : OperationalFactorGrid.State)
  | rounding (d : Number) (e : EdgeId n) (es : List (EdgeId n)) (saved : Table n) (s : OperationalFactorRound.State)
  | emit (saved out : Table n)
  | done (t : Table n)

def start (n : Nat) : State n := .alphabet (.start,[])
def step {n : Nat} (p : Nat) (m : Matrix) : State n → State n
  | .alphabet (.done ids _,[]) => .maximum ids (OperationalFactorGrid.startMax n m)
  | .alphabet sub => .alphabet (OperationalFactorAlphabet.step sub)
  | .maximum ids (.number d,[]) => .build d ids []
  | .maximum ids sub => .maximum ids (OperationalFactorGrid.step sub)
  | .build _ [] saved => .emit saved []
  | .build d (e::es) saved => .cell d e es saved (OperationalFactorGrid.startCell m (label e).1 (label e).2)
  | .cell d e es saved (.number x,[]) => .rounding d e es saved (.round p d x,[])
  | .cell d e es saved sub => .cell d e es saved (OperationalFactorGrid.step sub)
  | .rounding d e es saved (.integer q,[]) => .build d es ((e,q)::saved)
  | .rounding d e es saved sub => .rounding d e es saved (OperationalFactorRound.step sub)
  | .emit [] out => .done out
  | .emit (v::vs) out => .emit vs (v::out)
  | .done t => .done t

private theorem emit {n : Nat} (p : Nat) (m : Matrix) (saved out : Table n) :
    Within (step p m) (.emit saved out) (.done (saved.reverse++out)) (saved.length+1) := by
  induction saved generalizing out with
  | nil => exact Within.single _
  | cons v vs ih =>
    have t := (Within.single (step:=step p m) (.emit (v::vs) out)).seq (ih (v::out))
    simpa [List.reverse_cons,List.append_assoc,Nat.add_comm 1] using t

private theorem build_steps (n p : Nat) (m : Matrix) (d : Number) (es : List (EdgeId n)) (saved : Table n) :
    let b := build n p m d es
    Within (step p m) (.build d es saved) (.done (saved.reverse++b.1))
      ((n+8)*b.2+saved.length+2) := by
  induction es generalizing saved with
  | nil =>
    apply ((Within.single (step:=step p m) (.build d [] saved)).seq (emit p m saved [])).mono
    simp only [build,Nat.mul_one]; omega
  | cons e es ih =>
    let x := cell n m (label e).1 (label e).2
    let r := OrdinaryRoundedTableWork.round p d x.1
    let v := (e,r.1)
    have ca := Within.lift (outer:=step p m) (State.cell d e es saved)
      (fun ⟨c,k⟩ => by
      cases c <;> try exact Or.inl rfl
      cases k <;> first | exact Or.inl rfl | exact Or.inr rfl)
      (OperationalFactorGrid.cell_steps m n (label e).1 (label e).2 ((complete n).left e).isLt ((complete n).right e).isLt)
    have ro := Within.lift (outer:=step p m) (State.rounding d e es saved)
      (fun ⟨c,k⟩ => by
      cases c <;> try exact Or.inl rfl
      cases k <;> first | exact Or.inl rfl | exact Or.inr rfl)
      (OperationalFactorRound.round_steps p d x.1 [])
    have a := (Within.single (step:=step p m) (.build d (e::es) saved)).seq ca
    have b := (a.seq (Within.single (step:=step p m) (.cell d e es saved (.number x.1,[])))).seq ro
    have t := (b.seq (Within.single (step:=step p m) (.rounding d e es saved (.integer r.1,[])))).seq (ih (v::saved))
    simp only [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons] at t
    apply t.mono
    have hc := Nat.mul_le_mul_right x.2 (show n+3 ≤ n+8 by omega)
    have hr := Nat.mul_le_mul_right r.2 (show 5 ≤ n+8 by omega)
    change 1 + (n+3)*x.2+1+5*r.2+1+((n+8)*(build n p m d es).2+(saved.length+1)+2) ≤
      (n+8)*(x.2+r.2+(build n p m d es).2+5)+saved.length+2
    simp only [Nat.mul_add]; omega

def rate (n : Nat) := (n+8)*(5*n^2+8)
theorem prepare_steps (n p : Nat) (m : Matrix) :
    Within (step p m) (start n) (.done (prepare n p m).1) (rate n*(prepare n p m).2) := by
  let ids := (alphabet n).1
  let a := (alphabet n).2
  let opts := none::(wrap ids).1
  let D := maximum n m
  let b := build n p m D.1 ids
  have al := Within.lift (outer:=step p m) State.alphabet
    (fun ⟨c,k⟩ => by
      cases c <;> try exact Or.inl rfl
      cases k <;> first | exact Or.inl rfl | exact Or.inr rfl)
    (OperationalFactorAlphabet.setup n)
  have mx := Within.lift (outer:=step p m) (State.maximum ids)
    (fun ⟨c,k⟩ => by
      cases c <;> try exact Or.inl rfl
      cases k <;> first | exact Or.inl rfl | exact Or.inr rfl)
    (OperationalFactorGrid.maximum_steps n m)
  have x := (al.seq (Within.single (step:=step p m) (.alphabet (.done ids opts,[])))).seq mx
  have z := (x.seq (Within.single (step:=step p m) (.maximum ids (.number D.1,[])))).seq
    (build_steps n p m D.1 ids [])
  apply z.mono
  have len : ids.length ≤ n^2 := (OrdinaryFactorLocalInput.alphabet_spec n).2.2.1
  change (n+3)*(a+(wrap ids).2+2)+1+(n+3)*D.2+1+((n+8)*b.2+0+2) ≤
    rate n*(a+D.2+b.2+5)
  rw [wrap_spec]
  let base := a+D.2+b.2+5
  have one : 1 ≤ base := by dsimp [base]; omega
  have idsLe : 5*ids.length ≤ 5*n^2 := by omega
  have lhs : (n+3)*(a+(5*ids.length+1)+2)+1+(n+3)*D.2+1+((n+8)*b.2+0+2) ≤
      (n+8)*(base+5*n^2+3) := by
    have h1 := Nat.mul_le_mul (show n+3 ≤ n+8 by omega)
      (show a+(5*ids.length+1)+2 ≤ a+(5*n^2+1)+2 by omega)
    have h2 := Nat.mul_le_mul_right D.2 (show n+3≤n+8 by omega)
    dsimp only [base]; simp only [Nat.mul_add] at *; omega
  apply lhs.trans
  rw [rate,Nat.mul_assoc]
  apply Nat.mul_le_mul_left
  rw [Nat.add_mul]
  have pay := Nat.mul_le_mul_left (5*n^2) one
  dsimp only [base] at *; simp only [Nat.mul_one] at *; omega
end OperationalFactorPrices
#print axioms OperationalFactorPrices.prepare_steps
