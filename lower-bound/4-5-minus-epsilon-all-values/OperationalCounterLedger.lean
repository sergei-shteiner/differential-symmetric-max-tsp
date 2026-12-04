import OperationalCounterBits

/-! A call-by-value evaluator for the denominator-clearing subroutine.
It propagates the actual counts and also accumulates a subtotal: the
bits freshly written by counter additions in false-bit multiply branches.
Other instructions have zero weight in this lower-bound ledger. -/
namespace OperationalCounterLedger
open OperationalCounterBits (word data freshWrites)
open RationalBitPreparation (Word add multiply product Fraction SignedWord clearRows)

structure Receipt (α : Type) where
  result : α × Nat
  writes : Nat

def mul : Word → Word → Receipt Word
  | [],_ => ⟨([],1),0⟩
  | bit::xs,b =>
    let t := mul xs b
    let shifted := false::t.result.1
    if bit then
      let z := add b shifted false
      ⟨(z.1,3+t.result.2+z.2),t.writes⟩
    else
      let updated := 3+t.result.2
      ⟨(shifted,updated),t.writes+updated.size⟩

def prod : List Word → Receipt Word
  | [] => ⟨([true],1),0⟩
  | a::as =>
    let t := prod as
    let v := mul a t.result.1
    ⟨(v.result.1,t.result.2+v.result.2+1),t.writes+v.writes⟩

def rows : List Word → List Fraction → Receipt (List SignedWord)
  | _,[] => ⟨([],1),0⟩
  | before,a::as =>
    let head := prod (a.num::(before++as.map Fraction.den))
    let tail := rows (a.den::before) as
    ⟨((a.negative,head.result.1)::tail.result.1,head.result.2+tail.result.2+8*(before.length+as.length+1)),
      head.writes+tail.writes⟩

theorem mul_result (a b : Word) : (mul a b).result = multiply a b := by
  induction a with
  | nil => rfl
  | cons bit xs ih => cases bit <;> simp only [mul,multiply,ih,Bool.false_eq_true,if_false,if_true]

theorem prod_result (as : List Word) : (prod as).result = product as := by
  induction as with
  | nil => rfl
  | cons a as ih => simp only [prod,product,mul_result,ih]

theorem rows_result (before : List Word) (as : List Fraction) :
    (rows before as).result = clearRows before as := by
  induction as generalizing before with
  | nil => rfl
  | cons a as ih => simp only [rows,clearRows,ih,prod_result]

theorem mul_writes (h : Nat) : (mul (word h) [true]).writes = freshWrites h := by
  induction h with
  | zero => rfl
  | succ h ih =>
    simp only [word,mul,Bool.false_eq_true,if_false,freshWrites,multiply,ih,mul_result]

/-- Every write in the original witness occurs dynamically during the
denominator clearing of the canonical input. -/
theorem included (h : Nat) : freshWrites h ≤ (rows [] ((data h).map Prod.snd)).writes := by
  let f : Fraction := ⟨false,word h,[true]⟩
  let tail : List Fraction := [f,f,f,f,f,f,f,f]
  change freshWrites h ≤ (prod (word h :: (tail.map Fraction.den))).writes + (rows [[true]] tail).writes
  change freshWrites h ≤ ((prod (tail.map Fraction.den)).writes +
    (mul (word h) (prod (tail.map Fraction.den)).result.1).writes) + _
  have one : (prod (tail.map Fraction.den)).result.1 = [true] := rfl
  rw [one,mul_writes]; omega

/-- All other costs can be omitted and the constant-factor obstruction still
holds. The quantified cost is a subtotal produced by the evaluator. -/
theorem no_constant (c : Nat) : ∃ h,
    c*(Differential751Verified.run (data h)).2 < (rows [] ((data h).map Prod.snd)).writes := by
  obtain ⟨h,lt⟩ := OperationalCounterBits.no_constant c
  exact ⟨h,lt_of_lt_of_le lt (included h)⟩

private theorem sum_sq (x y : Nat) : x^2 + y^2 ≤ (x+y)^2 := by nlinarith [Nat.zero_le (x*y)]
private theorem sq_mono {a b : Nat} (h : a ≤ b) : a^2 ≤ b^2 := Nat.pow_le_pow_left h 2
private theorem size_le_value (v : Nat) : v.size ≤ v := Nat.size_le.mpr (Nat.lt_two_pow v)

theorem mul_upper (a b : Word) : (mul a b).writes ≤ (mul a b).result.2^2 := by
  induction a with
  | nil => exact Nat.zero_le _
  | cons bit xs ih =>
    cases bit with
    | false =>
      let c := (mul xs b).result.2
      change (mul xs b).writes + (3+c).size ≤ (3+c)^2
      have use := Nat.add_le_add ih (size_le_value (3+c))
      change (mul xs b).writes + (3+c).size ≤ _ at use
      exact use.trans (by change c^2+(3+c) ≤ (3+c)^2; nlinarith)
    | true =>
      apply ih.trans (sq_mono ?_)
      change _ ≤ 3+(mul xs b).result.2+_; omega

theorem prod_upper (as : List Word) : (prod as).writes ≤ (prod as).result.2^2 := by
  induction as with
  | nil => decide
  | cons a as ih =>
    let x := prod as
    let y := mul a x.result.1
    change x.writes+y.writes ≤ (x.result.2+y.result.2+1)^2
    exact (Nat.add_le_add ih (mul_upper a x.result.1)).trans
      ((sum_sq x.result.2 y.result.2).trans (sq_mono (by omega)))

/-- Uniform in every prefix and every list of signed fractions. This upper
bound covers exactly the same fresh-write subtotal as the lower bound. -/
theorem rows_quadratic (before : List Word) (as : List Fraction) :
    (rows before as).writes ≤ (clearRows before as).2^2 := by
  rw [←rows_result]
  induction as generalizing before with
  | nil => exact Nat.zero_le _
  | cons a as ih =>
    let x := prod (a.num::(before++as.map Fraction.den))
    let y := rows (a.den::before) as
    change x.writes+y.writes ≤ (x.result.2+y.result.2+8*(before.length+as.length+1))^2
    exact (Nat.add_le_add (prod_upper _) (ih _)).trans
      ((sum_sq x.result.2 y.result.2).trans (sq_mono (by omega)))

end OperationalCounterLedger
#print axioms OperationalCounterLedger.rows_result
#print axioms OperationalCounterLedger.no_constant
#print axioms OperationalCounterLedger.rows_quadratic
