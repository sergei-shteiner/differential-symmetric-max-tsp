import Differential751Verified
import Mathlib.Data.Nat.Size

/-! Compare the actual charge returned by the three-city exact branch
against one explicit alternative bit-cost rule. If each natural addition
materializes its entire result as a fresh binary word, the writes for
one sequence of counter updates alone exceed every constant multiple
of the returned charge. The program still admits polynomial overhead
for this example. No claim about native wall-clock time is made here. -/
namespace OperationalCounterBits
open RationalBitPreparation (Word multiply)
open OrdinaryRationalExactWork (Input prepare payload)
open private tabulate splitInput matrix fetch doubled from OrdinaryRationalExactWork

def word : Nat → Word
  | 0 => [true]
  | h+1 => false :: word h

private def keys : List (OrdinaryRationalExactWork.Key 3) :=
  [(0,0),(0,1),(0,2),(1,0),(1,1),(1,2),(2,0),(2,1),(2,2)]

private theorem keys_eq : OrdinaryRationalSerialization.keys 3 = keys := by decide

def data (h : Nat) : Input 3 := keys.map (fun k => (k,⟨false,word h,[true]⟩))
def instanceAt (h : Nat) : RationalInput.Instance 3 := fun _ _ => ((2^h : Nat) : ℚ)

theorem word_bits (h : Nat) : (2^h : Nat).bits = word h := by
  induction h with
  | zero => exact Nat.one_bits
  | succ h ih =>
    rw [pow_succ, Nat.mul_comm, Nat.bit0_bits _ (by positivity),ih]
    rfl

theorem encoded (h : Nat) : OrdinaryRationalSerialization.encode (instanceAt h) = data h := by
  have num : (instanceAt h 0 0).num.natAbs = 2^h := by simp [instanceAt,Int.natAbs_pow]
  have sg : decide ((instanceAt h 0 0).num < 0) = false := by simp [instanceAt]
  have den : (instanceAt h 0 0).den.bits = [true] := by simp [instanceAt]
  unfold OrdinaryRationalSerialization.encode data
  rw [keys_eq]
  apply List.map_congr_left
  intro k _
  change (k,RationalBitPreparation.encode (instanceAt h 0 0)) = _
  simp only [RationalBitPreparation.encode,sg,num,den,word_bits]

/-- The first numerator product in denominator clearing multiplies the
long numerator by the product of the other denominators, which is one.
The false-bit branch adds three to its suffix's returned counter. -/
theorem multiplication (h : Nat) : multiply (word h) [true] = (word h,3*h+17) := by
  induction h with
  | zero => rfl
  | succ h ih => simp only [word,multiply,ih,Bool.false_eq_true,if_false]; congr 1; omega

set_option maxHeartbeats 2000000 in
theorem preparation (h : Nat) : (prepare (data h)).2 = 27*h+2861 := by
  have one : multiply [true] [true] = ([true],17) := rfl
  simp only [prepare,data,keys,List.map_cons,List.map_nil,splitInput,RationalBitPreparation.clearRows,
    RationalBitPreparation.product,List.nil_append,List.cons_append,List.length_cons,Prod.snd,Prod.fst,
    one,multiplication,matrix,tabulate,fetch,OrdinaryRoundedTableWork.unaryEq,List.length_nil,
    Bool.and_self, Bool.and_true, Bool.true_and, Bool.false_and, Bool.and_false,if_true, Bool.false_eq_true,if_false]
  omega

theorem payload_eq (h : Nat) : payload (data h) = 9*(h+4) := by
  have hw : (word h).length = h+1 := by
    induction h with
    | zero => rfl
    | succ h ih => simpa [word] using ih
  simp [payload,data,keys,RationalBitPreparation.inputVolume,hw]; omega

/-- On this valid family the actual counter grows at most linearly. -/
theorem linear_charge : ∃ S : Nat, ∀ h,
    (Differential751Verified.run (data h)).2 ≤ S*(h+1) := by
  use OrdinaryTourBitWork.catalogBound 4+10000000
  intro h
  have valid := OrdinaryRationalSerialization.valid (instanceAt h)
  rw [encoded] at valid
  have fit := (OrdinaryRationalExactWork.prepare_spec (data h) _ valid).2.1
  have scan := (OrdinaryTourBitWork.small_spec (prepare (data h)).1 3 _ 4 (by decide) fit).2
  rw [payload_eq] at scan
  change 11 + ((prepare (data h)).2 + (OrdinaryTourBitWork.small (prepare (data h)).1 3).2 + 3) + 2 ≤ _
  rw [preparation]; unfold OrdinaryTourBitWork.walkCharge at scan
  rw [Nat.mul_add _ h 1, Nat.add_mul, Nat.mul_one]
  omega

/-- Count writes of the successive counter values for the leading false
bits under a model that materializes a fresh full binary word for every
natural addition. All other operations contribute zero to this subtotal. -/
def freshWrites : Nat → Nat
 | 0 => 0
 | h+1 => freshWrites h + (multiply (word (h+1)) [true]).2.size

/-- There are h writes, each of width at most the last counter's width. -/
theorem upper_writes (h : Nat) : freshWrites h ≤ h*(3*h+17).size := by
  induction h with
  | zero => simp [freshWrites]
  | succ h ih =>
    change freshWrites h + (multiply (word (h+1)) [true]).2.size ≤ (h+1)*(3*(h+1)+17).size
    rw [multiplication,Nat.succ_mul h _]
    exact Nat.add_le_add_right (ih.trans (Nat.mul_le_mul_left h (Nat.size_le_size (by omega : 3*h+17 ≤ 3*(h+1)+17)))) _

/-- An elementary polynomial upper bound in this family's input width. -/
theorem polynomial_writes (h : Nat) : freshWrites h ≤ h*(3*h+17) :=
  (upper_writes h).trans (Nat.mul_le_mul_left h (Nat.size_le.mpr (Nat.lt_two_pow _)))

theorem suffix_writes (a b : Nat) : b*a.size ≤ freshWrites (a+b) := by
  induction b with
  | zero => simp
  | succ b ih =>
    change (b+1)*a.size ≤ freshWrites (a+b) + (multiply (word (a+b+1)) [true]).2.size
    rw [multiplication,Nat.succ_mul]
    exact Nat.add_le_add ih (Nat.size_le_size (by omega))

/-- No fixed multiple of the endpoint's counter pays for this subtotal
under the fresh binary result rule. The input family has three cities. -/
theorem no_constant (C : Nat) : ∃ m,
    C*(Differential751Verified.run (data m)).2 < freshWrites m := by
  obtain ⟨S,rate⟩ := linear_charge
  let h := 2^(3*C*S)
  have hz : 0 < h := by dsimp [h]; positivity
  have digits : h.size = 3*C*S+1 := Nat.size_pow
  have size : h+h+1 ≤ 3*h := by omega
  have bound := Nat.mul_le_mul_left C ((rate (h+h)).trans (Nat.mul_le_mul_left S size))
  have more : C*(S*(3*h)) < h*h.size := by rw [digits]; nlinarith
  exact ⟨h+h,bound.trans_lt (more.trans_le (suffix_writes h h))⟩

end OperationalCounterBits
#print axioms OperationalCounterBits.encoded
#print axioms OperationalCounterBits.preparation
#print axioms OperationalCounterBits.linear_charge
#print axioms OperationalCounterBits.upper_writes
#print axioms OperationalCounterBits.polynomial_writes
#print axioms OperationalCounterBits.no_constant
