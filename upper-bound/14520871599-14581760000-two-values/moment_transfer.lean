import weighted_transfer

/-! Integer arithmetic for a labelled graph with any certified pin and odd
totals p,o on k equally probable words. Checker/contact density is c/d.
No instance-specific constants, girth, or completeness assumptions are built in. -/
namespace GraphMomentTransfer

private theorem rearrange (a b c : Nat) : a*(b*c) = b*(a*c) := Nat.mul_left_comm _ _ _

/-- The two recorded moments must be for one and the same global assignment. -/
theorem combine (a b k p o m pins odd ep eo : Nat)
    (hp : p*m ≤ k*pins+ep) (ho : o*m ≤ k*odd+eo) :
    (a*p+b*o)*m ≤ k*(a*pins+b*odd)+(a*ep+b*eo) := by
  have h := Nat.add_le_add (Nat.mul_le_mul_left a hp) (Nat.mul_le_mul_left b ho)
  rw [Nat.add_mul, Nat.mul_assoc, Nat.mul_assoc, Nat.mul_add k]
  rw [Nat.mul_add, Nat.mul_add, rearrange a k, rearrange b k] at h
  omega

/-- Generic moment-to-deficit step. -/
theorem no_loss (k mean decoderScale sheets blocks score error lost : Nat)
    (src : mean*blocks ≤ k*score+error) (upper : sheets*score ≤ decoderScale*lost) :
    mean*(sheets*blocks) ≤ (k*decoderScale)*lost+sheets*error := by
  have h := Nat.mul_le_mul_left sheets src
  rw [Nat.mul_add, rearrange sheets mean, rearrange sheets k] at h
  have t := Nat.add_le_add_right (Nat.mul_le_mul_left k upper) (sheets*error)
  exact Nat.le_trans h (by simpa only [Nat.mul_assoc] using t)

/-- Integer form of reward = budget - loss, allowing fractional density. -/
theorem budget_bound (k mean scale num den units error reward lost : Nat)
    (loss : mean*units ≤ (k*scale)*lost+error)
    (budget : den*(reward+lost) = num*units) :
    den*(mean*units) + (k*scale)*(den*reward) ≤ (k*scale)*(num*units)+den*error := by
  have h := Nat.mul_le_mul_left den loss
  rw [Nat.mul_add, rearrange den (k*scale)] at h
  rw [← budget, Nat.mul_add den, Nat.mul_add (k*scale)]
  omega

def binaryBudgetNumerator (edges c d : Nat) : Nat := 8*edges*(c+d)
def ternaryBudgetNumerator (edges c d num den : Nat) : Nat :=
  edges*(12*num*d + 4*den*d + 16*den*c)

/-- Cut expansion lambda=(a+2b)/(a+b), graph has e edges, and c/d
checkers per contact. The conclusion allows finite signed-source error. -/
theorem binary_no (a b k p o m pins odd ep eo sheets u changes rail loss reward e c d : Nat)
    (hp : p*m ≤ k*pins+ep) (ho : o*m ≤ k*odd+eo)
    (pinDamage : sheets*pins ≤ u+changes) (oddDamage : sheets*odd ≤ u+2*changes)
    (expansion : (a+2*b)*changes ≤ (a+b)*rail) (physical : u+rail ≤ 2*loss)
    (cities : d*(reward+loss)=binaryBudgetNumerator e c d*(sheets*m)) :
    d*((a*p+b*o)*(sheets*m)) + (k*(2*(a+b)))*(d*reward) ≤
      (k*(2*(a+b)))*(binaryBudgetNumerator e c d*(sheets*m))+d*(sheets*(a*ep+b*eo)) := by
  have h₁ := WeightedParityTransfer.interpolate a b _ _ _ _ _ _
    pinDamage oddDamage expansion physical
  have h₂ : sheets*(a*pins+b*odd) ≤ (2*(a+b))*loss := by
    have h := WeightedParityTransfer.lift_score a b sheets pins odd loss h₁
    simpa only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using h
  have h₃ := no_loss _ _ _ _ _ _ _ _ (combine _ _ _ _ _ _ _ _ _ _ hp ho) h₂
  exact budget_bound _ _ _ _ _ _ _ _ _ h₃ cities

/-- Ternary rewards are in units of 1/num. The visible palette is
{0,2*den/num,2}. Expansion num/den pays global pins directly. -/
theorem ternary_no (num den k p m pins ep sheets u changes rail loss reward e c d : Nat)
    (hp : p*m ≤ k*pins+ep) (pinDamage : sheets*pins ≤ u+changes)
    (expansion : num*changes ≤ den*rail) (physical : num*u+den*rail ≤ loss)
    (ceiling : d*(reward+loss)=ternaryBudgetNumerator e c d num den*(sheets*m)) :
    d*((num*p)*(sheets*m)) + k*(d*reward) ≤
      k*(ternaryBudgetNumerator e c d num den*(sheets*m))+d*(sheets*(num*ep)) := by
  have h₁ := Nat.mul_le_mul_left num pinDamage
  rw [Nat.mul_add] at h₁
  have h₂ : sheets*(num*pins) ≤ 1*loss := by
    rw [Nat.one_mul, rearrange sheets num]
    exact Nat.le_trans h₁ (Nat.le_trans (Nat.add_le_add_left expansion _) physical)
  have hs := Nat.mul_le_mul_left num hp
  rw [Nat.mul_add, rearrange num k, ← Nat.mul_assoc num p m] at hs
  have h₃ := no_loss _ _ _ _ _ _ _ _ hs h₂
  simpa only [Nat.mul_one] using budget_bound _ _ _ _ _ _ _ _ _ h₃ ceiling

/-- Subtracted-free raw gap numerator/denominator. Reductions may then
cross-multiply with a claimed endpoint or earlier ceiling. -/
def binaryExcluded (a b p o d : Nat) := d*(a*p+b*o)
def binaryWidth (a b k e c d : Nat) := k*(2*(a+b))*binaryBudgetNumerator e c d
def ternaryExcluded (num p d : Nat) := d*num*p
def ternaryWidth (num den k e c d : Nat) := k*ternaryBudgetNumerator e c d num den

end GraphMomentTransfer
