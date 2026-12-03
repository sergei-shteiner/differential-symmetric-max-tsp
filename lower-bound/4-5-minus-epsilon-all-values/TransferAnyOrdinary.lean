import TransferQuerySlack
import CenteredQueryConverse

/-! Any ordinary approximation on nonnegative symmetric prices transfers to
every smaller fixed differential ratio on arbitrary signed rational prices. -/
namespace TransferAnyOrdinary
open TourAlgorithm PathSplice FourFifthsSolver RationalInput
open DifferentialMaxTSP (solveRational)
open CenteredQueryConverse (OrdinaryRatio)

private theorem bill (a b p q H Q : Int) (bp : 0≤b) (hn : 0≤H)
    (strict : a*q<b*p) (ratio : p*H≤q*Q) :
    (a*(35*(b*q))+7*b)*H ≤ b*(35*(b*q))*Q := by
  have slack : 5*(a*q)+1≤5*(b*p) := by omega
  have left := mul_le_mul_of_nonneg_right slack (show 0≤7*b*H by positivity)
  have right := mul_le_mul_of_nonneg_left ratio (show 0≤35*b*b by positivity)
  nlinarith only [left,right]

/-- With target a/b and an ordinary score p/q on the one query executed
by the large branch, 35 b q layers suffice whenever a/b < p/q. -/
theorem on_query (a b p q : Nat) (strict : a*q<b*p) (qp : 0<q) (pq : p≤q)
    (ordinary : Ordinary) {n : Nat} (w : Instance n) (sym : ∀u v,w u v=w v u)
    (onThis : cutoff (b*q)≤n →
      let h:=TransferQuerySlack.query (b*q) n (integerEdge w (denominator w))
      (p:Int)*cycleCost h (exact h (List.range n)).val ≤ (q:Int)*cycleCost h (ordinary (List.range n) h).val) :
    score w (shortest w).val + (a:ℚ)/b * (score w (longest w).val-score w (shortest w).val) ≤
      score w (solveRational (b*q) ordinary w).val := by
  have bp : 0<b := by cases b <;> simp_all
  have ab : a≤b := (Nat.lt_of_mul_lt_mul_right (strict.trans_le (Nat.mul_le_mul_left b pq))).le
  have kp := Nat.mul_pos bp qp
  apply lift_ratio w _ a b bp
  apply TransferQuerySlack.integer_transfer a b (b*q) n ab (by unfold layers; omega) _ (symmetry w sym _) ordinary
  intro big
  let h:=TransferQuerySlack.query (b*q) n (integerEdge w (denominator w))
  have top : 0≤cycleCost h (exact h (List.range n)).val := clip_nonneg _ _
  have gap : (a:Int)*q<b*p := by exact_mod_cast strict
  have bound := bill (a:Int) b p q _ _ (by omega) top gap (onThis big)
  simpa only [layers,Nat.cast_mul,Nat.cast_ofNat] using bound

/-- This transfer uses an ordinary p/q solver for unrestricted nonnegative
inputs. The rational target and the ordinary ratio may have different denominators. -/
theorem rational_transfer (a b p q : Nat) (strict : a*q<b*p) (qp : 0<q) (pq : p≤q)
    (ordinary : Ordinary) (ho : OrdinaryRatio p q ordinary) {n : Nat} (w : Instance n)
    (sym : ∀u v,w u v=w v u) :
    score w (shortest w).val + (a:ℚ)/b * (score w (longest w).val-score w (shortest w).val) ≤
      score w (solveRational (b*q) ordinary w).val := by
  apply on_query a b p q strict qp pq ordinary w sym
  intro big
  have bp : 0<b := by cases b <;> simp_all
  have kp := Nat.mul_pos bp qp
  have layer : 4≤layers (b*q) := by unfold layers; omega
  have scale : layers (b*q)≤cutoff (b*q) := Nat.le_mul_of_pos_right _ (by omega)
  apply ho n _ (by omega)
  · intro i j
    apply congrArg (max 0)
    simp only [residual,DifferentialTSP.shifted,double,symmetry w sym _ i j]
    omega
  · intro i j; exact Int.le_max_left ..

/-- The measured algorithm uses the same fixed-parameter polynomial
overhead as the endpoint-specific transfer, in addition to the oracle's work. -/
theorem scored_run (a b p q : Nat) (strict : a*q<b*p) (qp : 0<q) (pq : p≤q)
    (ordinary : Ordinary) (ho : OrdinaryRatio p q ordinary) {n : Nat} (w : Instance n)
    (sym : ∀u v,w u v=w v u) :
    let k:=b*q
    let prep:=TransferComplexity.prepare k n (integerEdge w (denominator w))
    let run:=TransferComplexity.evaluate ordinary prep.1
    score w (shortest w).val + (a:ℚ)/b * (score w (longest w).val-score w (shortest w).val) ≤ score w run.answer.val ∧
      run.words + run.calls + TransferComplexity.queryBits prep.1 + (prep.2 + run.repairReads) ≤
        cutoff k ^ cutoff k + 100*(capacity k+1)*(TransferBitBounds.inputBits w+1)^5 := by
  refine ⟨?_,TransferComplexity.fixed_target_polynomial w _ ordinary⟩
  dsimp only
  rw [TransferComplexity.prepare_agrees,TransferComplexity.evaluation_returns]
  exact rational_transfer a b p q strict qp pq ordinary ho w sym

/-- The pre-2017 ordinary seven-ninths algorithm supplies the single
oracle premise. Its internal combinatorial proof is external to this theorem. -/
theorem seven_ninths (a b : Nat) (strict : 9*a<7*b)
    (ordinary : Ordinary) (ho : OrdinaryRatio 7 9 ordinary) {n : Nat} (w : Instance n)
    (sym : ∀u v,w u v=w v u) :
    score w (shortest w).val + (a:ℚ)/b * (score w (longest w).val-score w (shortest w).val) ≤
      score w (solveRational (b*9) ordinary w).val :=
  rational_transfer a b 7 9 (by simpa only [Nat.mul_comm] using strict) (by decide) (by decide) ordinary ho w sym

/-- An exact 77% differential target on signed rational input. -/
theorem seventy_seven_percent (ordinary : Ordinary) (ho : OrdinaryRatio 7 9 ordinary)
    {n : Nat} (w : Instance n) (sym : ∀u v,w u v=w v u) :
    score w (shortest w).val + (77/100:ℚ) * (score w (longest w).val-score w (shortest w).val) ≤
      score w (solveRational 900 ordinary w).val :=
  seven_ninths 77 100 (by decide) ordinary ho w sym

end TransferAnyOrdinary
#print axioms TransferAnyOrdinary.on_query
#print axioms TransferAnyOrdinary.rational_transfer
#print axioms TransferAnyOrdinary.scored_run
#print axioms TransferAnyOrdinary.seven_ninths
#print axioms TransferAnyOrdinary.seventy_seven_percent
