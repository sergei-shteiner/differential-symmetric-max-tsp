import WheelProofHighMoment
import WheelPartition
import WheelHighFromFixed

/-! The high-crossing matching saving at an actual checker subset. A set
that cannot witness a minimizing cut contributes zero. For a possible set,
all ordinary crossing endpoints on both sides must avoid crossing partners. -/
namespace WheelProofHighFixed
open Finset WheelProofMatching WheelProofCuts WheelProofCircle WheelProofMinimal
open WheelProofHighMoment WheelProofHigh WheelProofFlip WheelHighEvent
open scoped BigOperators Classical

set_option maxHeartbeats 500000 in
theorem fixed_subset {m n j : ℕ} (e : Fin (m+1) ≃ Slots n) (hm : 0<m)
    (marks : Finset (Fin (m+1))) (hj : 0<j) (hn : j≤n) (s : Layer (Slots n) j) (u : ℚ≥0) :
    (∑ π : Equiv.Perm (Slots n), if allowed (cycleArcs e marks) s π then u^crosses (permute π s).1 else 0) ≤
    (NNRat.divNat 961 1024)^(ordinary (cycleArcs e marks) s.1).card * ∑ π : Equiv.Perm (Slots n), u^crosses (permute π s).1 := by
  classical
  let a := cycleArcs e marks
  by_cases exists_hit : ∃ π : Equiv.Perm (Slots n), allowed a s π
  · obtain ⟨π₀,c₀,hw₀,_⟩ := exists_hit
    let p := WheelPartition.split s.1
    let S := WheelPartition.banL a s.1
    let T := WheelPartition.banR a s.1
    have sj := (mem_powersetCard.mp s.2).2
    have counts := WheelPartition.avoids e hm marks π₀ s.1 c₀ hw₀.2.2
    have ⟨ca,cb⟩ := WheelPartition.sizes s.1
    have cA : 0 < Fintype.card ↥s.1 := by omega
    have cB : 0 < Fintype.card {x : Slots n // x ∉ s.1} := by omega
    have tot : Fintype.card ↥s.1 + Fintype.card {x : Slots n // x ∉ s.1} = 2*n := by omega
    have bridge (π : Equiv.Perm (Slots n)) : (L (pulled p π)).card = crosses (permute π s).1 :=
      WheelPartition.left_count s.1 π
    have law := split_high p S T (ordinary a s.1).card counts.1 counts.2.1 cA cB u
    simp only [tot, bridge] at law
    apply le_trans _ law
    refine sum_le_sum (fun π _ => ?_)
    by_cases yes : allowed a s π
    · obtain ⟨c,hw,hh⟩ := yes
      have dis := WheelPartition.avoids e hm marks π s.1 c hw.2.2
      have gate : 2*n ≤ 64*crosses (permute π s).1 ∧
          Disjoint (L (pulled p π)) S ∧ Disjoint (R (pulled p π)) T :=
        ⟨of_decide_eq_true hh, dis.2.2⟩
      rw [if_pos (show allowed (cycleArcs e marks) s π from ⟨c,hw,hh⟩),if_pos gate]
    · rw [if_neg yes]; exact zero_le _
  · push_neg at exists_hit
    simp only [a] at exists_hit
    simp [exists_hit]

/-- Specialization to every nonempty 64-period family searched by the
numerical certificates. This discharges the sole fixed-set premise of the
high-regime layer reduction. -/
theorem all_fixed : WheelHighFromFixed.Fixed := by
  intro a n j e hj hn s u
  exact fixed_subset (m := (WheelCount64.wheel a).length-1) e (by
    have h := (WheelProofPeriod.wheel_sizes (64*(a+1))).2.2.1
    change 0 < (WheelProofPeriod.rep WheelProofPeriod.wheel64 (64*(a+1))).length - 1
    omega) _ hj hn s u

end WheelProofHighFixed
