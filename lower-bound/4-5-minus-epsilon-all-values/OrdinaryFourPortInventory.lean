import OrdinaryFourPortData
import OrdinaryIncidenceBag

/-! Port and city counts for four-incidence square blocks, independent of
the local assignment of forest classes. -/
namespace OrdinaryFourPortSquares
open OrdinarySixPortSquares OrdinaryCoverGadgets

/-- External stubs are numbered in the order of the four corner entries.
Two stubs can belong to the same actual city. -/
def slot (s : Shape) (j : Fin 4) : Corner := (corners s)[j.val]?.getD 0

/-- Slot counts recover the two required incidences of every city. Each
internal edge occurs across the two rounded pairs exactly as many times
as its two half-edge bits require. -/
theorem incidence_accounting (v : Selection) (ok : valid v = true) :
    (∀ q : Corner, (corners (shape v)).count q + v.load q = 2) ∧
    ∀ e ∈ ix .square,
      bit ((edges (roundedPair v false)).contains e) + bit ((edges (roundedPair v true)).contains e) =
      bit (v.selected (2*e)) + bit (v.selected (2*e+1)) := by
  have all := Bool.and_eq_true_iff.mp (splits_ok v.hi v.lo ok)
  constructor
  · intro q
    have mem : q ∈ ([0,1,2,3] : List Corner) := (by decide : ∀ x : Corner, x ∈ ([0,1,2,3] : List Corner)) q
    exact beq_iff_eq.mp (List.all_eq_true.mp all.2 q mem)
  · intro e he
    exact beq_iff_eq.mp (List.all_eq_true.mp (Bool.and_eq_true_iff.mp all.1).2 e he)

private theorem pair_info : ∀ p : PairId, (edges p).Nodup ∧ (edges p).all (fun e => decide (e<6)) = true := by decide

/-- The superposition of the two rounded pairs contains every selected
original half-edge exactly once, including both halves of a whole edge. -/
theorem split_bag : ∀ h l, let v : Selection := ⟨h,l⟩
    valid v = true →
    (((OrdinaryCoverGadgets.slots .square).filter v.selected).map (fun p => p / 2)).Perm
      (edges (roundedPair v false) ++ edges (roundedPair v true)) := by
  intro hi lo v ok
  have info (r : Bool) := pair_info (roundedPair v r)
  apply OrdinaryIncidenceBag.of_counts 6 v.selected _ _ (info false).1 (info true).1
  · intro e he
    exact of_decide_eq_true (List.all_eq_true.mp (info false).2 e he)
  · intro e he
    exact of_decide_eq_true (List.all_eq_true.mp (info true).2 e he)
  · intro e he
    exact (incidence_accounting v ok).2 e (List.mem_range.mpr he)


end OrdinaryFourPortSquares

#print axioms OrdinaryFourPortSquares.incidence_accounting
#print axioms OrdinaryFourPortSquares.split_bag
