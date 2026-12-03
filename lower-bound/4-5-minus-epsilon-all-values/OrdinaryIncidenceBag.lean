import OrdinaryCoverGadgets
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.Perm.Basic

/-! Recover the multiset of selected undirected edges from the paired
incidence bits. This reuses the already checked per-edge rounding counts. -/
namespace OrdinaryIncidenceBag
open OrdinaryCoverGadgets

def selected (k : Nat) (used : Nat→Bool) := ((List.range (2*k)).filter used).map (fun p => p/2)

private theorem counts (k : Nat) (used : Nat→Bool) (e : Nat) :
    (selected k used).count e = if e<k then bit (used (2*e))+bit (used (2*e+1)) else 0 := by
  induction k with
  | zero => simp [selected]
  | succ k ih =>
    have step : selected (k+1) used = selected k used ++
        (if used (2*k) then [k] else []) ++ (if used (2*k+1) then [k] else []) := by
      unfold selected
      rw [show 2*(k+1)=(2*k+1)+1 by omega,List.range_succ,List.range_succ]
      simp only [List.filter_append,List.map_append]
      cases a : used (2*k) <;> cases b : used (2*k+1) <;>
        simp [a,b,show 2*k/2=k by omega,show (2*k+1)/2=k by omega]
    rw [step,List.count_append,List.count_append,ih]
    by_cases eq : e=k
    · subst k
      cases a : used (2*e) <;> cases b : used (2*e+1) <;> simp [a,b,bit]
    · have h : e<k+1 ↔ e<k := by omega
      cases a : used (2*k) <;> cases b : used (2*k+1) <;> simp [a,b,eq,Ne.symm eq,h]

theorem of_counts (k : Nat) (used : Nat→Bool) (l r : List Nat) (ln : l.Nodup) (rn : r.Nodup)
    (lc : ∀ i∈l,i<k) (rc : ∀ i∈r,i<k)
    (same : ∀ i<k, bit (l.contains i)+bit (r.contains i)=bit (used (2*i))+bit (used (2*i+1))) :
    (selected k used).Perm (l++r) := by
  apply List.perm_iff_count.mpr
  intro i
  rw [counts,List.count_append]
  by_cases small : i<k
  · have eq (s : List Nat) (clean : s.Nodup) : s.count i=bit (s.contains i) := by
      by_cases inside : i∈s <;> simp [List.count_eq_of_nodup clean,bit,inside]
    rw [if_pos small,eq l ln,eq r rn]; exact (same i small).symm
  · have missL : i∉l := fun h => small (lc i h)
    have missR : i∉r := fun h => small (rc i h)
    simp [small,List.count_eq_of_nodup ln,List.count_eq_of_nodup rn,missL,missR]

end OrdinaryIncidenceBag
#print axioms OrdinaryIncidenceBag.of_counts
