import CenteredQueryPadding
import OrdinaryKiteFree
import Mathlib.Data.List.FinRange
import Mathlib.Tactic.Ring

/-! Tour transport for zero-price padding. Projecting deletes the dummy cities.
Conversely, an original tour extends to a padded tour after cutting one cheapest
edge. This costs at most one m-th of that tour's price. -/
namespace CenteredQueryTours
open CenteredQueryPadding FourFifthsSolver TourAlgorithm PathSplice

private def enc (d i : Nat) := (d+1)*i
private def realCity (d i : Nat) := decide ((d+1) ∣ i)
def project (d : Nat) (xs : List Nat) := (xs.filter (realCity d)).map (·/(d+1))
private def dummies (d m : Nat) := (List.range ((d+1)*m)).filter (fun i => !(realCity d i))

private theorem original_labels (d m : Nat) :
    ((List.range m).map (enc d)).Perm ((List.range ((d+1)*m)).filter (realCity d)) := by
  have inj : Function.Injective (enc d) := fun _ _ e =>
    Nat.eq_of_mul_eq_mul_left (by omega : 0<d+1) e
  apply (List.perm_ext_iff_of_nodup ((List.nodup_range m).map inj)
    ((List.filter_sublist (List.range ((d+1)*m))).nodup (List.nodup_range _))).mpr
  intro i
  simp only [List.mem_map,List.mem_range,List.mem_filter,realCity,decide_eq_true_eq]
  constructor
  · rintro ⟨j,hj,rfl⟩
    exact ⟨(Nat.mul_lt_mul_left (by omega : 0<d+1)).mpr hj,Nat.dvd_mul_right ..⟩
  · rintro ⟨hi,div⟩
    have eq := Nat.eq_mul_of_div_eq_right div rfl
    refine ⟨i/(d+1), (Nat.div_lt_iff_lt_mul (by omega : 0<d+1)).mpr ?_,eq.symm⟩
    rwa [Nat.mul_comm m]

theorem project_spans {d m : Nat} {xs : List Nat} (h : xs.Perm (List.range ((d+1)*m))) :
    (project d xs).Perm (List.range m) := by
  have ps := (h.filter (realCity d)).trans (original_labels d m).symm
  have := ps.map (·/(d+1))
  simpa [project,List.map_map,Function.comp_def,enc,Nat.mul_div_cancel_left] using this

private theorem project_append (d : Nat) (a b : List Nat) :
    project d (a++b) = project d a ++ project d b := by simp [project]

private theorem walk_project (d : Nat) (w : Weights) (nn : ∀ i j, 0 ≤ w i j)
    (xs : List Nat) (i p z : Nat) (endReal : (d+1) ∣ z)
    (current : ((d+1) ∣ i) → i/(d+1) = p) :
    walk (pad d w) i xs z ≤ walk w p (project d xs) (z/(d+1)) := by
  induction xs generalizing i p with
  | nil =>
    by_cases q : (d+1) ∣ i
    · simp [project,walk,pad,q,endReal,current q]
    · simpa [project,walk,pad,q] using nn p (z/(d+1))
  | cons j xs ih =>
    by_cases next : (d+1) ∣ j
    · have step := ih j (j/(d+1)) (fun _ => rfl)
      have edge : pad d w i j ≤ w p (j/(d+1)) := by
        by_cases q : (d+1) ∣ i
        · simp [pad,q,next,current q]
        · simpa [pad,q] using nn p (j/(d+1))
      simpa [project,List.filter_cons,realCity,next,walk] using Int.add_le_add edge step
    · have step := ih j p (fun h => False.elim (next h))
      simpa [project,List.filter_cons,realCity,next,walk,pad] using step

theorem project_score {m d : Nat} (hm : 0<m) (w : Weights) (nn : ∀ i j, 0 ≤ w i j)
    (t : Tour (List.range ((d+1)*m))) :
    cycleCost (pad d w) t.val ≤ cycleCost w (project d t.val) := by
  have hz : 0 ∈ t.val := t.property.mem_iff.mpr (List.mem_range.mpr (Nat.mul_pos (by omega) hm))
  obtain ⟨l,r,eq⟩ := List.append_of_mem hz
  rw [eq,project_append,TourBridge.rotate_cost (pad d w) l,TourBridge.rotate_cost w (project d l)]
  have step := walk_project d w nn (r++l) 0 0 0 (Nat.dvd_zero _) (by simp)
  simpa [project_append,project,realCity,List.filter_cons,cycleCost,List.map_append] using step

private theorem mapped_walk (d : Nat) (w : Weights) (i j : Nat) (xs : List Nat) :
    walk (pad d w) (enc d i) (xs.map (enc d)) (enc d j) = walk w i xs j := by
  induction xs generalizing i with
  | nil => simp [walk,pad,enc,Nat.dvd_mul_right,Nat.mul_div_cancel_left]
  | cons a xs ih =>
    simp only [List.map_cons,walk,ih]
    simp [pad,enc,Nat.dvd_mul_right,Nat.mul_div_cancel_left]

private theorem positive_walk (w : Weights) (nn : ∀ i j, 0 ≤ w i j)
    (i j : Nat) (xs : List Nat) : 0 ≤ walk w i xs j := by
  induction xs generalizing i with
  | nil => exact nn i j
  | cons x xs ih => exact Int.add_nonneg (nn i x) (ih x)

private theorem add_dummies (d m : Nat) (w : Weights) (nn : ∀ i j, 0 ≤ w i j)
    (p : Path Nat) :
    inside w p ≤ cycleCost (pad d w) (p.vertices.map (enc d) ++ dummies d m) := by
  have pos (i j : Nat) : 0 ≤ pad d w i j := by unfold pad; split; exact nn ..; decide
  cases p with
  | single a =>
    exact positive_walk _ pos (enc d a) (enc d a) (dummies d m)
  | chain a xs b =>
    change walk w a xs b ≤ walk (pad d w) (enc d a)
      ((xs++[b]).map (enc d) ++ dummies d m) (enc d a)
    simp only [List.map_append,List.map_cons,List.map_nil,List.append_assoc,List.cons_append,List.nil_append]
    rw [walk_split,mapped_walk]
    exact Int.le_add_of_nonneg_right (positive_walk _ pos _ _ _)

/-- The padded optimum is at least (1-1/m) times the original optimum.
The lift here uses the exact tour only for comparison, never to project the
oracle's answer. -/
theorem lift_score (m d : Nat) (hm : 0<m) (w : Weights) (nn : ∀ i j, 0 ≤ w i j) :
    ((m:Int)-1)*cycleCost w (exact w (List.range m)).val ≤
      (m:Int)*cycleCost (pad d w) (exact (pad d w) (List.range ((d+1)*m))).val := by
  let t := exact w (List.range m)
  let p := OrdinaryKiteFree.chooseCut w t.val
  have len : t.val.length = m := t.property.length_eq.trans (List.length_range _)
  have ne : t.val ≠ [] := by intro h; rw [h] at len; simp at len; omega
  obtain ⟨perm,loss,cheap⟩ := OrdinaryKiteFree.choose_spec w t.val ne
  change p.vertices.Perm t.val at perm
  let xs := p.vertices.map (enc d) ++ dummies d m
  have order : xs.Perm (List.range ((d+1)*m)) := by
    have reals := ((perm.trans t.property).map (enc d)).trans (original_labels d m)
    exact (reals.append_right _).trans (List.filter_append_perm (realCity d) _)
  have lifted := add_dummies d m w nn p
  have best := exact_max (pad d w) (List.range ((d+1)*m)) ⟨xs,order⟩
  change cycleCost (pad d w) xs ≤ _ at best
  change inside w p ≤ cycleCost (pad d w) xs at lifted
  have paid := Int.mul_le_mul_of_nonneg_left (Int.le_trans lifted best) (show (0:Int)≤m by omega)
  rw [len] at cheap
  change inside w p + OrdinaryKiteFree.price w p = cycleCost w t.val at loss
  change (m:Int)*OrdinaryKiteFree.price w p ≤ cycleCost w t.val at cheap
  change ((m:Int)-1)*cycleCost w t.val ≤ _
  rw [Int.sub_mul,Int.one_mul,←loss,Int.mul_add]
  omega

/-- A p/q approximation on this actual clipped query yields an ordinary
(p/q)(1-1/m) tour on the original instance by linear-list projection.
The hypothesis is evaluated on one query only. -/
theorem recover_ratio (p q m d : Nat) (hm : 0 < m) (hd : d < (d+1)*m) (w : Weights)
    (nn : ∀ i j, 0 ≤ w i j) (t : Tour (List.range ((d+1)*m)))
    (hit : let price := TourAlgorithm.clip (residual (pad d w) (cappedCenter ((d+1)*m) d (pad d w)))
           (p:Int)*cycleCost price (exact price (List.range ((d+1)*m))).val ≤ (q:Int)*cycleCost price t.val) :
    (project d t.val).Perm (List.range m) ∧
    (p:Int)*((m:Int)-1)*cycleCost w (exact w (List.range m)).val ≤
      (q:Int)*(m:Int)*cycleCost w (project d t.val) := by
  dsimp only at hit
  rw [padded_query m d hd w nn] at hit
  let W := pad d w
  let vs := List.range ((d+1)*m)
  let H := cycleCost W (exact W vs).val
  have compare := exact_max (double W) vs (exact W vs)
  rw [cycle_double] at compare
  change (p:Int)*cycleCost (double W) (exact (double W) vs).val ≤ (q:Int)*cycleCost (double W) t.val at hit
  rw [cycle_double W t.val] at hit
  have scaled := (Int.mul_le_mul_of_nonneg_left compare (Int.ofNat_nonneg p)).trans hit
  change (p:Int)*(2*H) ≤ (q:Int)*(2*cycleCost W t.val) at scaled
  have score : (p:Int)*H ≤ (q:Int)*cycleCost W t.val := by
    rw [mul_left_comm (p:Int),mul_left_comm (q:Int)] at scaled
    omega
  have upper := project_score hm w nn t
  change cycleCost W t.val ≤ _ at upper
  have lifted := lift_score m d hm w nn
  change ((m:Int)-1)*_ ≤ (m:Int)*H at lifted
  have gain := score.trans (Int.mul_le_mul_of_nonneg_left upper (Int.ofNat_nonneg q))
  refine ⟨project_spans t.property,?_⟩
  calc
    _ = (p:Int)*(((m:Int)-1)*cycleCost w (exact w (List.range m)).val) := by ring
    _ ≤ (p:Int)*((m:Int)*H) := Int.mul_le_mul_of_nonneg_left lifted (Int.ofNat_nonneg _)
    _ = (m:Int)*((p:Int)*H) := by ring
    _ ≤ (m:Int)*((q:Int)*cycleCost w (project d t.val)) :=
      Int.mul_le_mul_of_nonneg_left gain (Int.ofNat_nonneg _)
    _ = _ := by ring

/-- A four-fifths approximation on this actual clipped query yields an
ordinary (4/5)(1-1/m) tour on the original instance by linear-list projection.
The hypothesis is evaluated on one query only. -/
theorem recover (m d : Nat) (hm : 0 < m) (hd : d < (d+1)*m) (w : Weights)
    (nn : ∀ i j, 0 ≤ w i j) (t : Tour (List.range ((d+1)*m)))
    (hit : let q := TourAlgorithm.clip (residual (pad d w) (cappedCenter ((d+1)*m) d (pad d w)))
           4*cycleCost q (exact q (List.range ((d+1)*m))).val ≤ 5*cycleCost q t.val) :
    (project d t.val).Perm (List.range m) ∧
    4*((m:Int)-1)*cycleCost w (exact w (List.range m)).val ≤
      5*(m:Int)*cycleCost w (project d t.val) :=
  recover_ratio 4 5 m d hm hd w nn t hit

end CenteredQueryTours
#print axioms CenteredQueryTours.project_spans
#print axioms CenteredQueryTours.project_score
#print axioms CenteredQueryTours.lift_score
#print axioms CenteredQueryTours.recover_ratio
#print axioms CenteredQueryTours.recover
