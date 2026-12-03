import OrdinarySevenNinthsCover
import OrdinaryBlockPaths
import OrdinaryComponentPaths
import OrdinaryEulerianSwap
import OrdinaryInitialPipeline
import Mathlib.Tactic.Linarith

/-! The first tour in the Hassin–Rubinstein construction. Exact open paths
are computed below a fixed length threshold. On longer blocks a cheapest
cut of the original maximum cover suffices. Threshold five uses exhaustive
search only on triangles and squares. -/
namespace OrdinaryTransferInternal
open OrdinaryKiteFree TourAlgorithm PathSplice OrdinaryColors OrdinaryBlockPaths
open OrdinaryFactor OrdinaryInitialOptimization OrdinaryInitialPipeline
open private local_move from OrdinarySevenNinthsCover
open private sum_within from OrdinaryComponentPaths

def routeAt (K : Nat) (w : Weights) (c : List Nat) :=
  if c.length < K then (localBest w c).val else (chooseCut w c).vertices

def candidateAt (K : Nat) (w : Weights) : List (List Nat) → List Nat
  | [c] => c
  | cs => cs.flatMap (routeAt K w)

def route := routeAt 5
def candidate := candidateAt 5

private theorem open_price (w : Weights) (p : Path Nat) : inside w p = pathPay w p.vertices := by
  have rest (a z : Nat) (xs : List Nat) : walk w a xs z = tailPay w a (xs++[z]) := by
    induction xs generalizing a with
    | nil => simp [walk,tailPay]
    | cons x xs ih => simp [walk,tailPay,ih]
  cases p with
  | single a => rfl
  | chain a xs z => exact rest a z xs

private theorem per_row (K : Nat) (room : 5≤K) (w : Weights) (nn : ∀u v,0≤w u v) (vs : List Nat)
    (cs : List (List Nat)) (ok : MaximumCover w vs cs) (c : List Nat) (hc : c∈cs) :
    (routeAt K w c).Perm c ∧ ((K:Int)-1) * pathPay w (localBest w c).val ≤ K * pathPay w (routeAt K w c) := by
  have sz := ok.2.1 c hc
  by_cases small : c.length < K
  · simp only [routeAt,if_pos small]
    have nonneg (a : Nat) (xs : List Nat) : 0 ≤ tailPay w a xs := by
      induction xs generalizing a with
      | nil => rfl
      | cons x xs ih => exact add_nonneg (nn a x) (ih x)
    have pos : 0 ≤ pathPay w (localBest w c).val := by
      cases (localBest w c).val with | nil => rfl | cons a xs => exact nonneg a xs
    exact ⟨(localBest w c).property,mul_le_mul_of_nonneg_right (by omega) pos⟩
  · have ne : c≠[] := by intro nil; simp [nil] at sz
    obtain ⟨perm,score,avg⟩ := choose_spec w c ne
    have cap := (close_path w nn (localBest w c).val).trans
      (local_move w vs c cs _ ok hc (localBest w c).property)
    have fee : 0 ≤ price w (chooseCut w c) := nn _ _
    have bound : (K:Int) ≤ c.length := by omega
    have loss := (mul_le_mul_of_nonneg_right bound fee).trans avg
    rw [open_price] at score
    have cap' := mul_le_mul_of_nonneg_left cap (show 0≤(K:Int)-1 by omega)
    have bill := congrArg (fun x : Int => (K:Int)*x) score
    refine ⟨by simpa [routeAt,small] using perm,?_⟩
    simp only [routeAt,if_neg small]; dsimp only at bill; linarith only [cap',loss,bill]

private theorem proper_rows (cs : List (List Nat)) (vs : List Nat)
    (ok : cs.flatten.Perm vs) (no : vs.Nodup) (many : 2≤cs.length) (sz : ∀c∈cs,3≤c.length) :
    ∀ c∈cs, ∃z∈vs,z∉c := by
  intro c hc
  obtain ⟨a,b,rfl⟩ := List.append_of_mem hc
  have len := ok.length_eq
  simp only [List.flatten_append,List.flatten_cons,List.length_append] at len
  have other : (a++b)≠[] := by intro n; simp at n; obtain ⟨rfl,rfl⟩ := n; simp at many
  obtain ⟨row,hr⟩ := List.exists_mem_of_ne_nil _ other
  have present : row∈(a++c::b) := by
    rcases List.mem_append.mp hr with h|h
    · exact List.mem_append_left _ h
    · exact List.mem_append_right _ (.tail _ h)
  obtain ⟨z,hz⟩ := List.exists_mem_of_ne_nil row (by intro eq; have h:=sz row present; simp [eq] at h)
  have zmem := List.mem_flatten.mpr ⟨row,hr,hz⟩
  rw [List.flatten_append] at zmem
  have nd := ok.nodup_iff.mpr no
  simp only [List.flatten_append,List.flatten_cons,List.nodup_append] at nd
  exact ⟨z,ok.mem_iff.mp (List.mem_flatten.mpr ⟨row,present,hz⟩),by
    intro hit
    rcases List.mem_append.mp zmem with l|r
    · exact nd.2.2 l (List.mem_append_left _ hit)
    · exact nd.2.1.2.2 hit r⟩

theorem internal_scaled (K : Nat) (room : 5≤K) (vs : List Nat) (w : Weights) (cs : List (List Nat)) (ok : MaximumCover w vs cs)
    (no : vs.Nodup) (nn : ∀u v,0≤w u v) (t : Tour vs) :
    (candidateAt K w cs).Perm vs ∧ ((K:Int)-1)*cycleCost (OrdinaryComponentPaths.internalPrices cs w) t.val ≤
      K*cycleCost w (candidateAt K w cs) := by
  have cases' : (∃c,cs=[c]) ∨ cs=[] ∨ 2≤cs.length := by
    cases cs with
    | nil => simp
    | cons c cs => cases cs <;> simp
  rcases cases' with ⟨c,rfl⟩|rfl|many
  · have perm : c.Perm vs := by simpa using ok.1
    have score := cycle_mono (OrdinaryComponentPaths.internalPrices [c] w) w (by
      intro i j
      simp only [OrdinaryComponentPaths.internalPrices,total,OrdinaryComponentPaths.within]
      split <;> simp [nn]) t.val
    have top := local_move w vs c [c] _ ok (by simp) (t.property.trans perm.symm)
    have pos : 0≤cycleCost w c := by
      have h := clip_nonneg w c
      rwa [show clip w=w by funext i j; exact max_eq_right (nn i j)] at h
    exact ⟨perm,(mul_le_mul_of_nonneg_left (score.trans top) (show 0≤(K:Int)-1 by omega)).trans
      (mul_le_mul_of_nonneg_right (by omega) pos)⟩
  · have emp : vs=[] := (List.Perm.nil_eq ok.1).symm
    subst vs
    have emp' := t.property.eq_nil
    simp [emp',candidateAt,cycleCost]
  · have outside := proper_rows cs vs ok.1 no many ok.2.1
    have nd := List.nodup_flatten.mp (ok.1.nodup_iff.mpr no)
    have each (c : List Nat) (hc : c∈cs) : (routeAt K w c).Perm c ∧
        ((K:Int)-1)*cycleCost (OrdinaryComponentPaths.within c w) t.val ≤ K*pathPay w (routeAt K w c) := by
      have one := block_ceiling w nn vs c t.val no (nd.1 c hc)
        (fun v hv => ok.1.mem_iff.mp (List.mem_flatten.mpr ⟨c,hc,hv⟩)) (outside c hc) t.property
      have row := per_row K room w nn vs cs ok c hc
      change cycleCost (OrdinaryComponentPaths.within c w) t.val ≤ _ at one
      exact ⟨row.1,(mul_le_mul_of_nonneg_left one (by omega : 0≤(K:Int)-1)).trans row.2⟩
    have collect (ds : List (List Nat)) (sub : ds⊆cs) :
        (ds.flatMap (routeAt K w)).Perm ds.flatten ∧
        ((K:Int)-1)*total (fun c => cycleCost (OrdinaryComponentPaths.within c w) t.val) ds ≤
          K*pathPay w (ds.flatMap (routeAt K w)) := by
      induction ds with
      | nil => exact ⟨.nil,by simp [total,pathPay]⟩
      | cons c ds ih =>
        have head := each c (sub (.head _))
        have tail := ih (fun _ hm => sub (.tail _ hm))
        have extra := path_append w nn (routeAt K w c) (ds.flatMap (routeAt K w))
        refine ⟨head.1.append tail.1,?_⟩
        simp only [total,List.flatMap_cons,mul_add]
        exact (add_le_add head.2 tail.2).trans (by
          rw [←mul_add]; exact mul_le_mul_of_nonneg_left extra (by omega))
    have done' := collect cs (fun _ hm => hm)
    have res : candidateAt K w cs = cs.flatMap (routeAt K w) := by
      cases cs with
      | nil => rfl
      | cons c cs => cases cs with | nil => simp at many | cons => rfl
    rw [res,sum_within]
    have close := close_path w nn (cs.flatMap (routeAt K w))
    exact ⟨done'.1.trans ok.1,done'.2.trans (mul_le_mul_of_nonneg_left close (by omega))⟩

def rows {n : Nat} (c : First n 2) := (cyclesOf c).map (List.map Fin.val)

theorem internal (vs : List Nat) (w : Weights) (cs : List (List Nat)) (ok : MaximumCover w vs cs)
    (no : vs.Nodup) (nn : ∀u v,0≤w u v) (t : Tour vs) :
    (candidate w cs).Perm vs ∧ 4*cycleCost (OrdinaryComponentPaths.internalPrices cs w) t.val ≤
      5*cycleCost w (candidate w cs) := internal_scaled 5 (by decide) vs w cs ok no nn t

theorem at_cover_scaled {n : Nat} (K : Nat) (room : 5≤K) (w : Weights) (c : First n 2) (best : OptimalFirst w c)
    (sym : ∀u v,w u v=w v u) (nn : ∀u v,0≤w u v) (t : Tour (List.range n)) :
    (candidateAt K w (rows c)).Perm (List.range n) ∧
    ((K:Int)-1)*cycleCost (OrdinaryComponentPaths.internalPrices (rows c) w) t.val ≤ K*cycleCost w (candidateAt K w (rows c)) := by
  have roweq : rows c = circuits (edgeList (chosen c)) := cyclesOf_labels _
  apply internal_scaled K room _ _ _ _ (List.nodup_range n) nn t
  rw [roweq]
  refine ⟨(projected_cover c).2.1,(projected_cover c).2.2,?_⟩
  intro ds pd sz
  rw [OrdinaryEulerianSwap.score_cycles w sym,OrdinaryEulerianSwap.score_cycles w sym]
  have same := total_perm (fun e : Edge => w e.1 e.2) (projected_cover c).1
  exact (cover_max w c best ds pd sz).trans_eq same.symm

theorem at_cover {n : Nat} (w : Weights) (c : First n 2) (best : OptimalFirst w c)
    (sym : ∀u v,w u v=w v u) (nn : ∀u v,0≤w u v) (t : Tour (List.range n)) :
    (candidate w (rows c)).Perm (List.range n) ∧
    4*cycleCost (OrdinaryComponentPaths.internalPrices (rows c) w) t.val ≤ 5*cycleCost w (candidate w (rows c)) :=
  at_cover_scaled 5 (by decide) w c best sym nn t

/-- Combining the internal tour with the two exterior forest tours gives
this ratio for every fixed threshold. The number of cities is unbounded. -/
theorem scale_trade (K : Nat) (room : 5≤K) (opt inside t₁ t₂ : Int)
    (internal_bound : ((K:Int)-1)*inside≤K*t₁) (exterior_bound : 151*opt-inside≤200*t₂) :
    151*((K:Int)-1)*opt≤(201*(K:Int)-200)*max t₁ t₂ := by
  have joint := mul_le_mul_of_nonneg_left exterior_bound (show 0≤(K:Int)-1 by omega)
  have i := mul_le_mul_of_nonneg_left (le_max_left t₁ t₂) (show 0≤(K:Int) by omega)
  have e := mul_le_mul_of_nonneg_left (le_max_right t₁ t₂) (show 0≤200*((K:Int)-1) by omega)
  linarith only [joint,internal_bound,i,e]

/-- Upper bound on the number of short-row permutations supplied to
`best`. A single cover cycle is returned directly, saving that scan. -/
theorem short_scans (K : Nat) (rs : List (List Nat)) :
    ((rs.filter (fun r => decide (r.length<K))).map (fun r => r.permutations.length)).sum≤
      rs.length*(K-1).factorial := by
  induction rs with
  | nil => simp
  | cons r rs ih =>
    rw [List.length_cons,Nat.add_mul,Nat.one_mul]; by_cases small : r.length<K
    · have h := Nat.factorial_le (show r.length≤K-1 by omega)
      simp only [List.filter_cons,decide_eq_true small,ite_true,List.map_cons,List.sum_cons,List.length_permutations]
      simp only [List.length_permutations] at ih; omega
    · simp [List.filter_cons,small]; omega

end OrdinaryTransferInternal
#print axioms OrdinaryTransferInternal.at_cover_scaled
#print axioms OrdinaryTransferInternal.internal
#print axioms OrdinaryTransferInternal.at_cover

#print axioms OrdinaryTransferInternal.scale_trade
#print axioms OrdinaryTransferInternal.short_scans
