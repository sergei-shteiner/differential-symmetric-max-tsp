import Repair
import TourAlgorithm
import CenterAlgorithm

/-! Composition with the ordinary approximation and centering algorithms.
The finite city labels are 0,...,n−1. Input integers are common units for
arbitrary exact rational edge weights. -/
namespace FourFifthsSolver
open PathSplice TourAlgorithm

def vertices (n : Nat) : List (Fin n) :=
  (List.range n).pmap Fin.mk (fun _ h => List.mem_range.mp h)

theorem vertex_values (n : Nat) : (vertices n).map Fin.val = List.range n := by
  simp [vertices,List.map_pmap,List.pmap_eq_map]

theorem vertex_mem {n : Nat} (i : Fin n) : i ∈ vertices n :=
  List.mem_pmap.mpr ⟨i.val,List.mem_range.mpr i.isLt,rfl⟩

theorem vertices_nodup (n : Nat) : (vertices n).Nodup := by
  apply List.Pairwise.of_map Fin.val (fun a b (h : a.val ≠ b.val) e => h (congrArg Fin.val e))
  rw [vertex_values]
  exact List.nodup_range n

structure Data (n : Nat) where
  potential : Fin n → Int
  mass : Fin n → Fin n → Int

def double (w : Weights) : Weights := fun i j => 2*w i j

def extend {n : Nat} (p : Fin n → Int) (i : Nat) : Int :=
  if h : i < n then p ⟨i,h⟩ else 0

def residual {n : Nat} (w : Weights) (c : Data n) :=
  DifferentialTSP.shifted (double w) (extend c.potential)

def Certificate (n d : Nat) (w : Weights) (c : Data n) : Prop :=
  (∀ i ∈ vertices n, c.mass i i = 0 ∧ CenterFactor.total (vertices n) (c.mass i) = 2*(d:Int)) ∧
  (∀ i ∈ vertices n, ∀ j ∈ vertices n, c.mass i j = c.mass j i ∧
    0 ≤ c.mass i j ∧ c.mass i j ≤ 2 ∧
    (i ≠ j → residual w c i j < 0 → c.mass i j = 2) ∧
    (0 < c.mass i j → residual w c i j ≤ 0))

/-- The properties of the output requested of the deterministic centering procedure
are jointly satisfiable on every complete input in its domain. -/
theorem center_exists (n d : Nat) (hd : d < n) (w : Weights) (sym : ∀ i j, w i j = w j i) :
    ∃ c : Data n, Certificate n d w c := by
  obtain ⟨p,a,row,pair⟩ := CenterComplete.centering n d hd (vertices n) (vertices_nodup n)
    vertex_mem (fun i j => w i j) (fun i j => sym i j)
  refine ⟨⟨p,a⟩,row,?_⟩
  intro i hi j hj
  simpa [residual,DifferentialTSP.shifted,double,extend,i.isLt,j.isLt] using pair i hi j hj

abbrev Center := (n d : Nat) → Weights → Data n
abbrev Ordinary := (vs : List Nat) → Weights → Tour vs

def OrdinaryGuarantee (oracle : Ordinary) : Prop :=
  ∀ (n : Nat) (h : Weights), 3 ≤ n → (∀ i j, h i j = h j i) → (∀ i j, 0 ≤ h i j) →
    4*cycleCost h (exact h (List.range n)).val ≤ 5*cycleCost h (oracle (List.range n) h).val

/-- This assumption concerns the zero-edge matrix of the clipped prices only.
All tours in it are permutations of the actual list of cities. -/
def ShortHypothesis : Prop :=
  ∀ (n L d : Nat) (s : Weights) (mass : Fin n → Fin n → Int),
    4 ≤ L → d = 16*L^5 → L*(4*d+2) ≤ n → (∀ i j, s i j = s j i) →
    (∀ i, mass i i = 0 ∧ CenterFactor.total (vertices n) (mass i) = 2*(d:Int)) →
    (∀ i j, mass i j = mass j i ∧ 0 ≤ mass i j ∧ mass i j ≤ 2 ∧
      (0 < mass i j → s i j ≤ 0)) →
    ∃ t : Tour (List.range n), (L:Int)*cycleCost s t.val ≤
      6*cycleCost (TourAlgorithm.clip s) (exact (TourAlgorithm.clip s) (List.range n)).val

/-- The guard makes the return type total even for invalid supplied oracles.
On inputs satisfying the contracts, repair_bounded proves the guard succeeds. -/
private def checked {vs : List Nat} (raw : List Nat) (fallback : Tour vs) : Tour vs :=
  if ok : raw.isPerm vs then ⟨raw,List.isPerm_iff.mp ok⟩ else fallback

def large (b : Nat) (center : Center) (ordinary : Ordinary) (w : Weights)
    (vs : List Nat) : Tour vs :=
  let c := center vs.length (capacity b) w
  let s := residual w c
  let t := ordinary vs (TourAlgorithm.clip s)
  checked (SignedTourRepair.repairTour s t.val) t

/-- A fixed denominator determines the small-size cutoff. Each large call
runs one centering, one ordinary call and a finite sequence of two-edge reversals. -/
def algorithm (b : Nat) (center : Center) (ordinary : Ordinary) (n : Nat)
    (w : Weights) : Tour (List.range n) :=
  solve b (fun vs _ => large b center ordinary w vs) (List.range n) (double w)

theorem cycle_double (w : Weights) (xs : List Nat) :
    cycleCost (double w) xs = 2*cycleCost w xs := by
  have hw (a b : Nat) (mid : List Nat) : walk (double w) a mid b = 2*walk w a mid b := by
    induction mid generalizing a with
    | nil => rfl
    | cons x mid ih => simp [walk,double,ih,Int.mul_add]
  cases xs with
  | nil => rfl
  | cons a xs => exact hw a a xs


private theorem total_eq {V : Type} (f : V → Int) (xs : List V) :
    PathSplice.total f xs = CenterFactor.total xs f := by
  induction xs with
  | nil => rfl
  | cons a xs ih => exact congrArg (f a + ·) ih

private theorem degree_on_tour {n d : Nat} (w : Weights) (c : Data n)
    (cert : Certificate n d w c) (t : Tour (List.range n)) :
    ∀ v ∈ t.val, total (SignedTourRepair.bad (residual w c) v) t.val ≤ (d:Int)+1 := by
  intro v hv
  let i : Fin n := ⟨v,List.mem_range.mp (t.property.mem_iff.mp hv)⟩
  let s := residual w c
  have pair := cert.2 i (vertex_mem i)
  have bound := CenterComplete.signed_degree (vertices n) (vertices_nodup n) i (vertex_mem i)
    (fun x y => s x y) c.mass d (cert.1 i (vertex_mem i)).2
    (fun j hj => (pair j hj).2.1) (fun j hj => (pair j hj).2.2.2.1)
  rw [total_perm _ t.property,←vertex_values n,total_map,total_eq]
  exact bound

def CenterGuarantee (center : Center) : Prop :=
  ∀ n d, d < n → ∀ w, (∀ i j, w i j = w j i) → Certificate n d w (center n d w)

/-- The factor solver reads signed costs bit by bit, obtains residual distances,
and returns both the potentials and their support certificate. -/
def cappedCenter (n d : Nat) (w : Weights) : Data n :=
  let out := CenterAlgorithm.center n d (vertices n) vertex_mem (fun i j => w i j)
  ⟨out.1,out.2⟩

theorem cappedCenter_correct : CenterGuarantee cappedCenter := by
  intro n d hd w sym
  let input := fun (i j : Fin n) => w i j
  have hh := CenterAlgorithm.center_correct n d hd (vertices n) (vertices_nodup n)
    vertex_mem input (fun i j => sym i j)
  have both := hh
  split at both
  rename_i p a eq
  change Certificate n d w ⟨_,_⟩
  change Certificate n d w ⟨(CenterAlgorithm.center n d (vertices n) vertex_mem input).1,
    (CenterAlgorithm.center n d (vertices n) vertex_mem input).2⟩
  rw [eq]
  refine ⟨both.1,?_⟩
  intro i hi j hj
  simpa [residual,DifferentialTSP.shifted,double,extend,i.isLt,j.isLt,input] using both.2 i hi j hj

def solveWithOrdinary (b : Nat) (ordinary : Ordinary) (n : Nat) (w : Weights) :=
  algorithm b cappedCenter ordinary n w

/-- The two estimates on one actually executed large branch. They hold for
every ordinary tour, irrespective of how it was found. -/
theorem query_estimates (b n : Nat) (center : Center) (ordinary : Ordinary) (w : Weights)
    (hc : CenterGuarantee center) (short : ShortHypothesis) (sym : ∀ i j, w i j = w j i)
    (lmin : 4 ≤ layers b) (hn : cutoff b ≤ n) :
    let vs := List.range n
    let s := residual w (center n (capacity b) w)
    let h := TourAlgorithm.clip s
    let H := cycleCost h (exact h vs).val
    (∃ t : Tour vs, (layers b : Int)*cycleCost s t.val ≤ 6*H) ∧
      (layers b : Int)*cycleCost h (ordinary vs h).val ≤
        (layers b : Int)*cycleCost s (large b center ordinary w vs).val + H := by
  let vs := List.range n
  let L := layers b
  let d := capacity b
  let c := center n d w
  let s := residual w c
  let h := TourAlgorithm.clip s
  let H := cycleCost h (exact h vs).val
  change L*(8*d+12) ≤ n at hn
  have drep : d = 16*L^5 := rfl
  have dpos : 1 ≤ d := by
    rw [drep]; have : 0 < L^5 := Nat.pow_pos (by omega); omega
  have hn' := Nat.mul_le_mul_right (8*d+12) (show 1 ≤ L by omega)
  simp only [Nat.one_mul] at hn'
  have cn := hc n d (by omega) w sym
  change Certificate n d w c at cn
  have symS (i j : Nat) : s i j = s j i := by
    simp only [s,residual,DifferentialTSP.shifted,double,sym i j]; omega
  have smallCut : L*(4*d+2) ≤ n := Nat.le_trans (Nat.mul_le_mul_left L (by omega)) hn
  obtain ⟨t,tshort⟩ := short n L d s c.mass lmin drep smallCut symS
    (fun i => cn.1 i (vertex_mem i)) (fun i j => by
      have pair := cn.2 i (vertex_mem i) j (vertex_mem j)
      exact ⟨pair.1,pair.2.1,pair.2.2.1,pair.2.2.2.2⟩)
  let o := ordinary vs h
  have heq : SignedTourRepair.clip s = h := by
    funext i j; unfold SignedTourRepair.clip h TourAlgorithm.clip; omega
  have cut : (L:Int)*(4*((d:Int)+1)+2) ≤ (o.val.length:Int) := by
    rw [o.property.length_eq,List.length_range]
    have h' := Int.ofNat_le.mpr (Nat.le_trans
      (Nat.mul_le_mul_left L (show 4*(d+1)+2 ≤ 8*d+12 by omega)) hn)
    simpa only [Int.natCast_add,Int.natCast_mul] using h'
  have degree := degree_on_tour w c cn o
  obtain ⟨p,_,safe⟩ := SignedTourRepair.repair_cutoff s symS o.val H ((d:Int)+1) L
    (clip_nonneg s _) (by omega) (by omega) cut degree
    (fun ys hp => by rw [heq]; exact exact_max h vs ⟨ys,hp.trans o.property⟩)
  rw [heq] at safe
  have perm := p.trans o.property
  have output : (large b center ordinary w vs).val = SignedTourRepair.repairTour s o.val := by
    have size : vs.length = n := List.length_range n
    unfold large
    rw [size]
    change (checked (SignedTourRepair.repairTour s o.val) o).val = _
    simp [checked,List.isPerm_iff.mpr perm]
  exact ⟨⟨t,tshort⟩,by simpa only [output] using safe⟩

/-- Correctness on an arbitrary signed matrix, for each fixed target a/b
strictly below four fifths. The output tour is computed using the two supplied
algorithms. The short-tour hypothesis is used only in the proof. -/
theorem fixed_target (a b : Nat) (strict : 5*a < 4*b) (center : Center) (ordinary : Ordinary)
    (hc : CenterGuarantee center) (ho : OrdinaryGuarantee ordinary) (short : ShortHypothesis)
    (n : Nat) (w : Weights) (sym : ∀ i j, w i j = w j i) :
    (a:Int)*cycleCost w (exact w (List.range n)).val +
      ((b:Int)-a)*cycleCost w (low w (List.range n)).val ≤
      (b:Int)*cycleCost w (algorithm b center ordinary n w).val := by
  let vs := List.range n
  let run := fun (cities : List Nat) (_ : Weights) => large b center ordinary w cities
  have tgt := TourAlgorithm.fixed_target a b strict run vs (double w) (by
    intro hn
    let L := layers b
    let c := center n (capacity b) w
    let s := residual w c
    let h := TourAlgorithm.clip s
    let H := cycleCost h (exact h vs).val
    change cutoff b ≤ (List.range n).length at hn
    rw [List.length_range] at hn
    have Lmin := (layer_budget a b strict).1
    have nmin : 3 ≤ n := by
      change layers b * (8*capacity b+12) ≤ n at hn
      have := Nat.mul_le_mul_right (8*capacity b+12) (show 1 ≤ layers b by omega)
      omega
    have raw := ho n h nmin (fun i j => by
      apply congrArg (max 0)
      simp only [s,residual,DifferentialTSP.shifted,double,sym i j]; omega)
      (fun i j => Int.le_max_left ..)
    change 4*H ≤ 5*cycleCost h (ordinary vs h).val at raw
    obtain ⟨shortTour,safe⟩ := query_estimates b n center ordinary w hc short sym Lmin hn
    change (L:Int)*cycleCost h (ordinary vs h).val ≤
      (L:Int)*cycleCost s (large b center ordinary w vs).val + H at safe
    refine ⟨extend c.potential,shortTour,?_⟩
    change (4*(L:Int)-5)*H ≤ 5*(L:Int)*cycleCost s (large b center ordinary w vs).val
    have h₁ := Int.mul_le_mul_of_nonneg_left raw (show 0 ≤ (L:Int) by omega)
    have h₂ := Int.mul_le_mul_of_nonneg_left safe (show (0:Int) ≤ 5 by decide)
    simp only [Int.mul_sub,Int.sub_mul,Int.mul_add,Int.mul_assoc,Int.mul_left_comm,Int.mul_comm] at h₁ h₂ ⊢
    omega)
  change (a:Int)*cycleCost (double w) _ + ((b:Int)-a)*cycleCost (double w) _ ≤
    (b:Int)*cycleCost (double w) (algorithm b center ordinary n w).val at tgt
  simp only [cycle_double] at tgt
  have high := exact_max (double w) vs (exact w vs)
  simp only [cycle_double] at high
  have low' := low_min w vs (low (double w) vs)
  have m₁ := Int.mul_le_mul_of_nonneg_left (show cycleCost w (exact w vs).val ≤
    cycleCost w (exact (double w) vs).val by omega) (show 0 ≤ (a:Int) by omega)
  have m₂ := Int.mul_le_mul_of_nonneg_left low' (show 0 ≤ (b:Int)-a by omega)
  have norm (k z : Int) : k*(2*z) = 2*(k*z) := by rw [← Int.mul_assoc,Int.mul_comm k 2,Int.mul_assoc]
  simp only [norm] at tgt
  change (a:Int)*cycleCost w (exact w vs).val + ((b:Int)-a)*cycleCost w (low w vs).val ≤ _
  omega

end FourFifthsSolver
#print axioms FourFifthsSolver.vertex_values
#print axioms FourFifthsSolver.vertex_mem
#print axioms FourFifthsSolver.vertices_nodup
#print axioms FourFifthsSolver.center_exists
#print axioms FourFifthsSolver.query_estimates
#print axioms FourFifthsSolver.fixed_target
#print axioms FourFifthsSolver.cappedCenter_correct
