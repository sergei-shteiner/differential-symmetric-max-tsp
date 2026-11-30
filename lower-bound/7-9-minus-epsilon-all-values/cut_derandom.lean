import cut_distribution
import path_splice

/-! Conditional expectations of signed sums of products on the actual,
finite cut groups. Each local mean is computed separately. -/
namespace CutDerandom
open CutDistribution
open PathSplice (total)

def Factors : List Size → Type
  | [] => Unit
  | _::gs => (Nat → Int) × Factors gs

abbrev Term (gs : List Size) := Int × Factors gs

def valF {gs : List Size} : Factors gs → Sample gs → Int :=
  match gs with
  | [] => fun _ _ => 1
  | _::_ => fun f z => f.1 z.1 * valF f.2 z.2

def valT {gs : List Size} (t : Term gs) (z : Sample gs) : Int := t.1 * valF t.2 z

def valSum {gs : List Size} (ts : List (Term gs)) (z : Sample gs) : Int :=
  total (fun t => valT t z) ts

def groupI (g : Size) (f : Nat → Int) : Int :=
  total (fun m => (mass g m : Int) * f m) (List.range (2^width g))

def expectI : (gs : List Size) → (Sample gs → Int) → Int
  | [], f => f ()
  | g::gs, f => groupI g (fun m => expectI gs (fun z => f (m,z)))

def meanF {gs : List Size} : Factors gs → Int :=
  match gs with
  | [] => fun _ => 1
  | g::_ => fun f => groupI g f.1 * meanF f.2

def meanT {gs : List Size} (t : Term gs) : Int := t.1 * meanF t.2

def meanSum {gs : List Size} (ts : List (Term gs)) : Int := total meanT ts

theorem groupI_add (g : Size) (f h : Nat → Int) :
    groupI g (fun m => f m+h m) = groupI g f + groupI g h := by
  simp only [groupI, Int.mul_add, PathSplice.total_pair_add]

theorem groupI_smul (g : Size) (c : Int) (f : Nat → Int) :
    groupI g (fun m => c * f m) = c * groupI g f := by
  simp only [groupI]
  rw [← PathSplice.total_scale]
  apply PathSplice.total_congr_mem
  intro m _
  exact Int.mul_left_comm .. 

theorem groupI_mul (g : Size) (f : Nat → Int) (c : Int) :
    groupI g (fun m => f m * c) = groupI g f * c := by
  simpa only [Int.mul_comm c] using groupI_smul g c f

theorem nat_weightSum (xs : List Nat) (w f : Nat → Nat) :
    total (fun m => (w m : Int)*(f m : Int)) xs =
    (weightSum xs w f : Int) := by
  induction xs with
  | nil => simp [total, weightSum]
  | cons x xs ih =>
    simp only [total, weightSum,List.map_cons,List.sum_cons,Int.natCast_add,Int.natCast_mul] at ih ⊢
    rw [ih]

theorem groupI_nat (g : Size) (f : Nat → Nat) :
    groupI g (fun m => (f m : Int)) = (groupSum g f : Int) :=
  nat_weightSum _ _ _

theorem groupI_one (g : Size) : groupI g (fun _ => 1) = 840 := by
  simpa only [Int.ofNat_one,group_mass] using groupI_nat g (fun _ => 1)

theorem groupI_const (g : Size) (c : Int) : groupI g (fun _ => c) = 840*c := by
  simpa only [Int.one_mul, groupI_one] using groupI_mul g (fun _ => 1) c

theorem expectI_add (gs : List Size) (f h : Sample gs → Int) :
    expectI gs (fun z => f z + h z) = expectI gs f + expectI gs h := by
  induction gs with
  | nil => rfl
  | cons g gs ih => simp only [expectI, ih, groupI_add]

theorem expectI_smul (gs : List Size) (c : Int) (f : Sample gs → Int) :
    expectI gs (fun z => c*f z) = c*expectI gs f := by
  induction gs with
  | nil => rfl
  | cons g gs ih => simp only [expectI, ih, groupI_smul]

theorem expectI_sub (gs : List Size) (f h : Sample gs → Int) :
    expectI gs (fun z => f z - h z) = expectI gs f - expectI gs h := by
  have sub_eq (a b : Int) : a-b = a + (-1)*b := by omega
  simp only [sub_eq,expectI_add,expectI_smul]

theorem expectI_nat (gs : List Size) (f : Sample gs → Nat) :
    expectI gs (fun z => (f z : Int)) = (expect gs f : Int) := by
  induction gs with
  | nil => rfl
  | cons g gs ih => simp only [expectI, expect, ih, groupI_nat]

theorem denom_cons (g : Size) (gs : List Size) :
    (denom (g::gs) : Int) = 840*(denom gs : Int) := by
  simp [denom, Nat.pow_succ, Int.mul_comm]

theorem expectI_const (gs : List Size) (c : Int) :
    expectI gs (fun _ => c) = (denom gs : Int)*c := by
  induction gs with
  | nil => simp [expectI,denom]
  | cons g gs ih =>
    simp only [expectI, ih, groupI_const, denom_cons, Int.mul_assoc]

theorem meanF_correct {gs : List Size} (f : Factors gs) :
    meanF f = expectI gs (valF f) := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    simp only [meanF, expectI, valF, expectI_smul, groupI_mul, ih]

theorem meanT_correct {gs : List Size} (t : Term gs) :
    meanT t = expectI gs (valT t) := by
  change t.1 * meanF t.2 = expectI gs (fun z => t.1 * valF t.2 z)
  rw [meanF_correct,expectI_smul]

theorem meanSum_correct {gs : List Size} (ts : List (Term gs)) :
    meanSum ts = expectI gs (valSum ts) := by
  induction ts with
  | nil =>
    change 0 = expectI gs (fun _ => 0)
    simp [expectI_const]
  | cons t ts ih =>
    change meanT t + meanSum ts = expectI gs (fun z => valT t z + valSum ts z)
    rw [expectI_add,ih,meanT_correct]

def fixTerm {g : Size} {gs : List Size} (m : Nat) (t : Term (g::gs)) : Term gs :=
  (t.1 * t.2.1 m, t.2.2)

theorem fixTerm_value {g : Size} {gs : List Size} (m : Nat) (z : Sample gs)
    (t : Term (g::gs)) : valT (fixTerm m t) z = valT t (m,z) := by
  simp [valT,fixTerm,valF,Int.mul_assoc]

theorem fixSum_value {g : Size} {gs : List Size} (m : Nat) (z : Sample gs)
    (ts : List (Term (g::gs))) : valSum (ts.map (fixTerm m)) z = valSum ts (m,z) := by
  simp only [valSum,PathSplice.total_map,fixTerm_value]

theorem conditional {g : Size} {gs : List Size} (ts : List (Term (g::gs))) :
    meanSum ts = groupI g (fun m => meanSum (ts.map (fixTerm m))) := by
  rw [meanSum_correct]
  apply congrArg (groupI g)
  funext m
  rw [meanSum_correct]
  apply congrArg (expectI gs)
  funext z
  exact (fixSum_value m z ts).symm

def candidates (g : Size) := (List.range (2^width g)).filter (fun m => 0 < mass g m)

theorem one_supported : ∀ g : Size, 1 < 2^width g ∧ 0 < mass g 1 := by decide

theorem mask_member (g : Size) (m : Nat) :
    m ∈ candidates g ↔ m < 2^width g ∧ 0 < mass g m := by
  simp [candidates]

/-- Every comparison in best is between real supported local masks. The
initial mask also has positive mass, including when a group's size is four. -/
def pick (g : Size) (score : Nat → Int) := PathSplice.best score 1 (candidates g)

theorem pick_supported (g : Size) (score : Nat → Int) :
    pick g score < 2^width g ∧ 0 < mass g (pick g score) := by
  have h := (PathSplice.best_spec score 1 (candidates g)).1
  rcases List.mem_cons.mp h with he | he
  · change pick g score = 1 at he
    rw [he]; exact one_supported g
  · exact (mask_member g _).mp he

theorem total_mono {A : Type} (xs : List A) (f h : A → Int)
    (le : ∀ x ∈ xs, f x ≤ h x) : total f xs ≤ total h xs := by
  induction xs with
  | nil => exact Int.le_refl _
  | cons x xs ih =>
    exact Int.add_le_add (le x (List.mem_cons_self ..))
      (ih (fun v hv => le v (List.mem_cons_of_mem _ hv)))

theorem pick_bound (g : Size) (score : Nat → Int) :
    groupI g score ≤ 840 * score (pick g score) := by
  rw [← groupI_const]
  apply total_mono
  intro m hm
  by_cases hz : mass g m = 0
  · simp [hz]
  · apply Int.mul_le_mul_of_nonneg_left _ (Int.ofNat_zero_le _)
    apply (PathSplice.best_spec score 1 (candidates g)).2
    apply List.mem_cons_of_mem
    exact (mask_member g m).mpr ⟨List.mem_range.mp hm, by omega⟩

/-- Actual polynomial selection. All candidate scores are computed via
meanSum, the product of one-dimensional means for each term. -/
def decideMasks : (gs : List Size) → List (Term gs) → Sample gs
  | [], _ => ()
  | g::gs, ts =>
    let m := pick g (fun m => meanSum (ts.map (fixTerm m)))
    (m, decideMasks gs (ts.map (fixTerm m)))

theorem decideMasks_spec (gs : List Size) (ts : List (Term gs)) :
    supported gs (decideMasks gs ts) ∧
    meanSum ts ≤ (denom gs : Int) * valSum ts (decideMasks gs ts) := by
  induction gs with
  | nil =>
    have h := meanSum_correct ts
    change True ∧ _
    exact ⟨trivial, by simp only [expectI] at h; rw [h]; simp [decideMasks,denom]⟩
  | cons g gs ih =>
    let score := fun m => meanSum (ts.map (fixTerm m))
    let m := pick g score
    obtain ⟨h1,h2⟩ := pick_supported g score
    obtain ⟨hs,hval⟩ := ih (ts.map (fixTerm m))
    refine ⟨⟨h1,h2,hs⟩,?_⟩
    have hp := pick_bound g score
    rw [← conditional ts] at hp
    change meanSum ts ≤ 840 * meanSum (ts.map (fixTerm m)) at hp
    rw [fixSum_value] at hval
    rw [denom_cons, Int.mul_assoc]
    exact Int.le_trans hp (Int.mul_le_mul_of_nonneg_left hval (by decide))

section Work

/-- Cost model: one call of a local factor f_g(m) is one evaluation. The
concrete cut factors read a single bit, count at most seven marked edges,
or return a constant. Scanning a group law needs at most 128 mask masses. -/
theorem max_masks : ∀ g : Size, 2^width g ≤ 128 := by decide

theorem candidate_count (g : Size) : (candidates g).length ≤ 128 := by
  exact Nat.le_trans (List.length_filter_le ..) (by simpa using max_masks g)

/-- The product of one-dimensional means evaluates each local factor on
every mask of its own group, independently of all other groups. -/
def meanCalls : List Size → Nat
  | [] => 0
  | g::gs => 2^width g + meanCalls gs

theorem meanCalls_linear (gs : List Size) : meanCalls gs ≤ 128*gs.length := by
  induction gs with
  | nil => simp [meanCalls]
  | cons g gs ih =>
    have h := max_masks g
    simp only [meanCalls,List.length_cons,Nat.mul_add,Nat.mul_one]
    omega

/-- In the comparison used by best, each list item triggers a comparison
of two scores. The fallback is already a supported mask. Scoring a candidate
fixes one head factor per term, then recomputes all remaining local means.
Fixing the winning mask for the recursive call costs one more head value. -/
def callsPerTerm : List Size → Nat
  | [] => 0
  | g::gs => 2*(candidates g).length*(1+meanCalls gs) + 1 + callsPerTerm gs

theorem callsPerTerm_quadratic (gs : List Size) :
    callsPerTerm gs ≤ 32769 * (gs.length*gs.length) := by
  induction gs with
  | nil => simp [callsPerTerm]
  | cons g gs ih =>
    have hc := candidate_count g
    have hm := meanCalls_linear gs
    have hs : 1+meanCalls gs ≤ 128*(gs.length+1) := by omega
    have hhead := Nat.mul_le_mul (Nat.mul_le_mul_left 2 hc) hs
    simp only [callsPerTerm,List.length_cons,Nat.add_mul,Nat.mul_add,
      Nat.one_mul,Nat.mul_one] at hhead ⊢
    omega

/-- Number of term-local factor evaluations is bounded independently of the
size of the Cartesian product of the groups' supports. The extra group-law
scans for assembling the candidate lists use at most 128 per group. -/
theorem deterministic_work (gs : List Size) (ts : List (Term gs)) :
    ts.length * callsPerTerm gs ≤ ts.length * (32769 * (gs.length*gs.length)) ∧
    meanCalls gs ≤ 128*gs.length :=
  ⟨Nat.mul_le_mul_left _ (callsPerTerm_quadratic gs), meanCalls_linear gs⟩

end Work
end CutDerandom
