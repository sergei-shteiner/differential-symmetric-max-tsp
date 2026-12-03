import OrdinaryRepairBitWork

/-! The signed tour repair never looks up an edge outside its input city
range. This connects its dense metered matrix to a signed residual with
a different extension outside that range. -/
namespace OrdinaryRepairLocality
open PathSplice SignedTourRepair OrdinaryRepairBitWork
open private scan opening allowed pick swapAt repairStep iterate from Repair
open private wcons wadd open_within swap_spec from OrdinaryRepairBitWork

private abbrev Same (H : Nat) (s t : Nat → Nat → Int) :=
  ∀i, i≤H → ∀j, j≤H → s i j=t i j

private theorem scan_eq {s t H} (same : Same H s t) (a b : Nat) (xs r : List Nat)
    (an : a≤H) (inside : Within H xs) :
    scan s a b xs r=scan t a b xs r := by
  induction xs generalizing a r with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨xn,tail⟩ := wcons inside
    simp only [scan,same a an x xn]
    split <;> first | rfl | exact ih _ _ xn tail

private theorem opening_eq {s t H} (same : Same H s t) (xs : List Nat) (inside : Within H xs) :
    opening s xs=opening t xs := by
  cases xs with
  | nil => rfl
  | cons a xs =>
    obtain ⟨an,tail⟩ := wcons inside
    cases ea : xs.getLast? with
    | none => simp [opening,ea]
    | some v =>
      have vn := tail v (List.mem_of_getLast?_eq_some ea)
      have good : Within H xs.dropLast := fun u hu => tail u ((List.dropLast_sublist xs).subset hu)
      simp only [opening,ea,same v vn a an,scan_eq same a v xs.dropLast [] an good]

private theorem best_eq {A : Type} (f g : A → Int) (a : A) (xs : List A) (eq : ∀u∈a::xs, f u=g u) :
    best f a xs=best g a xs := by
  induction xs generalizing a with
  | nil => rfl
  | cons b xs ih =>
    have e := ih b (fun u hu => eq u (.tail a hu))
    simp only [best,e,eq _ (.tail a (best_spec g b xs).1),eq _ (.head _)]

private theorem internal_bounded {H : Nat} (xs : List Nat) (within : Within H xs) :
    ∀ e∈internal xs,e.1≤H ∧ e.2≤H := by
  induction xs with
  | nil => simp [internal]
  | cons a ys ih =>
    cases ys with
    | nil => simp [internal]
    | cons b zs =>
      have ⟨an,tail⟩ := wcons within
      intro e he
      rcases List.mem_cons.mp he with rfl | old
      · exact ⟨an,(wcons tail).1⟩
      · exact ih tail e old

private theorem pick_eq {s t H} (same : Same H s t) (u v : Nat) (es : List (Nat×Nat))
    (un : u≤H) (vn : v≤H) (within : ∀e∈es,e.1≤H ∧ e.2≤H) : pick s u v es=pick t u v es := by
  have filter : es.filter (allowed s u v)=es.filter (allowed t u v) := by
    apply List.filter_congr; intro e he
    simp only [allowed,same v vn e.1 (within e he).1,same u un e.2 (within e he).2]
  unfold pick
  rw [filter]
  cases h : es.filter (allowed t u v) with
  | nil => rfl
  | cons a tail =>
    apply congrArg some
    apply best_eq; intro e he
    rw [←h] at he
    obtain ⟨en,fn⟩ := within e (List.mem_filter.mp he).1
    simp only [SignedTourRepair.clip,same _ en _ fn]

private theorem step_eq {s t H} (same : Same H s t) (xs : List Nat) (within : Within H xs) :
    repairStep s xs=repairStep t xs ∧ Within H (repairStep s xs) := by
  have eq := opening_eq same xs within
  cases h : opening s xs with
  | none => simp only [repairStep,←eq,h]; exact ⟨True.intro,within⟩
  | some z =>
    obtain ⟨u,v,mid⟩ := z
    obtain ⟨un,vn,mn⟩ := open_within s H xs within h
    have pe := pick_eq same u v (internal mid) un vn (internal_bounded mid mn)
    cases out : pick s u v (internal mid) with
    | none => simp only [repairStep,←eq,h,←pe,out]; exact ⟨True.intro,within⟩
    | some e =>
      obtain ⟨x,y⟩ := e
      have ⟨se,size,_⟩ := swap_spec v x y H mid.length mid vn mn (Nat.le_refl _)
      rw [se] at size
      simp only [repairStep,←eq,h,←pe,out]; exact ⟨True.intro,wadd un size⟩

private theorem walk_eq {s t H} (same : Same H s t) (a b : Nat) (xs : List Nat)
    (an : a≤H) (bn : b≤H) (inside : Within H xs) :
    walk (bad s) a xs b=walk (bad t) a xs b := by
  induction xs generalizing a with
  | nil => simp [walk,bad,same a an b bn]
  | cons x xs ih =>
    obtain ⟨xn,tail⟩ := wcons inside
    simp only [walk,ih x xn tail,bad,same a an x xn]

private theorem iterate_eq {s t H} (same : Same H s t) (k : Nat) (xs : List Nat) (inside : Within H xs) :
    iterate s k xs=iterate t k xs := by
  induction k generalizing xs with
  | zero => rfl
  | succ k ih =>
    have cyc : cycleCost (bad s) xs=cycleCost (bad t) xs := by
      cases xs with
      | nil => rfl
      | cons a as => exact walk_eq same a a as (wcons inside).1 (wcons inside).1 (wcons inside).2
    have ⟨eq,wn⟩ := step_eq same xs inside
    simp only [iterate,cyc,←eq,ih _ wn]

theorem repair_eq (s t : Nat → Nat → Int) (n : Nat) (xs : List Nat)
    (inside : ∀i∈xs,i<n) (same : ∀i, i<n → ∀j, j<n → s i j=t i j) :
    repairTour s xs=repairTour t xs := by
  cases n with
  | zero =>
    have eq : xs=[] := by cases xs with
                          | nil => rfl
                          | cons u us => have := inside u (.head _); omega
    subst xs; rfl
  | succ h =>
    exact iterate_eq (H:=h) (fun i a j b => same i (by omega) j (by omega)) xs.length xs
      (fun i hi => by have := inside i hi; omega)

/-- The guarded dense-matrix repair returns the same tour, including the
fallback choice, as the reference weights on every reachable vertex. -/
theorem guarded_result (m : OrdinaryTourBitWork.Matrix) {n B : Nat} (fit : OrdinaryTourBitWork.Fits m n B)
    (s : Nat → Nat → Int) (t : TourAlgorithm.Tour (List.range n))
    (same : ∀ i, i<n → ∀ j, j<n → OrdinaryTourBitWork.weights m i j=s i j) :
    (guarded m t).1=(let r := measuredRepair s t.val
      if h : r.1.isPerm (List.range n) then ⟨r.1,List.isPerm_iff.mp h⟩ else t) ∧
    (guarded m t).2≤guardBudget n B := by
  obtain ⟨eq,c⟩ := guarded_spec m fit t
  have inside i (hi : i∈t.val) : i<n := List.mem_range.mp (t.property.mem_iff.mp hi)
  have both : (measuredRepair (OrdinaryTourBitWork.weights m) t.val).1=(measuredRepair s t.val).1 :=
    (repair_price_queries _ _).1.trans ((repair_eq _ _ n t.val inside same).trans (repair_price_queries s t.val).1.symm)
  refine ⟨eq.trans ?_,c⟩
  apply Subtype.ext; simp only [both]

end OrdinaryRepairLocality
#print axioms OrdinaryRepairLocality.repair_eq

#print axioms OrdinaryRepairLocality.guarded_result
