import OrdinarySquareTie

/-! Injective city relabelings preserve the strict separation of undirected
edge vectors, including relabelings that reverse the order of edge endpoints. -/
namespace OrdinaryTieRestriction
open OrdinaryTieBreaking TourAlgorithm Finset
open scoped BigOperators

private theorem dim_pos {n : Nat} (e : Fin (n*n)) : 0<n := by
  by_contra! h
  have hz : n=0 := by omega
  have he := e.isLt
  simp [hz] at he

private def row {n : Nat} (e : Fin (n*n)) : Fin n :=
  ⟨e.val/n,(Nat.div_lt_iff_lt_mul (dim_pos e)).mpr e.isLt⟩
private def col {n : Nat} (e : Fin (n*n)) : Fin n := ⟨e.val%n,Nat.mod_lt _ (dim_pos e)⟩

private def pack {n : Nat} (a b : Fin n) : Fin (n*n) :=
  ⟨n*a.val+b.val,calc
    n*a.val+b.val < n*a.val+n := Nat.add_lt_add_left b.isLt _
    _ = n*(a.val+1) := by rw [Nat.mul_add,Nat.mul_one]
    _ ≤ n*n := Nat.mul_le_mul_left n a.isLt⟩

private theorem row_pack {n : Nat} (a b : Fin n) : row (pack a b) = a := by
  apply Fin.ext
  change (n*a.val+b.val)/n = a.val
  rw [Nat.mul_add_div (Nat.zero_lt_of_lt a.isLt),Nat.div_eq_of_lt b.isLt,Nat.add_zero]

private theorem col_pack {n : Nat} (a b : Fin n) : col (pack a b) = b := by
  apply Fin.ext
  change (n*a.val+b.val)%n = b.val
  rw [Nat.mul_add_mod,Nat.mod_eq_of_lt b.isLt]

private theorem pack_row_col {n : Nat} (e : Fin (n*n)) : pack (row e) (col e) = e := by
  apply Fin.ext
  exact Nat.div_add_mod e.val n

private abbrev Upper (n : Nat) := {e : Fin (n*n) // row e ≤ col e}

private def transport {k n : Nat} (f : Fin k ↪ Fin n) (e : Upper k) : Fin (n*n) :=
  pack (min (f (row e.val)) (f (col e.val))) (max (f (row e.val)) (f (col e.val)))

private theorem unordered {A : Type} [LinearOrder A] (a b c d : A)
    (lo : min a b = min c d) (hi : max a b = max c d) :
    (a=c ∧ b=d) ∨ (a=d ∧ b=c) := by
  rcases le_total a b with h|h <;> rcases le_total c d with t|t
  · exact Or.inl ⟨by simpa [min_eq_left h,min_eq_left t] using lo,by simpa [max_eq_right h,max_eq_right t] using hi⟩
  · exact Or.inr ⟨by simpa [min_eq_left h,min_eq_right t] using lo,by simpa [max_eq_right h,max_eq_left t] using hi⟩
  · exact Or.inr ⟨by simpa [max_eq_left h,max_eq_right t] using hi,by simpa [min_eq_right h,min_eq_left t] using lo⟩
  · exact Or.inl ⟨by simpa [max_eq_left h,max_eq_left t] using hi,by simpa [min_eq_right h,min_eq_right t] using lo⟩

private def mapEdge {k n : Nat} (f : Fin k ↪ Fin n) : Upper k ↪ Fin (n*n) where
  toFun := transport f
  inj' := by
    intro e d same
    have low := congrArg row same
    have high := congrArg col same
    simp only [transport,row_pack] at low
    simp only [transport,col_pack] at high
    rcases unordered _ _ _ _ low high with ⟨a,b⟩|⟨a,b⟩
    · exact Subtype.ext ((pack_row_col e.val).symm.trans ((congrArg₂ pack (f.injective a)
        (f.injective b)).trans (pack_row_col d.val)))
    · have h := f.injective a
      have j := f.injective b
      have eq : row e.val = col e.val := le_antisymm e.property (by simpa [h,j] using d.property)
      exact Subtype.ext ((pack_row_col e.val).symm.trans
        ((congrArg₂ pack (eq.trans j) (eq.symm.trans h)).trans (pack_row_col d.val)))

private theorem sum_support {A B : Type} [Fintype A] [Fintype B] [DecidableEq B]
    (embed : A ↪ B) (g : B → Int) (zero : ∀ b, (∀ a, embed a ≠ b) → g b=0) :
    (∑ b, g b) = ∑ a, g (embed a) := by
  classical
  calc _ = ∑ b ∈ univ.map embed, g b := (sum_subset (subset_univ _) (fun b _ h =>
         zero b (fun a e => h (mem_map.mpr ⟨a,mem_univ _,e⟩)))).symm
       _ = _ := sum_map _ _ _

private def place {k n : Nat} (f : Fin k ↪ Fin n) (x : Fin (k*k) → Nat) (d : Fin (n*n)) : Nat :=
  ∑ e : Upper k, if mapEdge f e = d then x e.val else 0

private theorem place_here {k n : Nat} (f : Fin k ↪ Fin n) (x : Fin (k*k) → Nat) (e : Upper k) :
    place f x (mapEdge f e) = x e.val := by simp [place,(mapEdge f).injective.eq_iff]

private theorem place_away {k n : Nat} (f : Fin k ↪ Fin n) (x : Fin (k*k) → Nat) (d : Fin (n*n))
    (out : ∀ e, mapEdge f e ≠ d) : place f x d = 0 := by simp [place,out]

private theorem place_bounded {k n : Nat} (f : Fin k ↪ Fin n) (x : Fin (k*k) → Nat) (h : bounded x) :
    bounded (place f x) := by
  intro d
  by_cases hit : ∃ e, mapEdge f e = d
  · obtain ⟨e,rfl⟩ := hit
    exact (place_here f x e).le.trans (h e.val)
  · rw [place_away f x d (fun e he => hit ⟨e,he⟩)]
    decide

private theorem place_canonical {k n : Nat} (f : Fin k ↪ Fin n) (x : Fin (k*k) → Nat) :
    Canonical (place f x) := by
  intro d order
  apply place_away
  intro e eq
  subst d
  change col (transport f e) < row (transport f e) at order
  rw [transport,col_pack,row_pack] at order
  exact (not_lt_of_ge ((min_le_left _ _).trans (le_max_left _ _))) order

private theorem placed_score {k n : Nat} (f : Fin k ↪ Fin n) (w z : Weights)
    (sym : ∀ i j, w i j=w j i) (rel : ∀ i j : Fin k, z i j = w (f i) (f j))
    (x : Fin (k*k) → Nat) (cx : Canonical x) :
    score (readCity n w) (place f x) = score (readCity k z) x := by
  let inc : Upper k ↪ Fin (k*k) := ⟨Subtype.val,Subtype.val_injective⟩
  have left := sum_support (mapEdge f) (fun d => readCity n w d * (place f x d : Int))
    (fun d h => by simp [place_away f x d h])
  have right := sum_support inc (fun e => readCity k z e * (x e : Int))
    (fun e h => by
      have out : e.val%k < e.val/k := by
        by_contra! le
        exact h ⟨e,le⟩ rfl
      simp [cx e out])
  unfold score
  rw [left,right]
  apply sum_congr rfl
  intro e _
  change readCity n w (mapEdge f e) * (place f x (mapEdge f e) : Int) = readCity k z e.val * (x e.val : Int)
  rw [place_here]
  have weights : readCity n w (mapEdge f e) = readCity k z e.val := by
    change w (row (transport f e)).val (col (transport f e)).val = z (row e.val).val (col e.val).val
    rw [rel,transport,row_pack,col_pack]
    rcases le_total (f (row e.val)) (f (col e.val)) with ab|ba
    · rw [min_eq_left ab,max_eq_right ab]
    · rw [min_eq_right ba,max_eq_left ba,sym]
  rw [weights]

/-- Separated weights remain separated on any injectively relabeled subset.
Only equality of city weights on that subset is required of the small matrix. -/
theorem separated_of_injection {k n : Nat} (f : Fin k ↪ Fin n) (w z : Weights)
    (sym : ∀ i j, w i j = w j i) (large : Separated n w)
    (rel : ∀ i j : Fin k, z i j = w (f i) (f j)) : Separated k z := by
  intro a b ha hb ca cb eq
  have bigger : score (readCity n w) (place f a) = score (readCity n w) (place f b) := by
    rw [placed_score f w z sym rel a ca,placed_score f w z sym rel b cb,eq]
  have vectors := large _ _ (place_bounded f a ha) (place_bounded f b hb)
    (place_canonical f a) (place_canonical f b) bigger
  funext e
  by_cases h : row e ≤ col e
  · let slot : Upper k := ⟨e,h⟩
    exact (place_here f a slot).symm.trans ((congrFun vectors (mapEdge f slot)).trans (place_here f b slot))
  · have out : e.val%k < e.val/k := lt_of_not_ge h
    rw [ca e out,cb e out]

/-- The city matrix indexed by the chosen labels, extended by zero outside
the smaller complete graph. The labels can occur in any order. -/
def restrict {k n : Nat} (f : Fin k ↪ Fin n) (w : Weights) (i j : Nat) : Int :=
  if hi : i < k then if hj : j < k then w (f ⟨i,hi⟩) (f ⟨j,hj⟩) else 0 else 0

theorem restrict_symmetric {k n : Nat} (f : Fin k ↪ Fin n) (w : Weights)
    (sym : ∀ i j, w i j = w j i) (i j : Nat) : restrict f w i j = restrict f w j i := by
  by_cases a : i<k <;> by_cases b : j<k <;> simp [restrict,a,b,sym]

theorem separated_restriction {k n : Nat} (f : Fin k ↪ Fin n) (w : Weights)
    (sym : ∀ i j, w i j = w j i) (large : Separated n w) : Separated k (restrict f w) := by
  apply separated_of_injection f w _ sym large
  intro i j
  simp [restrict,i.isLt,j.isLt]

open OrdinarySquareTie OrdinaryDual OrdinaryColors

/-- The two-square obstruction is impossible on any eight selected cities of
a separated matrix when the two local optimality conditions hold there.
The local hypotheses must be established for the ambient construction. -/
theorem excluded_on_eight_cities {n : Nat} (f : Fin 8 ↪ Fin n) (w : Weights)
    (sym : ∀ i j, w i j = w j i) (large : Separated n w)
    (best : ∀ X, Feasible network need X →
      ∑ e ∈ X, tags (restrict f w) e.1 e.2 ≤ ∑ e ∈ factor Variant.original, tags (restrict f w) e.1 e.2)
    (cover_max : ∀ c : List (List Nat), c.flatten.Perm (List.range 8) →
      (∀ s ∈ c, 3 ≤ s.length) → edgeWeight (restrict f w) (c.flatMap circuit) ≤ edgeWeight (restrict f w) OrdinarySquareSwitch.rims) :
    False :=
  excluded_on_separated _ (restrict_symmetric f w sym) (separated_restriction f w sym large) best cover_max

open OrdinaryColors PathSplice

local instance : BEq Edge := instBEqOfDecidableEq
local instance : LawfulBEq Edge where
  eq_of_beq := of_decide_eq_true
  rfl := of_decide_eq_self_eq_true _

/-- Count a concrete list of normalized undirected city edges in matrix slots. -/
private def counts {n : Nat} (xs : List Edge) (e : Fin (n*n)) :=
  xs.count ((row e).val,(col e).val)

private theorem list_score {n : Nat} (w : Weights) (xs : List Edge)
    (bounds : ∀ a ∈ xs, a.1<n ∧ a.2<n) :
    score (readCity n w) (counts xs) = edgeWeight w xs := by
  induction xs with
  | nil => simp [score,counts,edgeWeight,total]
  | cons a xs ih =>
    obtain ⟨hl,hr⟩ := bounds a (by simp)
    let id := pack (⟨a.1,hl⟩ : Fin n) ⟨a.2,hr⟩
    have read : readCity n w id = w a.1 a.2 := by
      change w (row id).val (col id).val = _
      simp [id,row_pack,col_pack]
    have same (e : Fin (n*n)) : a=((row e).val,(col e).val) ↔ e=id := by
      constructor
      · intro h
        have left : (⟨a.1,hl⟩ : Fin n) = row e := Fin.ext (congrArg Prod.fst h)
        have right : (⟨a.2,hr⟩ : Fin n) = col e := Fin.ext (congrArg Prod.snd h)
        simp only [id,left,right,pack_row_col]
      · rintro rfl
        simp [id,row_pack,col_pack]
    have split (e : Fin (n*n)) : (counts (a::xs) e : Int) = counts xs e + if e=id then 1 else 0 := by
      simp [counts,List.count_cons,beq_iff_eq,same,eq_comm (a:=((row e).val,(col e).val)) (b:=a)]
    have tail := ih (fun e he => bounds e (List.mem_cons_of_mem _ he))
    unfold score at *
    simp only [split,mul_add,mul_ite,mul_one,mul_zero,Finset.sum_add_distrib,Finset.sum_ite_eq',
      Finset.mem_univ,if_true,read,tail]
    exact add_comm ..

/-- Two simple, normalized edge bags of equal separated weight must have
identical edge multisets. A witness edge appearing in just one suffices. -/
theorem equal_bags {n : Nat} (w : Weights) (sep : Separated n w) (xs ys : List Edge)
    (nx : xs.Nodup) (ny : ys.Nodup)
    (vx : ∀ e ∈ xs, e.1 ≤ e.2 ∧ e.2 < n) (vy : ∀ e ∈ ys, e.1 ≤ e.2 ∧ e.2 < n)
    (tie : edgeWeight w xs = edgeWeight w ys) : xs.Perm ys := by
  have canon (l : List Edge) (v : ∀ e ∈ l, e.1 ≤ e.2 ∧ e.2 < n) : @Canonical n (counts l) := by
    intro e back
    apply List.count_eq_zero.mpr
    intro hit
    exact (Nat.not_le_of_lt back) (v _ hit).1
  have bound (l : List Edge) (nd : l.Nodup) : @bounded (n*n) (counts l) :=
    fun e => (List.nodup_iff_count_le_one.mp nd _).trans (by decide : 1 ≤ 2)
  have pay (l : List Edge) (v : ∀ e ∈ l, e.1 ≤ e.2 ∧ e.2 < n) :=
    list_score w l (fun e he => ⟨(v e he).1.trans_lt (v e he).2,(v e he).2⟩)
  have eq := sep (counts xs) (counts ys) (bound xs nx) (bound ys ny) (canon xs vx) (canon ys vy)
    ((pay xs vx).trans (tie.trans (pay ys vy).symm))
  apply List.perm_iff_count.mpr
  intro e
  by_cases inside : e.1 < n ∧ e.2 < n
  · have h := congrFun eq (pack ⟨e.1,inside.1⟩ ⟨e.2,inside.2⟩)
    simpa [counts,row_pack,col_pack] using h
  · have miss (l : List Edge) (v : ∀ a ∈ l, a.1 ≤ a.2 ∧ a.2 < n) : l.count e = 0 :=
      List.count_eq_zero.mpr (fun he => inside ⟨(v e he).1.trans_lt (v e he).2,(v e he).2⟩)
    rw [miss xs vx,miss ys vy]

end OrdinaryTieRestriction
#print axioms OrdinaryTieRestriction.separated_of_injection

#print axioms OrdinaryTieRestriction.separated_restriction
#print axioms OrdinaryTieRestriction.excluded_on_eight_cities
#print axioms OrdinaryTieRestriction.equal_bags
