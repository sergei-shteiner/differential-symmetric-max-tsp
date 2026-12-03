import CenterBitDistances
import OrdinaryFallbackCalls

/-! Signed binary tour comparisons in the exact branch of the differential
reduction. Each materialized candidate is evaluated once. Dense matrix
lookup walks the lists of rows and cells; leading zeroes are allowed. -/
namespace OrdinaryTourBitWork
open CenterBitDistances (Number val width zero plus plus_spec lessEq lessEq_spec)
open PathSplice TourAlgorithm

private def entry {T : Type} (fallback : T) : List T → Nat → T × Nat
  | [],_ => (fallback,1)
  | t::_,0 => (t,2)
  | _::ts,k+1 => let r := entry fallback ts k; (r.1,r.2+2)

private theorem entry_spec {T : Type} (fallback : T) (xs : List T) (k : Nat) :
    (entry fallback xs k).1 = xs[k]?.getD fallback ∧ (entry fallback xs k).2 ≤ 2*xs.length+2 := by
  induction xs generalizing k with
  | nil => simp [entry]
  | cons x xs ih =>
    cases k with
    | zero => simp [entry]
    | succ k =>
      have h := ih k
      simp [entry,h.1]
      omega

abbrev Matrix := List (List Number)

def read (m : Matrix) (i j : Nat) : Number × Nat :=
  let r := entry [] m i
  let e := entry zero r.1 j
  (e.1,r.2+e.2+1)

def weights (m : Matrix) (i j : Nat) := val (read m i j).1

def Fits (m : Matrix) (n B : Nat) : Prop :=
  m.length ≤ n ∧ ∀ r ∈ m, r.length ≤ n ∧ ∀ a ∈ r, width a ≤ B

private theorem get_default {T : Type} (xs : List T) (i : Nat) (d : T) :
    xs[i]?.getD d = d ∨ xs[i]?.getD d ∈ xs := by
  cases h : xs[i]? with
  | none => exact Or.inl rfl
  | some a => exact Or.inr (List.mem_iff_getElem?.mpr ⟨i,h⟩)

theorem read_bound (m : Matrix) {n B : Nat} (fits : Fits m n B) (i j : Nat) :
    width (read m i j).1 ≤ B ∧ (read m i j).2 ≤ 4*n+5 := by
  let r := (entry [] m i).1
  have size := entry_spec [] m i
  have rr : r = [] ∨ r ∈ m := by simpa [r,size.1] using get_default m i []
  have row : r.length ≤ n ∧ ∀ a ∈ r, width a ≤ B := by
    rcases rr with eq|hit
    · simp [eq]
    · exact fits.2 r hit
  have z := entry_spec zero r j
  have inside := get_default r j zero
  rw [← z.1] at inside
  refine ⟨?_,?_⟩
  · change width (entry zero r j).1 ≤ _
    rcases inside with out|a
    · rw [out]; exact Nat.zero_le _
    · exact row.2 _ a
  · change (entry [] m i).2+(entry zero r j).2+1 ≤ _
    have := fits.1
    omega

def walkBits (m : Matrix) (a : Nat) : List Nat → Nat → Number × Nat
  | [],z => read m a z
  | b::bs,z =>
    let e := read m a b
    let t := walkBits m b bs z
    let sum := plus e.1 t.1
    (sum.1, e.2+t.2+sum.2+1)

def walkCharge (n B len : Nat) := (len+1)*(4*n+24*(B+len)+12)

private theorem walk_spec (m : Matrix) {n B : Nat} (fits : Fits m n B) (a z : Nat) (xs : List Nat) :
    val (walkBits m a xs z).1 = walk (weights m) a xs z ∧
    width (walkBits m a xs z).1 ≤ B+xs.length ∧ (walkBits m a xs z).2 ≤ walkCharge n B xs.length := by
  induction xs generalizing a with
  | nil =>
    obtain ⟨sz,cost⟩ := read_bound m fits a z
    refine ⟨rfl,by simpa using sz,?_⟩
    change (read m a z).2 ≤ walkCharge n B 0
    unfold walkCharge; omega
  | cons x xs ih =>
    obtain ⟨eq,sz,cost⟩ := ih x
    obtain ⟨ew,ec⟩ := read_bound m fits a x
    have sum := plus_spec (read m a x).1 (walkBits m x xs z).1 (B+xs.length) (by omega) sz
    refine ⟨sum.1.trans (by rw [eq];rfl),by simpa [Nat.add_assoc] using sum.2.1,?_⟩
    change (read m a x).2 + (walkBits m x xs z).2 + (plus _ _).2 + 1 ≤ _
    have sc := sum.2.2
    simp only [walkCharge,List.length_cons] at cost ⊢
    nlinarith only [cost,ec,sc,Nat.zero_le n,Nat.zero_le B,Nat.zero_le xs.length]

def cycleBits (m : Matrix) : List Nat → Number × Nat
  | [] => (zero,1)
  | a::xs => walkBits m a xs a

theorem cycle_spec (m : Matrix) {n B : Nat} (fits : Fits m n B) (xs : List Nat) (len : xs.length ≤ n) :
    val (cycleBits m xs).1 = cycleCost (weights m) xs ∧
    width (cycleBits m xs).1 ≤ B+n ∧ (cycleBits m xs).2 ≤ walkCharge n B n := by
  cases xs with
  | nil => refine ⟨rfl,by simp [cycleBits,CenterBitDistances.zero,CenterBitDistances.width],?_⟩
           change 1 ≤ (n+1)*_
           apply Nat.succ_le_of_lt
           exact Nat.mul_pos (by omega) (by omega)
  | cons a xs =>
    have lt : xs.length ≤ n := by simp at len; omega
    obtain ⟨eq,sz,cost⟩ := walk_spec m fits a a xs
    refine ⟨eq,sz.trans (Nat.add_le_add_left lt B),cost.trans ?_⟩
    unfold walkCharge; gcongr

structure Winner (T : Type) where
  item : T
  price : Number
  work : Nat

def bestBits {T : Type} (cost : T → Number × Nat) (a : T) : List T → Winner T
  | [] => let v := cost a; ⟨a,v.1,v.2+1⟩
  | b::bs =>
    let tail := bestBits cost b bs
    let v := cost a
    let cmp := lessEq tail.price v.1
    if cmp.1 then ⟨a,v.1,tail.work+v.2+cmp.2+2⟩
    else ⟨tail.item,tail.price,tail.work+v.2+cmp.2+2⟩

private theorem best_spec_bits {T : Type} (cost : T → Number × Nat) (score : T → Int) (a : T)
    (xs : List T) (B C : Nat) (all : ∀ t ∈ a::xs,
      val (cost t).1 = score t ∧ width (cost t).1 ≤ B ∧ (cost t).2 ≤ C) :
    let r := bestBits cost a xs
    r.item = best score a xs ∧ r.price = (cost r.item).1 ∧
      r.work ≤ (xs.length+1)*(C+40*(B+1)+2) := by
  induction xs generalizing a with
  | nil => refine ⟨rfl,rfl,?_⟩
           have := (all a (.head _)).2.2
           simp [bestBits]; omega
  | cons b bs ih =>
    obtain ⟨er,val',work⟩ := ih b (fun t ht => all t (.tail _ ht))
    let r := bestBits cost b bs
    have aa := all a (.head _)
    have mem : r.item ∈ b::bs := er ▸ (best_spec score b bs).1
    have rr := all r.item (.tail _ mem)
    have cmp := lessEq_spec r.price (cost a).1 B (by rw [val']; exact rr.2.1) aa.2.1
    have same : (lessEq r.price (cost a).1).1 = true ↔ score (best score b bs) ≤ score a := by
      rw [cmp.1,val',rr.1,aa.1,← er]
    have bound : r.work + (cost a).2 + (lessEq r.price (cost a).1).2 + 2 ≤
        ((b::bs).length+1)*(C+40*(B+1)+2) := by
      have cc := cmp.2
      simp only [List.length_cons,Nat.add_mul,Nat.one_mul] at work ⊢
      dsimp only [r] at *
      omega
    by_cases pos : score (best score b bs) ≤ score a
    · have h := same.mpr pos
      simp only [bestBits,best,if_pos pos,show (lessEq (bestBits cost b bs).price (cost a).1).1=true from h,if_true]
      exact ⟨True.intro,True.intro,bound⟩
    · have h := Bool.eq_false_iff.mpr (fun x => pos (same.mp x))
      simp only [bestBits,best,if_neg pos,show (lessEq (bestBits cost b bs).price (cost a).1).1=false from h,Bool.false_eq_true,if_false]
      exact ⟨er,val',bound⟩

/-- Binary scoring and choosing the same tour as the exact branch's
selector, with its tie convention. The input list consists of the
materialized viable tours; enumeration and permutation filtering are
separate work. -/
theorem exact_choice (m : Matrix) (n B : Nat) (fits : Fits m n B) :
    let vs := List.range n
    let r := bestBits (cycleBits m) vs (ExactBranch.candidates vs)
    r.item = (exact (weights m) vs).val ∧
      r.work ≤ (n^n+1)*(walkCharge n B n+40*(B+n+1)+2) := by
  let vs := List.range n
  let ts := ExactBranch.candidates vs
  have len (t : List Nat) (ht : t∈vs::ts) : t.length ≤ n := by
    rcases List.mem_cons.mp ht with rfl|hit
    · simp [vs]
    · have p := List.isPerm_iff.mp (List.mem_filter.mp hit).2
      simp [p.length_eq,vs]
  have done' := best_spec_bits (cycleBits m) (cycleCost (weights m)) vs ts (B+n) (walkCharge n B n)
    (fun t ht => cycle_spec m fits t (len t ht))
  have count : ts.length ≤ n^n := by
    have h := List.length_filter_le (fun t => t.isPerm vs) (ExactBranch.words vs vs.length)
    simpa [ts,ExactBranch.candidates,ExactBranch.word_count,vs] using h
  exact ⟨done'.1,done'.2.2.trans (Nat.mul_le_mul_right _ (Nat.add_le_add_right count 1))⟩

/- The list of viable orders depends only on the number of cities. We
meter its construction as well, so the fixed small-order branch can use
a constant depending on the cutoff without an assumption about an oracle. -/
private def prependAll (a : Nat) : List (List Nat) → List (List Nat) × Nat
  | [] => ([],1)
  | u::us =>
    let tail := prependAll a us
    ((a::u)::tail.1,tail.2+3)

private theorem prepend_eq (a : Nat) (us : List (List Nat)) :
    (prependAll a us).1 = us.map (a::·) := by
  induction us with | nil => rfl | cons u us ih => simp [prependAll,ih]

private def appendLists {T : Type} : List T → List T → List T × Nat
  | [],ys => (ys,1)
  | a::xs,ys => let t := appendLists xs ys; (a::t.1,t.2+2)

private theorem append_eq {T : Type} (xs ys : List T) : (appendLists xs ys).1 = xs++ys := by
  induction xs with | nil => rfl | cons x xs ih => simp [appendLists,ih]

private def extendWords (ts : List (List Nat)) : List Nat → List (List Nat) × Nat
  | [] => ([],1)
  | a::as =>
    let prefixed := prependAll a ts
    let other := extendWords ts as
    let full := appendLists prefixed.1 other.1
    (full.1,prefixed.2+other.2+full.2+2)

private theorem extend_eq (ts : List (List Nat)) (as : List Nat) :
    (extendWords ts as).1 = as.flatMap (fun x => ts.map (x::·)) := by
  induction as with
  | nil => rfl
  | cons a as ih => simp [extendWords,append_eq,prepend_eq,ih]

private def words (alphabet : List Nat) : Nat → List (List Nat) × Nat
  | 0 => ([[]],2)
  | k+1 =>
    let tail := words alphabet k
    let out := extendWords tail.1 alphabet
    (out.1,tail.2+out.2+1)

private theorem words_eq (alphabet : List Nat) (k : Nat) : (words alphabet k).1 = ExactBranch.words alphabet k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [words,extend_eq,ih,ExactBranch.words]

/-- Structural equality for city numbers in unary; each step inspects
one constructor of each argument. The matrix lookup uses the same indices. -/
private def cityEq : Nat → Nat → Bool × Nat
  | 0,0 => (true,2)
  | 0,_+1 | _+1,0 => (false,2)
  | a+1,b+1 => let t := cityEq a b; (t.1,t.2+2)

private theorem cityEq_spec (a b : Nat) : (cityEq a b).1 = decide (a=b) := by
  induction a generalizing b with
  | zero => cases b <;> rfl
  | succ a ih => cases b with | zero => rfl | succ b => simpa [cityEq] using ih b

private def eraseOne (a : Nat) : List Nat → Option (List Nat) × Nat
  | [] => (none,1)
  | x::xs =>
    let c := cityEq a x
    if c.1 then (some xs,c.2+2)
    else let t := eraseOne a xs; (t.1.map (x::·),c.2+t.2+3)

private theorem erase_eq (a : Nat) (xs : List Nat) :
    (eraseOne a xs).1 = if a∈xs then some (xs.erase a) else none := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    by_cases h : a=x
    · subst x; simp [eraseOne,cityEq_spec]
    · by_cases m : a∈xs <;> simp [eraseOne,cityEq_spec,h,Ne.symm h,ih,m]

private def permTest : List Nat → List Nat → Bool × Nat
  | [],ys => (ys.isEmpty,2)
  | a::xs,ys =>
    let s := eraseOne a ys
    match s.1 with
    | none => (false,s.2+2)
    | some zs => let t := permTest xs zs; (t.1,s.2+t.2+2)

private theorem perm_eq (xs ys : List Nat) : (permTest xs ys).1 = xs.isPerm ys := by
  induction xs generalizing ys with
  | nil => rfl
  | cons x xs ih =>
    by_cases hx : x∈ys <;> simp [permTest,erase_eq,hx,List.isPerm,ih]

private def keepTours (vs : List Nat) : List (List Nat) → List (List Nat) × Nat
  | [] => ([],1)
  | t::ts =>
    let b := permTest t vs
    let rest := keepTours vs ts
    (if b.1 then t::rest.1 else rest.1,b.2+rest.2+2)

private theorem keep_eq (vs : List Nat) (ts : List (List Nat)) :
    (keepTours vs ts).1 = ts.filter (fun t => t.isPerm vs) := by
  induction ts with | nil => rfl | cons t ts ih => simp [keepTours,perm_eq,ih,List.filter_cons]

def catalog (vs : List Nat) : List (List Nat) × Nat :=
  let candidates := words vs vs.length
  let filtered := keepTours vs candidates.1
  (filtered.1,candidates.2+filtered.2+2)

theorem catalog_eq (vs : List Nat) : (catalog vs).1 = ExactBranch.candidates vs := by
  simp [catalog,keep_eq,words_eq,ExactBranch.candidates]

def small (m : Matrix) (n : Nat) : List Nat × Nat :=
  let vs := List.range n
  let c := catalog vs
  let winner := bestBits (cycleBits m) vs c.1
  (winner.item,c.2+winner.work+3*(n+1))

/-- The finite maximum can be bounded without estimating the price-free
catalog search. This sum occurs only in the complexity proof. -/
def catalogBound (cutoff : Nat) :=
  ∑ n ∈ Finset.range cutoff, (catalog (List.range n)).2

theorem small_spec (m : Matrix) (n B cutoff : Nat) (below : n < cutoff) (fits : Fits m n B) :
    (small m n).1 = (exact (weights m) (List.range n)).val ∧
      (small m n).2 ≤ catalogBound cutoff + (cutoff^cutoff+1)*
        (walkCharge cutoff B cutoff+40*(B+cutoff+1)+2) + 3*(cutoff+1) := by
  have catalogCost : (catalog (List.range n)).2 ≤ catalogBound cutoff :=
    Finset.single_le_sum (f:=fun i => (catalog (List.range i)).2) (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr below)
  have ⟨eq,b⟩ := exact_choice m n B fits
  have cp : n^n ≤ cutoff^cutoff :=
    (Nat.pow_le_pow_left below.le n).trans (Nat.pow_le_pow_right (by omega) below.le)
  have step : walkCharge n B n ≤ walkCharge cutoff B cutoff := by unfold walkCharge; gcongr
  have budget := Nat.mul_le_mul (Nat.add_le_add_right cp 1)
    (show walkCharge n B n+40*(B+n+1)+2 ≤ walkCharge cutoff B cutoff+40*(B+cutoff+1)+2 by omega)
  simp only [small,catalog_eq]
  exact ⟨eq,by omega⟩

end OrdinaryTourBitWork
#print axioms OrdinaryTourBitWork.cycle_spec
#print axioms OrdinaryTourBitWork.exact_choice
#print axioms OrdinaryTourBitWork.small_spec
