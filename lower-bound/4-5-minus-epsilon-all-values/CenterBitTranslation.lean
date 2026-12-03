import CenterBitScaling

/-! Translate signed-magnitude input to the nonnegative bit strings used by
the scaling optimizer. A binary borrow chain computes the difference R−a
even for noncanonical words with leading zeros. All widths allow padding. -/
namespace CenterBitTranslation
open RationalBitPreparation (Word Run value SignedWord signedValue)
open CenterBitDistances (Number lessEq lessEq_spec val width zero)
open CenterBitScaling (unsigned)
open private unsigned_val unsigned_width from CenterBitScaling

private def borrowCell (a b c : Bool) : Bool × Bool :=
  (xor (xor a b) c, ((!a) && (b || c)) || (b && c))

private theorem borrow_ok (a b c : Bool) :
    a.toNat + 2*(borrowCell a b c).2.toNat =
      b.toNat+c.toNat+(borrowCell a b c).1.toNat := by
  cases a <;> cases b <;> cases c <;> decide

/-- Consume one pad cell for each bit position, filling missing operand
bits with zero. The final borrow is stored separately from the result. -/
private def subtractBits : Word → Word → Word → Bool → Word × Bool × ℕ
  | [], _, _, c => ([], c, 1)
  | _::pad, a,b,c =>
    let h := borrowCell (a.headD false) (b.headD false) c
    let tail := subtractBits pad (a.drop 1) (b.drop 1) h.2
    (h.1::tail.1,tail.2.1,tail.2.2+12)

private theorem splitWord (x : Word) :
    value x = (x.headD false).toNat + 2*value (x.drop 1) := by cases x <;> rfl

private theorem subtract_spec (pad a b : Word) (c : Bool)
    (aw : a.length≤pad.length) (bw : b.length≤pad.length) :
    let out := subtractBits pad a b c
    value a + 2^pad.length * out.2.1.toNat = value b + c.toNat + value out.1 ∧
      out.1.length=pad.length ∧ out.2.2=12*pad.length+1 := by
  induction pad generalizing a b c with
  | nil =>
    have za : a=[] := List.length_eq_zero.mp (Nat.eq_zero_of_le_zero aw)
    have zb : b=[] := List.length_eq_zero.mp (Nat.eq_zero_of_le_zero bw)
    subst a; subst b; simp [subtractBits,value]
  | cons p pad ih =>
    let h := borrowCell (a.headD false) (b.headD false) c
    let tail := subtractBits pad (a.drop 1) (b.drop 1) h.2
    have la : (a.drop 1).length≤pad.length := by simp at aw; simp; omega
    have lb : (b.drop 1).length≤pad.length := by simp at bw; simp; omega
    obtain ⟨eq,sz,t⟩ := ih (a.drop 1) (b.drop 1) h.2 la lb
    change value (a.drop 1) + 2^pad.length * tail.2.1.toNat = _ + _ + value tail.1 at eq
    have bit := borrow_ok (a.headD false) (b.headD false) c
    change _ + 2*h.2.toNat = _ + _ + h.1.toNat at bit
    change value a + 2^(pad.length+1)*tail.2.1.toNat =
      value b + c.toNat + value (h.1::tail.1) ∧ (h.1::tail.1).length=pad.length+1 ∧ _ = _
    refine ⟨?_, by change tail.1.length+1 = pad.length+1; exact congrArg (·+1) sz, ?_⟩
    · rw [splitWord a,splitWord b,value,Nat.pow_succ]
      nlinarith only [eq,bit]
    · change tail.2.2+12=12*(pad.length+1)+1
      change tail.2.2=_ at t; omega

private theorem fitsValue (a : Word) : value a < 2^a.length := by
  induction a with
  | nil => decide
  | cons h t ih => cases h <;> simp only [value,List.length_cons,Nat.pow_succ,Bool.toNat_false,
      Bool.toNat_true] <;> omega

/-- A requested nonnegative difference has no outgoing borrow. Both the
copied padding spine and each single-bit subtraction are charged. -/
def difference (a b : Word) : Run :=
  let out := subtractBits (a++b) a b false
  (out.1, out.2.2+a.length+1)

theorem difference_spec (a b : Word) (le : value b≤value a) :
    value (difference a b).1 + value b = value a ∧
    (difference a b).1.length = a.length+b.length ∧
    (difference a b).2≤13*(a.length+b.length)+2 := by
  have ⟨eq,sz,t⟩ := subtract_spec (a++b) a b false (by simp) (by simp)
  have f := fitsValue (subtractBits (a++b) a b false).1
  rw [sz] at f
  simp only [Bool.toNat_false,Nat.add_zero] at eq
  cases carry : (subtractBits (a++b) a b false).2.1 <;> simp only [carry,Bool.toNat_false,
    Bool.toNat_true,Nat.mul_zero,Nat.mul_one,Nat.add_zero] at eq
  · refine ⟨?_, by simpa only [difference,List.length_append] using sz, ?_⟩
    · change value (subtractBits (a++b) a b false).1 + value b = value a
      omega
    · simp only [difference,t,List.length_append]; omega
  · omega

def shifted (r : Word) (z : SignedWord) : Run :=
  if z.1 then difference r z.2 else RationalBitPreparation.add r z.2 false

theorem shifted_spec (r : Word) (z : SignedWord) (B : ℕ)
    (rw' : r.length≤B) (zw : z.2.length≤B) (dominates : value z.2≤value r) :
    value (shifted r z).1 = (signedValue z + value r).toNat ∧
      (shifted r z).1.length≤2*B+1 ∧ (shifted r z).2≤26*B+2 := by
  cases z with | mk sign w =>
    cases sign
    · have h := RationalBitPreparation.add_spec r w false
      simp only [shifted,signedValue,Bool.false_eq_true,if_false] at *
      obtain ⟨eq,sz,c⟩ := h
      rw [eq]; simp only [Bool.toNat_false,Nat.add_zero]; omega
    · obtain ⟨eq,sz,c⟩ := difference_spec r w dominates
      simp only [shifted,signedValue,if_true] at *
      omega

private def top (xs : List Word) := xs.foldr (fun a z => max (value a) z) 0

def maximum : List Word → Run
  | [] => ([],1)
  | a::xs =>
    let tail := maximum xs
    let cmp := lessEq (unsigned a) (unsigned tail.1)
    (if cmp.1 then tail.1 else a, tail.2+cmp.2+2)

private theorem maximum_spec (xs : List Word) (B : ℕ) (bounded : ∀ a∈xs,a.length≤B) :
    value (maximum xs).1=top xs ∧ (maximum xs).1.length≤B ∧
      (maximum xs).2≤xs.length*(40*(B+1)+2)+1 := by
  induction xs with
  | nil => simp [maximum,top,value]
  | cons a xs ih =>
    have ⟨eq,sz,t⟩ := ih (fun x h => bounded x (.tail a h))
    have cap := bounded a (.head _)
    have ⟨cmp,cc⟩ := lessEq_spec (unsigned a) (unsigned (maximum xs).1) B
      (by rw [unsigned_width]; exact cap) (by rw [unsigned_width]; exact sz)
    simp only [unsigned_val,eq] at cmp
    norm_cast at cmp
    by_cases h : value a≤top xs
    · simp only [maximum,cmp.mpr h,if_true,List.length_cons,Nat.add_mul,one_mul]
      change _=max (value a) (top xs) ∧ _
      rw [max_eq_right h]
      exact ⟨eq,sz,by omega⟩
    · have no : (lessEq (unsigned a) (unsigned (maximum xs).1)).1≠true := fun e => h (cmp.mp e)
      simp only [maximum,if_neg no,List.length_cons,Nat.add_mul,one_mul]
      change _=max (value a) (top xs) ∧ _
      rw [max_eq_left (le_of_not_ge h)]
      exact ⟨rfl,cap,by omega⟩

/-- The highest set bit is obtained in one pass, including padded zeros.
The optional index counts positions from zero. -/
def highest : Word → Option ℕ
  | [] => none
  | b::t => match highest t with
      | some k => some (k+1)
      | none => if b then some 0 else none

private theorem highest_spec (w : Word) :
    (highest w=none ↔ value w=0) ∧ (∀ k, highest w=some k → k=(value w).log2 ∧ k<w.length) := by
  induction w with
  | nil => simp [highest,value]
  | cons b t ih =>
    cases h : highest t with
    | none =>
      have z := ih.1.mp h
      cases b <;> simp [highest,h,value,z,Nat.log2]
    | some k =>
      have z : value t≠0 := fun e => by have f := ih.1.mpr e; rw [h] at f; contradiction
      have ⟨eq,sz⟩ := ih.2 k h
      have even : b.toNat+2*value t≥2 := by omega
      have half : (b.toNat+2*value t)/2=value t := by cases b <;> simp <;> omega
      have lg : (b.toNat+2*value t).log2=k+1 := by rw [Nat.log2,if_pos even,half,←eq]
      simp only [highest,h,Option.some.injEq,Option.some_ne_none,value,List.length_cons]
      constructor
      · exact ⟨fun no => False.elim no,fun eq => by omega⟩
      · intro l el; subst l; exact ⟨lg.symm,by omega⟩

def rounds (r : Word) := ((highest (false::r)).getD 0)+1

theorem rounds_spec (r : Word) : rounds r=(2*value r).log2+1 ∧ rounds r≤r.length+2 := by
  let w := false::r
  have v : value w=2*value r := by simp [w,value]
  have ⟨z,h⟩ := highest_spec w
  unfold rounds; change (highest w).getD 0+1=_ ∧ _
  cases f : highest w with
  | none =>
    have e := z.mp f; rw [v] at e
    simp [e,rounds,w] at *
  | some l =>
    have ⟨eq,sz⟩ := h l f
    rw [v] at eq
    change l+1=_ ∧ _
    refine ⟨by omega,?_⟩
    change l+1≤_
    change l<r.length+1 at sz; omega

open CenterBitReaders (lookup lookup_cost readBudget)
open private lookup_from from CenterBitReaders
open private peak peak_ge translate_range optimize_table_eq from CenterAlgorithm

abbrev Input := List (Word × List (Word × SignedWord))

def chart (vs : List V) (key : V → Word) (w : V → V → SignedWord) : Input :=
  vs.map fun i => (key i,vs.map fun j => (key j,w i j))

def get (table : Input) (u v : Word) :=
  let r := lookup [] u table
  let t := lookup (false,[]) v r.1
  (t.1,r.2+t.2+2)

theorem get_spec (vs : List V) (all : ∀u,u∈vs) (key : V → Word) (inj : Function.Injective key)
    (Q : ℕ) (keys : ∀u,(key u).length≤Q) (w : V → V → SignedWord) (i j : V) :
    (get (chart vs key w) (key i) (key j)).1=w i j ∧
    (get (chart vs key w) (key i) (key j)).2≤readBudget vs.length Q := by
  let t := chart vs key w
  let r := vs.map fun j => (key j,w i j)
  have l : (lookup [] (key i) t).1=r := lookup_from _ _ inj _ vs i (all i)
  have rj : (lookup (false,[]) (key j) r).1=w i j := lookup_from _ _ inj _ vs j (all j)
  have ca := lookup_cost ([] : List (Word×SignedWord)) (key i) t
  have cb := lookup_cost (false,[]) (key j) r
  have tl : t.length=vs.length := List.length_map _ _
  have rl : r.length=vs.length := List.length_map _ _
  rw [tl] at ca; rw [rl] at cb
  have a := Nat.mul_le_mul_left vs.length (show 3*(key i).length+3≤3*Q+3 by have := keys i; omega)
  have b := Nat.mul_le_mul_left vs.length (show 3*(key j).length+3≤3*Q+3 by have := keys j; omega)
  change _ ∧ _ ≤ readBudget vs.length Q
  simp only [get,show chart vs key w=t by rfl,l,rj,readBudget]
  exact ⟨True.intro,by nlinarith only [ca,cb,a,b]⟩

private def rowWords (r : List (Word × SignedWord)) : List Word := r.map fun v => v.2.2
private def magnitudes (tbl : Input) : List Word := tbl.flatMap fun r => rowWords r.2

private theorem top_append (xs ys : List Word) : top (xs++ys)=max (top xs) (top ys) := by
  induction xs with
  | nil => simp [top]
  | cons a xs ih => change max _ (top (xs++ys))=max (max _ _) _; rw [ih,max_assoc]; rfl

private theorem abs_signed (w : SignedWord) : (signedValue w).natAbs=value w.2 := by
  cases w with | mk b s => cases b <;> simp [signedValue]

private theorem top_row (js : List V) (key : V → Word) (w : V → SignedWord) :
    top (rowWords (js.map fun j => (key j,w j)))=peak js (fun j => (signedValue (w j)).natAbs) := by
  induction js with
  | nil => rfl
  | cons a js ih => exact congrArg₂ max (abs_signed (w a)).symm ih

private theorem top_rows (is js : List V) (key : V → Word) (w : V → V → SignedWord) :
    top (magnitudes (is.map fun i => (key i,js.map fun j => (key j,w i j)))) =
      peak is (fun i => peak js (fun j => (signedValue (w i j)).natAbs)) := by
  induction is with
  | nil => rfl
  | cons a is ih =>
    change top (rowWords _ ++ magnitudes _) = max _ _
    rw [top_append,top_row,ih]; rfl

def radius (tbl : Input) : Run :=
  let ms := magnitudes tbl
  let res := maximum ms
  (res.1,res.2+4*ms.length+tbl.length+2)

theorem radius_spec (vs : List V) (key : V → Word) (w : V → V → SignedWord) (B : ℕ)
    (bounded : ∀ i j,(w i j).2.length≤B) :
    let r := radius (chart vs key w)
    value r.1=CenterAlgorithm.radius vs (fun i j => signedValue (w i j)) ∧ r.1.length≤B ∧
      r.2≤vs.length^2*(40*(B+1)+6)+vs.length+3 := by
  let t := chart vs key w
  have f : ∀a∈magnitudes t,a.length≤B := by
    intro a ha
    obtain ⟨row,rmem,amem⟩ := List.mem_flatMap.mp ha
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp rmem
    obtain ⟨cell,cmem,rfl⟩ := List.mem_map.mp amem
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp cmem
    exact bounded i j
  have sz : (magnitudes t).length=vs.length^2 := by
    have H (is : List V) : (magnitudes (is.map fun i => (key i,vs.map fun j => (key j,w i j)))).length=is.length*vs.length := by
      induction is with
      | nil => simp [magnitudes]
      | cons a is ih =>
        change (rowWords _ ++ magnitudes _).length = (is.length+1)*vs.length
        rw [List.length_append,ih]; simp [rowWords,Nat.add_mul,Nat.add_comm]
    simpa [t,chart,pow_two] using H vs
  have ⟨h,c,b⟩ := maximum_spec (magnitudes t) B f
  change _=CenterAlgorithm.radius _ _ ∧ _≤B ∧ _≤_
  refine ⟨h.trans (top_rows vs vs key w),c,?_⟩
  change (maximum (magnitudes t)).2+4*(magnitudes t).length+t.length+2≤_
  have tl : t.length=vs.length := List.length_map _ _
  rw [sz,tl]; rw [sz] at b; nlinarith only [b]

open CenterBitScaling (Source optimize scaleUnit)
open CenterBitReaders (Cells cells)
open CenterFactor (Factor)

def source (key : V → Word) (tbl : Input) (r : Word) : Source V := fun i j =>
  let z := get tbl (key i) (key j)
  let t := shifted r z.1
  (t.1,z.2+t.2+2)

def sourceBudget (n Q B : ℕ) := readBudget n Q+27*B+6

def factor (vs : List V) (key : V → Word) (d : ℕ) (seed : Cells) (tbl : Input) :=
  let r := radius tbl
  let k := rounds r.1
  let run := optimize vs key d seed k (source key tbl r.1)
  (run.1,r.2+run.2+5*(r.1.length+2)+1)

def factorBudget (n d Q B : ℕ) :=
  n^2*(40*(B+1)+6)+n+3 + (B+3)*scaleUnit n d (2*B+1) Q (sourceBudget n Q B) + 5*(B+2)+1

/-- On a keyed table of signed words this is the same factor used by the
production center. The comparison includes binary scaling, every residual
scan and update, locating the largest magnitude, and choosing its scale. -/
theorem factor_spec [DecidableEq V] (vs : List V) (nd : vs.Nodup) (all : ∀u,u∈vs)
    (key : V → Word) (inj : Function.Injective key) (Q B : ℕ) (keys : ∀u,(key u).length≤Q)
    (d : ℕ) (seed : V → V → ℤ) (feasible : Factor vs d seed) (w : V → V → SignedWord)
    (bounded : ∀i j,(w i j).2.length≤B) :
    let tbl := chart vs key w
    let r := (radius tbl).1
    let src := source key tbl r
    let z := fun i j => signedValue (w i j)
    let k := (2*CenterAlgorithm.radius vs z).log2+1
    let out := factor vs key d (cells vs key (fun _ _ => zero) seed) tbl
    out.1=cells vs key (fun i j => unsigned (src i j).1)
        (CenterAlgorithm.optimizeNat vs all d seed k (CenterAlgorithm.translated vs z)) ∧
      out.2≤factorBudget vs.length d Q B := by
  let tbl := chart vs key w
  let r := (radius tbl).1
  let src := source key tbl r
  let z := fun i j => signedValue (w i j)
  have ⟨eq,rw',rc⟩ := radius_spec vs key w B bounded
  change value r=CenterAlgorithm.radius vs z at eq
  have ⟨ke,ks⟩ := rounds_spec r
  rw [eq] at ke
  have ksz : rounds r≤B+2 := by change r.length≤B at rw'; omega
  have info (i j : V) :
      value (src i j).1=CenterAlgorithm.translated vs z i j ∧
        (src i j).1.length≤2*B+1 ∧ (src i j).2+rounds r≤sourceBudget vs.length Q B := by
    have mag : value (w i j).2≤value r := by
      rw [eq,←abs_signed]
      exact (peak_ge vs (fun v => (z i v).natAbs) j (all j)).trans
        (peak_ge vs (fun u => peak vs (fun v => (z u v).natAbs)) i (all i))
    have ⟨entry,read⟩ := get_spec vs all key inj Q keys w i j
    have ⟨s,a,b⟩ := shifted_spec r (w i j) B rw' (bounded i j) mag
    dsimp only [src,source]; rw [entry]
    refine ⟨?_,a,?_⟩
    · simpa only [CenterAlgorithm.translated,←eq] using s
    · unfold sourceBudget; change (get (chart vs key w) (key i) (key j)).2+_+2+_≤_
      omega
  have weights : (fun i j => value (src i j).1)=CenterAlgorithm.translated vs z :=
    funext fun i => funext fun j => (info i j).1
  have small i j : value (src i j).1<2^rounds r := by
    rw [(info i j).1,ke]
    exact lt_of_le_of_lt (translate_range vs z i j (all i) (all j)).2 Nat.lt_log2_self
  have ⟨run,c⟩ := CenterBitScaling.optimize_spec vs nd all key inj (2*B+1) Q (sourceBudget vs.length Q B)
    keys d (rounds r) seed feasible (fun _ _ => zero) src (fun i j => (info i j).2) small
  rw [weights,ke] at run
  let unit := scaleUnit vs.length d (2*B+1) Q (sourceBudget vs.length Q B)
  have scalec := Nat.mul_le_mul_right unit (show rounds r+1≤B+3 by omega)
  refine ⟨?_,?_⟩
  · change (optimize vs key d _ (rounds r) src).1=_
    rw [ke]; exact run
  · change (radius tbl).2+(optimize vs key d _ (rounds r) src).2+5*(r.length+2)+1≤_
    change _≤(rounds r+1)*unit at c
    change (radius tbl).2≤_ at rc
    change r.length≤B at rw'
    unfold factorBudget; change _≤_+ (B+3)*unit+5*(B+2)+1
    omega

end CenterBitTranslation
#print axioms CenterBitTranslation.difference_spec
#print axioms CenterBitTranslation.shifted_spec

#print axioms CenterBitTranslation.factor_spec
