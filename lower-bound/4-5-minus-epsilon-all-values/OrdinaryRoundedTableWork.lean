import OrdinaryFallbackLocal
import OrdinaryTourBitWork
import OrdinaryFactorLocalInput

/-! Materialized integer rounding from signed binary matrix entries. For
precision P, scaling takes P bit-serial additions and the quotient scans
at most P multiples of the positive denominator. In the factor solver
P is a fixed constant times the number of cities. -/
namespace OrdinaryRoundedTableWork
open CenterBitDistances (Number val width zero plus plus_spec lessEq lessEq_spec)
open OrdinaryTourBitWork (Matrix read read_bound weights Fits)
open OrdinaryInitialOptimization

private theorem sum_val (x y : Number) : val (plus x y).1=val x+val y :=
  (plus_spec _ _ _ (le_max_left ..) (le_max_right ..)).1

private theorem cmp (x y : Number) : (lessEq x y).1=true ↔ val x≤val y :=
  (lessEq_spec _ _ _ (le_max_left ..) (le_max_right ..)).1

def scale (x : Number) : Nat → Number × Nat
  | 0 => (zero,1)
  | p+1 =>
    let t := scale x p
    let s := plus t.1 x
    (s.1,t.2+s.2+4)

theorem scale_spec (x : Number) (p B : Nat) (sz : width x≤B) :
    val (scale x p).1=(p:Int)*val x ∧ width (scale x p).1≤B+p ∧
    (scale x p).2≤p*(24*(B+p)+8)+1 := by
  induction p with
  | zero => simp [scale,CenterBitDistances.zero,CenterBitDistances.val,CenterBitDistances.width,RationalBitPreparation.value]
  | succ p ih =>
    obtain ⟨eq,old,work⟩ := ih
    obtain ⟨v,ws,cs⟩ := plus_spec (scale x p).1 x (B+p) old (by omega)
    simp only [scale, v, eq, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
    refine ⟨trivial,by omega,?_⟩
    nlinarith only [work,cs,Nat.zero_le p]

/-- At the next successful test the accumulated denominator grows by one
copy. Only the small integer quotient is represented as a machine counter. -/
def quotient (D target : Number) : Nat → Number → Nat × Nat
  | 0,_ => (0,1)
  | fuel+1,acc =>
    let new := plus acc D
    let check := lessEq new.1 target
    if check.1 then
      let tail := quotient D target fuel new.1
      (tail.1+1,new.2+check.2+tail.2+5)
    else (0,new.2+check.2+5)

private theorem quotient_value (D target : Number) (d t fuel a : Nat) (acc : Number)
    (hd : 0<d) (dv : val D=d) (tv : val target=t) (av : val acc=(a*d:Nat))
    (lo : a≤t/d) (hi : t/d≤a+fuel) :
    (quotient D target fuel acc).1=t/d-a := by
  induction fuel generalizing a acc with
  | zero => simp only [quotient]; omega
  | succ f ih =>
    have nv : val (plus acc D).1 = ((a+1)*d:Nat) := by
      rw [sum_val,av,dv,Nat.add_mul,Nat.one_mul,Nat.cast_add]
    have ok : (lessEq (plus acc D).1 target).1=true ↔ a+1≤t/d := by
      rw [cmp,nv,tv]
      exact_mod_cast (Nat.le_div_iff_mul_le hd).symm
    by_cases next : a+1≤t/d
    · have h := ih (a+1) (plus acc D).1 nv next (by omega)
      simp only [quotient,ok.mpr next,if_true,h]
      omega
    · have fail := Bool.eq_false_iff.mpr (fun z => next (ok.mp z))
      simp only [quotient,fail,Bool.false_eq_true,if_false]
      omega

private theorem quotient_cost (D target : Number) (p B : Nat) (acc : Number)
    (dv : width D≤B) (av : width acc≤B) (tv : width target≤B+p+1) :
    (quotient D target p acc).2 ≤ p*(72*(B+p+2))+1 := by
  induction p generalizing B acc with
  | zero => simp [quotient]
  | succ p ih =>
    obtain ⟨_,nw,nc⟩ := plus_spec acc D B av dv
    have cmpC := (lessEq_spec (plus acc D).1 target (B+(p+1)+1) (by omega) tv).2
    have tail := ih (B+1) (plus acc D).1 (by omega) nw (by omega)
    simp only [quotient]
    split <;> dsimp only <;> nlinarith only [nc,cmpC,tail,Nat.zero_le B,Nat.zero_le p]

def round (P : Nat) (D x : Number) : Nat × Nat :=
  let check := lessEq D zero
  if check.1 then (0,check.2+3)
  else
    let t := scale x P
    let q := quotient D t.1 P zero
    (q.1,q.2+t.2+check.2+4)

def roundBudget (P B : Nat) := (P+1)*(140*(B+P+3))

theorem round_spec (P B d a : Nat) (D x : Number) (av : val x=a) (dv : val D=d)
    (room : a≤d) (sb : width x≤B) (db : width D≤B) :
    (round P D x).1 = P*a/d ∧ (round P D x).2 ≤ roundBudget P B := by
  have z : width zero=0 := rfl
  have vz : val zero=0 := rfl
  have c := (lessEq_spec D zero B db (by rw [z];omega)).2
  by_cases dz : d=0
  · have yes := (cmp D zero).mpr (by rw [dv,vz,dz];rfl)
    simp only [round,yes,if_true,dz,Nat.div_zero,true_and,roundBudget]
    nlinarith only [c,Nat.zero_le (P*B),Nat.zero_le (P*P),Nat.zero_le B,Nat.zero_le P]
  · have no := Bool.eq_false_iff.mpr (fun h => by have := (cmp D zero).mp h; rw [vz,dv] at this; omega)
    obtain ⟨valT,st,ct⟩ := scale_spec x P B sb
    have vt : val (scale x P).1=(P*a:Nat) := by rw [valT,av,Nat.cast_mul]
    have qle : P*a/d≤P := Nat.div_le_of_le_mul (by simpa [Nat.mul_comm] using Nat.mul_le_mul_left P room)
    have er := quotient_value D (scale x P).1 d (P*a) P 0 zero (by omega) dv vt (by simp [vz]) (Nat.zero_le _) (by simpa using qle)
    have cc := quotient_cost D (scale x P).1 P B zero db (by rw [z];omega) (by omega)
    simp only [round,no,Bool.false_eq_true,if_false,er,Nat.sub_zero,true_and,roundBudget]
    nlinarith only [ct,cc,c,Nat.zero_le (P*B),Nat.zero_le (P*P),Nat.zero_le B,Nat.zero_le P]


/-- Materialize all n indices in a single traversal. Their order has no
effect on the maximum. -/
def indices : Nat → List Nat × Nat
  | 0 => ([],1)
  | k+1 =>
    let t := indices k
    (k::t.1,t.2+5)

private theorem indices_spec (n : Nat) :
    (indices n).1.toFinset=Finset.range n ∧ (indices n).1.length=n ∧ (indices n).2=5*n+1 := by
  induction n with
  | zero => simp [indices]
  | succ n ih =>
    simp only [indices,List.toFinset_cons,ih,List.length_cons,Finset.range_succ]
    exact ⟨trivial,trivial,by omega⟩

/-- Missing, diagonal and negative input entries receive zero before the
maximum is taken. Both matrix orientations are scanned. -/
def cell (n : Nat) (m : Matrix) (i j : Nat) :=
  if i<n ∧ j<n ∧ i≠j then
    let x := read m i j
    let cmp := lessEq zero x.1
    (if cmp.1 then x.1 else zero,x.2+cmp.2+6)
  else (zero,5)

def cellBudget (n B : Nat) := 4*n+40*(B+1)+11

private theorem cell_spec (m : Matrix) (n B : Nat) (fit : Fits m n B) (i j : Nat) :
    val (cell n m i j).1=OrdinaryMatchingRounding.entry n (weights m) i j ∧
    width (cell n m i j).1≤B ∧ (cell n m i j).2≤cellBudget n B := by
  have v0 : val zero=0 := rfl
  have w0 : width zero=0 := rfl
  by_cases ok : i<n ∧ j<n ∧ i≠j
  · obtain ⟨sx,cx⟩ := read_bound m fit i j
    have cmpC := (lessEq_spec zero (read m i j).1 B (by rw [w0];omega) sx).2
    have eq := cmp zero (read m i j).1
    rw [v0] at eq
    simp only [cell,if_pos ok,OrdinaryMatchingRounding.entry,weights,cellBudget]
    by_cases nonneg : 0≤val (read m i j).1
    · simp only [eq.mpr nonneg,if_true,Int.toNat_of_nonneg nonneg]
      exact ⟨trivial,sx,by omega⟩
    · have h := Bool.eq_false_iff.mpr (fun z => nonneg (eq.mp z))
      simp only [h,Bool.false_eq_true,if_false,v0,w0]
      exact ⟨by omega,by omega,by omega⟩
  · simp [cell,OrdinaryMatchingRounding.entry,ok,v0,w0,cellBudget]

private def scan {α : Type} (fetch : α → Number × Nat) : List α → Number × Nat
  | [] => (zero,1)
  | a::xs =>
    let x := fetch a
    let t := scan fetch xs
    let test := lessEq x.1 t.1
    (if test.1 then t.1 else x.1,x.2+t.2+test.2+5)

private theorem scan_spec {α : Type} [DecidableEq α] (fetch : α → Number × Nat) (f : α → Nat)
    (xs : List α) (B C : Nat)
    (h : ∀ a, val (fetch a).1=f a ∧ width (fetch a).1≤B ∧ (fetch a).2≤C) :
    val (scan fetch xs).1=xs.toFinset.sup f ∧ width (scan fetch xs).1≤B ∧
    (scan fetch xs).2≤xs.length*(C+40*(B+1)+5)+1 := by
  induction xs with
  | nil => simp [scan,CenterBitDistances.val,CenterBitDistances.width,CenterBitDistances.zero,RationalBitPreparation.value]
  | cons a xs ih =>
    obtain ⟨eq,sx,cx⟩ := h a
    obtain ⟨et,st,ct⟩ := ih
    have test := lessEq_spec (fetch a).1 (scan fetch xs).1 B sx st
    have eqTest : (lessEq (fetch a).1 (scan fetch xs).1).1=true ↔ f a ≤ xs.toFinset.sup f := by
      rw [test.1,eq,et]; exact_mod_cast Iff.rfl
    simp only [scan,List.toFinset_cons,Finset.sup_insert,List.length_cons]
    rw [Nat.succ_mul xs.length]
    have cc := test.2
    by_cases small : f a≤xs.toFinset.sup f
    · simp only [eqTest.mpr small,if_true,sup_of_le_right small]
      exact ⟨et,st,by omega⟩
    · have fail := Bool.eq_false_iff.mpr (fun z => small (eqTest.mp z))
      simp only [fail,Bool.false_eq_true,if_false,sup_of_le_left (le_of_not_ge small)]
      exact ⟨eq,sx,by omega⟩

def maximum (n : Nat) (m : Matrix) :=
  let ids := indices n
  let rows := scan (fun i => scan (cell n m i) ids.1) ids.1
  (rows.1,ids.2+rows.2+2)

def scanBudget (n B C : Nat) := n*(C+40*(B+1)+5)+1
def maxBudget (n B : Nat) := 5*n+3+scanBudget n B (scanBudget n B (cellBudget n B))

theorem maximum_spec (m : Matrix) (n B : Nat) (fit : Fits m n B) :
    val (maximum n m).1 = OrdinaryMatchingRounding.maximum n (weights m) ∧
      width (maximum n m).1 ≤ B ∧ (maximum n m).2 ≤ maxBudget n B := by
  obtain ⟨eq,sz,ic⟩ := indices_spec n
  let ids := (indices n).1
  let f := OrdinaryMatchingRounding.entry n (weights m)
  have row (i : Nat) : val (scan (cell n m i) ids).1=(Finset.range n).sup (f i) ∧
      width (scan (cell n m i) ids).1≤B ∧ (scan (cell n m i) ids).2≤scanBudget n B (cellBudget n B) := by
    simpa only [ids,eq,sz,scanBudget] using scan_spec (cell n m i) (f i) ids B (cellBudget n B) (cell_spec m n B fit i)
  have tot := scan_spec (fun i => scan (cell n m i) ids) (fun i => (Finset.range n).sup (f i)) ids B
    (scanBudget n B (cellBudget n B)) row
  have valM : val (maximum n m).1 = OrdinaryMatchingRounding.maximum n (weights m) := by
    simpa only [maximum,ids,eq,f,OrdinaryMatchingRounding.maximum] using tot.1
  refine ⟨valM,tot.2.1,?_⟩
  have work := tot.2.2
  change _ ≤ (indices n).1.length*_+1 at work
  rw [sz] at work
  simp only [maximum,ic,maxBudget,scanBudget]
  dsimp only [ids,scanBudget] at work
  omega


open private below_maximum from OrdinaryMatchingRounding
abbrev Table (n : Nat) := List (EdgeId n × Nat)

/-- Lookup of the cached nonnegative integer for a canonical edge. -/
def get {n : Nat} : Table n → EdgeId n → Nat × Nat
  | [],_ => (0,1)
  | (key,price)::ts,e => if key=e then (price,8) else
    let r := get ts e
    (r.1,r.2+8)

theorem get_cost {n : Nat} (ts : Table n) (e : EdgeId n) : (get ts e).2 ≤ 8*ts.length+1 := by
  induction ts with
  | nil => simp [get]
  | cons h t ih =>
    cases h with | mk k p =>
      by_cases eq : k=e <;> simp only [get,eq,if_true,if_false,List.length_cons] <;> omega

private theorem get_map {n : Nat} (f : EdgeId n → Nat) (ids : List (EdgeId n)) (e : EdgeId n)
    (mem : e∈ids) : (get (ids.map (fun k => (k,f k))) e).1 = f e := by
  induction ids with
  | nil => simp at mem
  | cons k ks ih =>
    by_cases h : k=e
    · simp [get,h]
    · simpa [get,h] using ih ((List.mem_cons.mp mem).resolve_left (Ne.symm h))

private def rawPrice (n P : Nat) (m : Matrix) (e : EdgeId n) :=
  P*OrdinaryMatchingRounding.entry n (weights m) (label e).1 (label e).2 /
    OrdinaryMatchingRounding.maximum n (weights m)

private def build (n P : Nat) (m : Matrix) (D : Number) : List (EdgeId n) → Table n × Nat
  | [] => ([],1)
  | e::es =>
    let x := cell n m (label e).1 (label e).2
    let r := round P D x.1
    let t := build n P m D es
    ((e,r.1)::t.1,x.2+r.2+t.2+5)

private theorem build_spec (n P B : Nat) (m : Matrix) (fit : Fits m n B) (D : Number)
    (dv : val D=OrdinaryMatchingRounding.maximum n (weights m)) (dw : width D≤B)
    (ids : List (EdgeId n)) :
    (build n P m D ids).1=ids.map (fun e => (e,rawPrice n P m e)) ∧
    (build n P m D ids).2 ≤ ids.length*(cellBudget n B+roundBudget P B+5)+1 := by
  induction ids with
  | nil => simp [build]
  | cons e es ih =>
    obtain ⟨v,sw,cw⟩ := cell_spec m n B fit (label e).1 (label e).2
    have r := round_spec P B _ _ D _ v dv (below_maximum ..) sw dw
    refine ⟨?_,?_⟩
    · simp only [build,r.1,rawPrice,ih.1,List.map_cons]
    · have rc := r.2
      have tail := ih.2
      simp only [build,List.length_cons]
      rw [Nat.succ_mul es.length]
      omega

/-- Compute the matrix maximum exactly once, then store one rounded price
per undirected edge. A later call to get does not read the binary matrix. -/
def prepare (n P : Nat) (m : Matrix) : Table n × Nat :=
  let ids := OrdinaryFactorLocalInput.alphabet n
  let d := maximum n m
  let t := build n P m d.1 ids.1
  (t.1,ids.2+d.2+t.2+5)

def prepareBudget (n P B : Nat) := n*(12*n+8)+6*n+11+maxBudget n B+
  n^2*(cellBudget n B+roundBudget P B+5)

theorem prepare_spec (n P B : Nat) (m : Matrix) (fit : Fits m n B) :
    let out := prepare n P m
    (∀ e : EdgeId n, (get out.1 e).1=rawPrice n P m e) ∧ out.1.length≤n^2 ∧
      out.2≤prepareBudget n P B := by
  obtain ⟨_,all,len,cost⟩ := OrdinaryFactorLocalInput.alphabet_spec n
  obtain ⟨valM,szM,costM⟩ := maximum_spec m n B fit
  obtain ⟨tab,work⟩ := build_spec n P B m fit (maximum n m).1 valM szM (OrdinaryFactorLocalInput.alphabet n).1
  simp only [prepare,tab,List.length_map]
  refine ⟨fun e => get_map _ _ _ (all e),len,?_⟩
  have cap := Nat.mul_le_mul_right (cellBudget n B+roundBudget P B+5) len
  unfold prepareBudget
  omega

/-- Indexed rounded prices required by the production factor solver,
including the zero-denominator convention on all-zero instances. -/
theorem prepared (n B : Nat) (m : Matrix) (fit : Fits m n B) :
    let out := prepare n (OrdinaryMatchingRounding.precision n) m
    (∀e : EdgeId n, (get out.1 e).1=OrdinaryFallbackLocal.roundedEdge (weights m) e ∧
      (get out.1 e).2≤8*n^2+1) ∧ out.2≤prepareBudget n (OrdinaryMatchingRounding.precision n) B := by
  have spec := prepare_spec n (OrdinaryMatchingRounding.precision n) B m fit
  refine ⟨fun e => ⟨spec.1 e,?_⟩,spec.2.2⟩
  exact (get_cost _ _).trans (Nat.add_le_add_right (Nat.mul_le_mul_left 8 spec.2.1) 1)


/-- A conservative comparison alternative which explicitly peels one unit
from each city number. It is polynomial even when equality of two labels
is not charged as one word operation. -/
def unaryEq : Nat → Nat → Bool × Nat
  | 0,0 => (true,2)
  | 0,_+1 | _+1,0 => (false,2)
  | a+1,b+1 =>
    let t := unaryEq a b
    (t.1,t.2+4)

theorem unaryEq_spec (a b : Nat) :
    (unaryEq a b).1=decide (a=b) ∧ (unaryEq a b).2≤4*a+2 := by
  induction a generalizing b with
  | zero => cases b <;> simp [unaryEq]
  | succ a ih =>
    cases b with
    | zero => simp [unaryEq]
    | succ b =>
      have t := ih b
      simp only [unaryEq,t.1,Nat.succ.injEq,true_and]
      omega

private def unaryKey {n : Nat} (a b : EdgeId n) :=
  let u := unaryEq (label a).1 (label b).1
  let v := unaryEq (label a).2 (label b).2
  (u.1 && v.1,u.2+v.2+3)

private theorem unaryKey_spec {n : Nat} (a b : EdgeId n) :
    ((unaryKey a b).1=true ↔ a=b) ∧ (unaryKey a b).2 ≤ 8*n+7 := by
  have t := unaryEq_spec (label a).1 (label b).1
  have u := unaryEq_spec (label a).2 (label b).2
  constructor
  · simp only [unaryKey,t.1,u.1,Bool.and_eq_true,decide_eq_true_eq]
    constructor
    · rintro ⟨l,r⟩
      apply Subtype.ext
      apply Prod.ext <;> apply Fin.ext
      · exact l
      · exact r
    · rintro rfl; simp
  · change (unaryEq _ _).2+(unaryEq _ _).2+3 ≤ _
    have hl : (label a).1<n := (complete n).left a |>.isLt
    have hr : (label a).2<n := (complete n).right a |>.isLt
    omega

def getUnary {n : Nat} : Table n → EdgeId n → Nat × Nat
  | [],_ => (0,1)
  | (key,price)::ts,e =>
    let test := unaryKey key e
    if test.1 then (price,test.2+4) else
      let tail := getUnary ts e
      (tail.1,tail.2+test.2+4)

/-- Both access methods return the same cached price. An n-city table thus
costs at most n²(8n+11)+1 elementary unary inspections per lookup. -/
theorem getUnary_spec {n : Nat} (ts : Table n) (e : EdgeId n) :
    (getUnary ts e).1=(get ts e).1 ∧ (getUnary ts e).2≤ts.length*(8*n+11)+1 := by
  induction ts with
  | nil => simp [getUnary,get]
  | cons x xs ih =>
    obtain ⟨k,p⟩ := x
    have t := unaryKey_spec k e
    have c := t.2
    have old := ih.2
    simp only [getUnary,get,List.length_cons]
    rw [Nat.succ_mul xs.length]
    by_cases h : k=e
    · simp only [if_pos h,t.1.mpr h,if_true,true_and]
      omega
    · have f := Bool.eq_false_iff.mpr (fun z => h (t.1.mp z))
      simp only [if_neg h,f,Bool.false_eq_true,if_false,ih.1,true_and]
      omega

end OrdinaryRoundedTableWork
#print axioms OrdinaryRoundedTableWork.round_spec
#print axioms OrdinaryRoundedTableWork.maximum_spec
#print axioms OrdinaryRoundedTableWork.prepared
#print axioms OrdinaryRoundedTableWork.getUnary_spec
