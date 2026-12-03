import CenterBitReaders

/-! Materialized updates and bounded cancellations of the centering
optimizer. A cycle updates the numeric occupancy of each directed edge
by the signed sum of its jumps and rebuilds the binary residual tags. -/
namespace CenterBitScaling
open RationalBitPreparation (Word)
open CenterBitDistances (Number val width zero plus plus_spec lessEq lessEq_spec negate)
open CenterBitReaders CenterOptimal CenterScaling CenterFactor
open private cell_spec from CenterBitReaders

variable {V : Type}

def one : Number := ⟨[true],[]⟩

private theorem val_one : val one = 1 := by decide
private theorem width_one : width one=1 := rfl
private theorem val_zero : val zero=0 := rfl
private theorem width_zero : width zero=0 := rfl

def eqNumber (a b : Number) : Bool × ℕ :=
  let ab := lessEq a b
  let ba := lessEq b a
  (ab.1 && ba.1,ab.2+ba.2+1)

private theorem eqNumber_spec (a b : Number) (B : ℕ) (aw : width a≤B) (bw : width b≤B) :
    ((eqNumber a b).1=true ↔ val a=val b) ∧ (eqNumber a b).2≤80*(B+1)+1 := by
  obtain ⟨ab,c⟩ := lessEq_spec a b B aw bw
  obtain ⟨ba,d⟩ := lessEq_spec b a B bw aw
  simp only [eqNumber,Bool.and_eq_true,ab,ba]
  constructor <;> omega

def tag (z : Number) : Option Bool × ℕ :=
  let a := eqNumber z zero
  if a.1 then (some false,a.2+1)
  else
    let b := eqNumber z one
    (if b.1 then some true else none,a.2+b.2+2)

private theorem tag_spec (z : Number) (B : ℕ) (zw : width z≤ B) (large : 1≤B) :
    (tag z).1=occupancy (val z) ∧ (tag z).2≤161*(B+1)+4 := by
  obtain ⟨a,ca⟩ := eqNumber_spec z zero B zw (by simp [width_zero])
  obtain ⟨b,cb⟩ := eqNumber_spec z one B zw (width_one ▸ large)
  rw [val_zero] at a; rw [val_one] at b
  by_cases z0 : val z=0
  · simp [tag,a.mpr z0,occupancy,z0]; omega
  · have no : (eqNumber z zero).1 ≠ true := fun h => z0 (a.mp h)
    simp only [tag,if_neg no,occupancy,if_neg z0]
    by_cases z1 : val z=1
    · simp [b.mpr z1,z1]; omega
    · have off : (eqNumber z one).1≠true := fun h => z1 (b.mp h)
      simp [off,z1]; omega

private def delta (key : V → Word) (i j x z : V) (rev : Bool) : Number × ℕ :=
  let a := wordEq (key i) (key x)
  let b := wordEq (key j) (key z)
  (if a.1 && b.1 then if rev then negate one else one else zero,a.2+b.2+3)

def jumpWord (key : V → Word) (i j : V) : Node V → Node V → Number × ℕ
  | .inl x, .inr z => delta key i j x z false
  | .inr z, .inl x => delta key i j x z true
  | _, _ => (zero,1)

private theorem delta_spec [DecidableEq V] (key : V → Word) (inj : Function.Injective key)
    (Q : ℕ) (keys : ∀u,(key u).length≤Q) (i j x z : V) (rev : Bool) :
    let a := delta key i j x z rev
    val a.1 = (if rev then -(hit i x * hit j z) else hit i x * hit j z) ∧
    width a.1≤1 ∧ a.2≤6*Q+5 := by
  obtain ⟨a,ac⟩ := wordEq_spec (key i) (key x)
  obtain ⟨b,bc⟩ := wordEq_spec (key j) (key z)
  have ik := keys i; have jk := keys j
  simp only [delta,Bool.and_eq_true, a,b,inj.eq_iff]
  refine ⟨?_,?_,by omega⟩
  · cases rev <;> by_cases l : i=x <;> by_cases r : j=z <;>
      simp [l,r,hit,one,zero,negate,val,RationalBitPreparation.value]
  · split
    · cases rev <;> decide
    · decide

private theorem jump_spec [DecidableEq V] (key : V → Word) (inj : Function.Injective key)
    (Q : ℕ) (keys : ∀u,(key u).length≤Q) (i j : V) (a b : Node V) :
    let z := jumpWord key i j a b
    val z.1=jump a b i j ∧ width z.1≤1 ∧ z.2≤6*Q+5 := by
  cases a <;> cases b
  case inl.inl | inr.inr => simp [jumpWord,jump,val_zero,width_zero]
  case inl.inr x z => simpa [jumpWord,jump] using delta_spec key inj Q keys i j x z false
  case inr.inl z x => simpa [jumpWord,jump] using delta_spec key inj Q keys i j x z true

private def base (occupied : Option Bool) := if occupied=some true then one else zero

private theorem base_eq (y : ℤ) (binary : y=0 ∨ y=1) :
    val (base (occupancy y))=y ∧ width (base (occupancy y))≤1 := by
  rcases binary with rfl | rfl <;> decide

def updateCell (key : V → Word) (T : Cells) (s : Node V) (pre : List (Node V)) (i j : V) :=
  let cell := readCell T (key i) (key j)
  let change := CenterBitScan.pathPrice (jumpWord key i j) s (pre++[s])
  let next := plus (base cell.1.occupied) change.1
  let label := tag next.1
  ((⟨cell.1.cost,label.1⟩ : Cell),cell.2+pre.length+change.2+next.2+label.2+5)

def updateBudget (n Q : ℕ) := (2*n+3)*(256*(2*n+Q+4)+readBudget n Q)

theorem updateCell_spec [DecidableEq V] (vs : List V) (all : ∀i,i∈vs)
    (key : V → Word) (inj : Function.Injective key) (Q : ℕ) (keys : ∀u,(key u).length≤Q)
    (w : V → V → Number) (y : V → V → ℤ) (binary : ∀i j,y i j=0 ∨ y i j=1)
    (s : Node V) (pre : List (Node V)) (short : pre.length+1≤2*vs.length) (i j : V) :
    let out := updateCell key (cells vs key w y) s pre i j
    out.1=⟨w i j,occupancy (toggle y s pre i j)⟩ ∧ out.2≤updateBudget vs.length Q := by
  have ⟨orig,lookup⟩ := cell_spec vs key inj Q keys w y i j (all i) (all j)
  let pathRun := CenterBitScan.pathPrice (jumpWord key i j) s (pre++[s])
  have js := jump_spec key inj Q keys i j
  obtain ⟨cv,cw,cc⟩ := CenterBitScan.pathPrice_spec (jumpWord key i j) s (pre++[s]) 1 (6*Q+5)
    (fun a b => (js a b).2)
  simp only [fun a b => (js a b).1] at cv
  simp only [List.length_append,List.length_cons,List.length_nil,zero_add] at cw cc
  have ⟨ov,ow⟩ := base_eq (y i j) (binary i j)
  obtain ⟨nv,nw,nc⟩ := plus_spec (base (occupancy (y i j))) pathRun.1 (2*vs.length+1) (by omega) (by dsimp [pathRun]; omega)
  obtain ⟨tv,tc⟩ := tag_spec (plus (base (occupancy (y i j))) pathRun.1).1 _ nw (by omega)
  change val pathRun.1 = _ at cv
  rw [nv,ov,cv] at tv
  have c1 : (pre.length+1+1)*(25*(1+(pre.length+1)+1)+(6*Q+5)) ≤
      (2*vs.length+1)*(25*(1+2*vs.length+1)+(6*Q+5)) := Nat.mul_le_mul (by omega) (by omega)
  simp only [updateCell,orig]
  change _ ∧ _+pre.length+pathRun.2+(plus _ pathRun.1).2+(tag _).2+5 ≤ _
  constructor
  · rw [tv]; rfl
  · change pathRun.2 ≤ _ at cc
    unfold updateBudget
    nlinarith only [cc.trans c1,lookup,nc,tc,short,Nat.zero_le vs.length,Nat.zero_le Q,
      Nat.zero_le (vs.length*Q),Nat.zero_le (vs.length*vs.length),
      Nat.zero_le (readBudget vs.length Q), Nat.zero_le (vs.length*readBudget vs.length Q)]

def mapMeter (f : A → B × ℕ) : List A → List B × ℕ
  | [] => ([],1)
  | a::xs =>
    let head := f a
    let tail := mapMeter f xs
    (head.1 :: tail.1,head.2+tail.2+2)

theorem mapMeter_spec (f : A → B × ℕ) (xs : List A) (K : ℕ) (bound : ∀ x∈xs, (f x).2 ≤ K) :
    (mapMeter f xs).1=xs.map (fun x => (f x).1) ∧ (mapMeter f xs).2≤xs.length*(K+2)+1 := by
  induction xs with
  | nil => simp [mapMeter]
  | cons a xs ih =>
    have ⟨v,c⟩ := ih (fun x h => bound x (.tail a h))
    have cap := bound a (.head _)
    simp only [mapMeter,List.map_cons,List.length_cons,v,Nat.add_mul,one_mul]
    exact ⟨trivial,by omega⟩

def replaceCells (vs : List V) (key : V → Word) (entry : V → V → Cell × ℕ) :=
  mapMeter (fun i =>
    let row := mapMeter (fun j => let v := entry i j; ((key j,v.1),v.2+1)) vs
    ((key i,row.1),row.2+1)) vs

def gridCost (n C : ℕ) := n*(n*(C+3)+4)+1

theorem replaceCells_spec (vs : List V) (key : V → Word) (entry : V → V → Cell × ℕ)
    (C : ℕ) (cap : ∀ i∈vs, ∀ j∈vs,(entry i j).2≤C) :
    (replaceCells vs key entry).1 = vs.map (fun i => (key i,vs.map (fun j => (key j,(entry i j).1)))) ∧
      (replaceCells vs key entry).2 ≤ gridCost vs.length C := by
  let inner := fun i => mapMeter (fun j => ((key j,(entry i j).1),(entry i j).2+1)) vs
  have row i (h : i∈vs) := mapMeter_spec (fun j => ((key j,(entry i j).1),(entry i j).2+1)) vs (C+1) (fun j hj => Nat.succ_le_succ (cap i h j hj))
  let outer := fun i => ((key i,(inner i).1),(inner i).2+1)
  have high (i) (h : i∈vs) : (outer i).2≤vs.length*(C+3)+2 := by
    have r := (row i h).2
    change (inner i).2≤vs.length*(C+3)+1 at r
    change (inner i).2+1≤_
    omega
  have whole := mapMeter_spec outer vs (vs.length*(C+3)+2) high
  refine ⟨whole.1.trans ?_,?_⟩
  · apply List.map_congr_left
    intro i hi
    have r := (row i hi).1
    change (inner i).1 = _ at r
    change (key i,(inner i).1) = _
    rw [r]
  · exact whole.2

def passCost (n B Q : ℕ) :=
  let m := 2*n
  let R := readBudget n Q
  (m+1)*CenterBitScan.scanBudget m B (R+2) (3*Q+2) (R+3*Q+5) + 1

def cancellations (vs : List V) (key : V → Word) : ℕ → Cells → Cells × ℕ
  | 0, table => (table,1)
  | fuel+1, table =>
    let scan := concrete vs key table
    match scan.1 with
    | none => (table,scan.2+1)
    | some (s,pre) =>
      let changed := replaceCells vs key (updateCell key table s pre)
      let later := cancellations vs key fuel changed.1
      (later.1,scan.2+changed.2+later.2+3)

def roundUnit (n B Q : ℕ) := passCost n B Q + gridCost n (updateBudget n Q) + 4

theorem cancellations_spec [DecidableEq V] (vs : List V) (nd : vs.Nodup) (all : ∀i,i∈vs)
    (key : V → Word) (inj : Function.Injective key) (B Q : ℕ) (keys : ∀u,(key u).length≤Q)
    (w : V → V → Number) (bounded : ∀i j,width (w i j)≤B) (y : V → V → ℤ)
    (d : ℕ) (fy : Factor vs d y) (fuel : ℕ) :
    let z := fun i j => val (w i j)
    let out := cancellations vs key fuel (cells vs key w y)
    out.1 = cells vs key w (cancel (CenterScan.scan vs all) z fuel y) ∧
    out.2 ≤ fuel*roundUnit vs.length B Q+1 := by
  let z := fun i j => val (w i j)
  induction fuel generalizing y with
  | zero => simp [cancellations,cancel]
  | succ k ih =>
    have ⟨eq,sc⟩ := concrete_scan vs all key inj B Q keys w bounded y
    change (concrete vs key (cells vs key w y)).2 ≤ passCost vs.length B Q at sc
    cases decision : CenterScan.scan vs all y z with
    | done no =>
      dsimp only [z] at decision
      rw [decision] at eq
      simp only [cancellations,eq,cancel,decision,Nat.succ_mul]
      constructor
      · trivial
      · unfold roundUnit; omega
    | improve c =>
      dsimp only [z] at decision
      rw [decision] at eq
      have hit : (concrete vs key (cells vs key w y)).1 = some (c.start,c.interior) := eq
      have count := CenterScan.simple_witness_size vs all (c.start::c.interior) c.simple
      simp only [List.length_cons] at count
      have di := updateCell_spec vs all key inj Q keys w y (fun i j => fy.unit i (all i) j (all j))
        c.start c.interior count
      let rewrite := replaceCells vs key (updateCell key (cells vs key w y) c.start c.interior)
      have grid := replaceCells_spec vs key (updateCell key (cells vs key w y) c.start c.interior)
        (updateBudget vs.length Q) (fun i _ j _ => (di i j).2)
      have updated : rewrite.1 = cells vs key w (toggle y c.start c.interior) := by
        rw [show rewrite.1 = _ from grid.1]
        simp only [fun i j => (di i j).1]; rfl
      have time : rewrite.2 ≤ gridCost vs.length (updateBudget vs.length Q) := grid.2
      have fy' := (toggle_cycle vs nd all z y (d:ℤ) fy c.start c.interior c.simple c.allowed).1
      obtain ⟨next,nc⟩ := ih _ fy'
      change _ ∧ _ ≤ (k+1)*roundUnit vs.length B Q+1
      simp only [cancellations,hit,cancel,decision]
      change (cancellations vs key k rewrite.1).1=_ ∧ _+rewrite.2+(cancellations vs key k rewrite.1).2+3 ≤ _
      rw [updated]
      refine ⟨next,?_⟩
      rw [Nat.add_mul,one_mul]
      change (concrete vs key (cells vs key w y)).2 + rewrite.2 +
        (cancellations vs key k (cells vs key w (toggle y c.start c.interior))).2+3 ≤
        k*roundUnit vs.length B Q + (passCost vs.length B Q+gridCost vs.length (updateBudget vs.length Q)+4)+1
      omega

abbrev Source (V : Type) := V → V → Word × ℕ

def unsigned (a : Word) : Number := ⟨a,[]⟩

private theorem unsigned_val (a : Word) : val (unsigned a) = RationalBitPreparation.value a := by
  simp [val,unsigned,RationalBitPreparation.value]

private theorem unsigned_width (a : Word) : width (unsigned a) = a.length := by simp [unsigned,width]

def shift (w : Source V) : Source V := fun i j =>
  let t := w i j
  (t.1.drop 1,t.2+1)

private theorem half_word (a : Word) :
    RationalBitPreparation.value (a.drop 1) = RationalBitPreparation.value a/2 := by
  cases a with
  | nil => rfl
  | cons b bs => cases b <;> simp [RationalBitPreparation.value] <;> omega

def reprice (vs : List V) (key : V → Word) (w : Source V) (old : Cells) :=
  replaceCells vs key (fun i j =>
    let previous := readCell old (key i) (key j)
    let coeff := w i j
    ((⟨unsigned coeff.1,previous.1.occupied⟩ : Cell),previous.2+coeff.2+3))

theorem reprice_spec (vs : List V) (all : ∀u,u∈vs) (key : V → Word) (inj : Function.Injective key)
    (Q U : ℕ) (keys : ∀u,(key u).length≤Q) (previous : V → V → Number) (y : V → V → ℤ)
    (w : Source V) (cheap : ∀ i j,(w i j).2≤U) :
    let out := reprice vs key w (cells vs key previous y)
    out.1=cells vs key (fun i j => unsigned (w i j).1) y ∧
    out.2≤gridCost vs.length (readBudget vs.length Q+U+3) := by
  let entry := fun i j =>
    let old := readCell (cells vs key previous y) (key i) (key j)
    ((⟨unsigned (w i j).1,old.1.occupied⟩ : Cell),old.2+(w i j).2+3)
  have old i j := cell_spec vs key inj Q keys previous y i j (all i) (all j)
  have fit (i j) : (entry i j).2 ≤ readBudget vs.length Q+U+3 :=
    Nat.add_le_add_right (Nat.add_le_add (old i j).2 (cheap i j)) 3
  have shape := replaceCells_spec vs key entry _ (fun i _ j _ => fit i j)
  refine ⟨shape.1.trans ?_,shape.2⟩
  simp only [entry,fun i j => (old i j).1]
  rfl

/-- Each shift reads exactly one more bit-cell beyond the original
source. Repricing materializes the entire scale before the cancellations.
Previous scales are never recomputed by a graph-edge lookup. -/
def optimize (vs : List V) (key : V → Word) (d : ℕ) (seed : Cells) : ℕ → Source V → Cells × ℕ
  | 0, w => reprice vs key w seed
  | k+1, w =>
    let prev := optimize vs key d seed k (shift w)
    let priced := reprice vs key w prev.1
    let out := cancellations vs key (vs.length*d) priced.1
    (out.1,prev.2+priced.2+out.2+3)

def scaleUnit (n d B Q U : ℕ) :=
  gridCost n (readBudget n Q+U+3) + n*d*roundUnit n B Q + 5

/-- The nonnegative-integer optimization in the centering stage, including
every bit round and every update, with a polynomial bit-operation bound.
U covers the initial reader plus at most k constant-time tail lookups. -/
theorem optimize_spec [DecidableEq V] (vs : List V) (nd : vs.Nodup) (all : ∀i,i∈vs)
    (key : V → Word) (inj : Function.Injective key) (B Q U : ℕ) (keys : ∀u,(key u).length≤Q)
    (d k : ℕ) (seed : V → V → ℤ) (feasible : Factor vs d seed) (previous : V → V → Number)
    (w : Source V) (bounds : ∀i j,(w i j).1.length≤B ∧ (w i j).2+k≤U)
    (small : ∀i j,RationalBitPreparation.value (w i j).1<2^k) :
    let z := fun i j => RationalBitPreparation.value (w i j).1
    let out := optimize vs key d (cells vs key previous seed) k w
    out.1 = cells vs key (fun i j => unsigned (w i j).1) (CenterAlgorithm.optimizeNat vs all d seed k z) ∧
    out.2 ≤ (k+1)*scaleUnit vs.length d B Q U := by
  induction k generalizing w with
  | zero =>
    have re := reprice_spec vs all key inj Q U keys previous seed w (fun i j => (bounds i j).2)
    refine ⟨re.1,?_⟩
    change _ ≤ (0+1)*scaleUnit vs.length d B Q U
    simp only [Nat.zero_add,one_mul]
    exact re.2.trans (by unfold scaleUnit; omega)
  | succ k ih =>
    let z := fun i j => RationalBitPreparation.value (w i j).1
    let y := CenterAlgorithm.optimizeNat vs all d seed k (fun i j => z i j / 2)
    have half i j : RationalBitPreparation.value ((shift w) i j).1 = z i j / 2 := half_word _
    have short i j : (shift w i j).1.length≤B ∧ (shift w i j).2+k≤U := by
      have ⟨widthW,timeW⟩ := bounds i j
      simp only [shift]
      constructor
      · cases q : (w i j).1 <;> simp [q] at widthW ⊢ <;> omega
      · omega
    have mag i j : z i j/2 < 2^k := by
      have h := small i j; rw [Nat.pow_succ] at h; dsimp [z]; omega
    obtain ⟨prev,cprev⟩ := ih (shift w) short (fun i j => (half i j).trans_lt (mag i j))
    simp only [half] at prev
    have feasiblePrev : Factor vs d y := (CenterAlgorithm.optimizeNat_correct vs nd all d seed feasible k _ mag).1
    let ow := fun i j => unsigned (w i j).1
    have re := reprice_spec vs all key inj Q U keys (fun i j => unsigned (shift w i j).1) y w
      (fun i j => by have h := (bounds i j).2; omega)
    have cans := cancellations_spec vs nd all key inj B Q keys ow
      (fun i j => (unsigned_width _).le.trans (bounds i j).1) y d feasiblePrev (vs.length*d)
    change (optimize vs key d (cells vs key previous seed) k (shift w)).1 =
      cells vs key (fun i j => unsigned (shift w i j).1) y at prev
    simp only [optimize,prev,re.1]
    constructor
    · change (cancellations vs key (vs.length*d) (cells vs key ow y)).1 = _
      rw [cans.1]
      simp only [CenterAlgorithm.optimizeNat,ow,unsigned_val,y,z]
    · have time := cans.2
      have pricing := re.2
      change _ ≤ (k+1+1)*scaleUnit vs.length d B Q U
      rw [Nat.add_mul,one_mul]
      change _+_+(cancellations vs key (vs.length*d) (cells vs key ow y)).2+3 ≤
        (k+1)*scaleUnit vs.length d B Q U +
        (gridCost vs.length (readBudget vs.length Q+U+3)+vs.length*d*roundUnit vs.length B Q+5)
      omega

end CenterBitScaling
#print axioms CenterBitScaling.updateCell_spec
#print axioms CenterBitScaling.replaceCells_spec

#print axioms CenterBitScaling.cancellations_spec

#print axioms CenterBitScaling.optimize_spec
