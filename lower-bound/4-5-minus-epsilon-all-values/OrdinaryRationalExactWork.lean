import OrdinaryRoundedTableWork

/-! Exact small branch from an explicitly keyed stream of signed binary
fractions. Project the parallel key/fraction lists, clear denominators once,
and fill a double-scaled matrix. The mathematical rational instance is
used for specification only. Input entries may be in any order. -/
namespace OrdinaryRationalExactWork
open RationalBitPreparation (Word Fraction SignedWord value signedValue inputVolume clearRows volume product)
open RationalInput (Instance integerEdge denominator)
open CenterBitDistances (Number val width zero)
open OrdinaryTourBitWork (Matrix read weights Fits)
open private denVolume volume_append from RationalBitPreparation
open private entry entry_spec from OrdinaryTourBitWork

abbrev Key (n : Nat) := Fin n × Fin n
abbrev Input (n : Nat) := List (Key n × Fraction)

def Represents {n : Nat} (data : Input n) (w : Instance n) :=
  (data.map Prod.fst).Nodup ∧ (data.map Prod.fst).toFinset=Finset.univ ∧
  ∀ c ∈ data, c.2=RationalBitPreparation.encode (w c.1.1 c.1.2)

private def splitInput {n : Nat} : Input n → (List (Key n) × List Fraction) × Nat
  | [] => (([],[]),1)
  | (key,f)::cs =>
    let t := splitInput cs
    ((key::t.1.1,f::t.1.2),t.2+5)

private theorem split_spec {n : Nat} (data : Input n) :
    splitInput data=((data.map Prod.fst,data.map Prod.snd),5*data.length+1) := by
  induction data with
  | nil => simp [splitInput]
  | cons c cs ih => rcases c with ⟨k,v⟩; simp [splitInput,ih,Nat.mul_add,Nat.add_assoc]

/-- Binary shift by one digit doubles each signed product without copying
its tail. The unused sign component is empty. -/
private def doubled (a : SignedWord) : Number :=
  if a.1 then ⟨[],false::a.2⟩ else ⟨false::a.2,[]⟩

private theorem doubled_spec (a : SignedWord) :
    val (doubled a)=2*signedValue a ∧ width (doubled a)=a.2.length+1 := by
  rcases a with ⟨sg,x⟩; cases sg <;>
    simp [doubled,signedValue,CenterBitDistances.val,CenterBitDistances.width,value]

private theorem cleared_width (pre : List Word) (xs : List Fraction) (U : Nat)
    (room : volume pre + inputVolume xs≤U) :
    ∀ a ∈ (clearRows pre xs).1, a.2.length≤2*U+1 := by
  induction xs generalizing pre with
  | nil => simp [clearRows]
  | cons x xs ih =>
    have newRoom : volume (x.den::pre)+inputVolume xs≤U := by simp only [volume,inputVolume] at *; omega
    have piece := denVolume xs
    have part : volume (x.num::(pre++xs.map Fraction.den))≤U := by
      simp only [volume,volume_append,inputVolume] at *; omega
    have head := (RationalBitPreparation.product_spec (x.num::(pre++xs.map Fraction.den))).2.1
    intro a ha
    rcases List.mem_cons.mp ha with rfl|old
    · exact head.trans (by omega)
    · exact ih _ newRoom _ old

private def fetch {n : Nat} (i j : Nat) : List (Key n) → List SignedWord → Number × Nat
  | k::ks,v::vs =>
    let a := OrdinaryRoundedTableWork.unaryEq k.1.val i
    let b := OrdinaryRoundedTableWork.unaryEq k.2.val j
    if a.1 && b.1 then (doubled v,a.2+b.2+6) else
      let tail := fetch i j ks vs
      (tail.1,a.2+b.2+tail.2+5)
  | _,_ => (zero,1)

private theorem fetch_cost {n : Nat} (i j : Nat) (ks : List (Key n)) (vs : List SignedWord) (U : Nat)
    (sz : ∀ a∈vs, a.2.length≤2*U+1) :
    width (fetch i j ks vs).1≤2*U+2 ∧ (fetch i j ks vs).2≤ks.length*(8*n+10)+1 := by
  induction ks generalizing vs with
  | nil => simp [fetch,CenterBitDistances.width,CenterBitDistances.zero]
  | cons k ks ih =>
    cases vs with
    | nil => simp [fetch,CenterBitDistances.width,CenterBitDistances.zero]
    | cons v vs =>
      have old := ih vs (fun z hz => sz z (.tail _ hz))
      have a := (OrdinaryRoundedTableWork.unaryEq_spec k.1.val i).2
      have b := (OrdinaryRoundedTableWork.unaryEq_spec k.2.val j).2
      have h := (doubled_spec v).2
      have sv := sz v (.head _)
      simp only [fetch,List.length_cons]
      rw [Nat.succ_mul ks.length]
      split
      · exact ⟨by change width (doubled v) ≤ _; omega,by have := k.1.isLt; have := k.2.isLt; omega⟩
      · exact ⟨old.1,by have := k.1.isLt; have := k.2.isLt; omega⟩

private theorem fetch_value {n : Nat} (f : Key n → Int) (ks : List (Key n)) (vs : List SignedWord)
    (same : vs.map signedValue=ks.map f) (k : Key n) (mem : k∈ks) :
    val (fetch k.1.val k.2.val ks vs).1=2*f k := by
  induction ks generalizing vs with
  | nil => simp at mem
  | cons a ks ih =>
    cases vs with
    | nil => simp at same
    | cons v vs =>
      obtain ⟨e,tail⟩ := List.cons.inj same
      have cmp : ((OrdinaryRoundedTableWork.unaryEq a.1.val k.1.val).1 &&
          (OrdinaryRoundedTableWork.unaryEq a.2.val k.2.val).1)=true ↔ a=k := by
        simp only [(OrdinaryRoundedTableWork.unaryEq_spec ..).1,Bool.and_eq_true,decide_eq_true_eq]
        exact ⟨fun h => Prod.ext (Fin.ext h.1) (Fin.ext h.2),fun h => h ▸ ⟨rfl,rfl⟩⟩
      by_cases eq : a=k
      · have yes := cmp.mpr eq
        rw [fetch,if_pos yes]
        exact ((doubled_spec v).1.trans (by rw [e,eq]))
      · have no := Bool.eq_false_iff.mpr (fun z => eq (cmp.mp z))
        simpa only [fetch,no,Bool.false_eq_true,if_false] using ih vs tail ((List.mem_cons.mp mem).resolve_left (Ne.symm eq))

/-- Metered construction of all entries of a row, or of all rows in a matrix. -/
private def tabulate {α : Type} (f : Nat → α × Nat) (start : Nat) : Nat → List α × Nat
  | 0 => ([],1)
  | k+1 =>
    let h := f start
    let t := tabulate f (start+1) k
    (h.1::t.1,h.2+t.2+5)

private theorem tabulate_spec {α : Type} (f : Nat → α × Nat) (start k C : Nat) (budget : ∀i,(f i).2≤C) :
    (tabulate f start k).1=(List.range' start k).map (fun i => (f i).1) ∧
      (tabulate f start k).2≤k*(C+5)+1 := by
  induction k generalizing start with
  | zero => simp [tabulate]
  | succ k ih =>
    have t := ih (start+1)
    have h := budget start
    simp only [tabulate,List.range'_succ,List.map_cons,t.1,true_and]
    rw [Nat.succ_mul k]
    omega

private def matrix {n : Nat} (ks : List (Key n)) (vs : List SignedWord) :=
  tabulate (fun i => tabulate (fun j => fetch i j ks vs) 0 n) 0 n

private def dense (n : Nat) (f : Nat → Nat → Number) : Matrix :=
  (List.range n).map (fun i => (List.range n).map (f i))

private theorem matrix_spec {n : Nat} (ks : List (Key n)) (vs : List SignedWord) (U : Nat)
    (sz : ∀ a∈vs, a.2.length≤2*U+1) :
    (matrix ks vs).1=dense n (fun i j => (fetch i j ks vs).1) ∧
    (matrix ks vs).2≤n*(n*(ks.length*(8*n+10)+6)+6)+1 := by
  have row i := tabulate_spec (fun j => fetch i j ks vs) 0 n (ks.length*(8*n+10)+1)
    (fun j => (fetch_cost i j ks vs U sz).2)
  have both := tabulate_spec (fun i => tabulate (fun j => fetch i j ks vs) 0 n) 0 n
    (n*(ks.length*(8*n+10)+6)+1) (fun i => by simpa [Nat.add_assoc] using (row i).2)
  simpa only [matrix,dense,both.1,(row _).1,←List.range_eq_range',Nat.add_assoc] using both


private theorem get_range {α : Type} (f : Nat → α) (n i : Nat) (d : α) :
    (((List.range n).map f)[i]?).getD d = if i<n then f i else d := by
  by_cases h : i<n
  · have l : i<((List.range n).map f).length := by simpa using h
    simp [List.getElem?_eq_getElem l,h]
  · have l : ((List.range n).map f).length≤ i := by simpa using Nat.le_of_not_gt h
    simp [List.getElem?_eq_none l,h]

private theorem dense_val (n : Nat) (f : Nat → Nat → Number) (i j : Nat) :
    weights (dense n f) i j = if i<n ∧ j<n then val (f i j) else 0 := by
  unfold weights OrdinaryTourBitWork.read
  simp only [dense,(entry_spec ..).1,get_range]
  by_cases hi : i<n <;> by_cases hj : j<n <;> simp [hi,hj,get_range,(entry_spec ..).1,CenterBitDistances.zero,
    CenterBitDistances.val,RationalBitPreparation.value]
  have miss : (List.range n)[j]?=none := List.getElem?_eq_none (by simpa using Nat.le_of_not_gt hj)
  simp [miss,RationalBitPreparation.value]

private theorem dense_fit (n B : Nat) (f : Nat → Nat → Number) (h : ∀ i j,width (f i j)≤B) :
    Fits (dense n f) n B := by
  refine ⟨by simp [dense],?_⟩
  intro r hr
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hr
  refine ⟨by simp,?_⟩
  intro z hz
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp hz
  exact h i j

def payload {n : Nat} (data : Input n) := inputVolume (data.map Prod.snd)

private theorem num_cells (xs : List Fraction) : xs.length≤ inputVolume xs := by
  induction xs with
  | nil => simp [inputVolume]
  | cons a xs ih => simp only [List.length_cons,inputVolume]; omega

/-- Input entries are binary sign, numerator and denominator with a pair
of city IDs. They need no sorting or conversion to rational arithmetic. -/
def prepare {n : Nat} (data : Input n) : Matrix × Nat :=
  let v := splitInput data
  let c := clearRows [] v.1.2
  let m := matrix v.1.1 c.1
  (m.1,v.2+c.2+m.2+5)

def prepareBudget (U : Nat) :=
  5*U + U*(80*(U+1)^2)+(U+1)*((U+1)*(U*(8*(U+1)+10)+6)+6)+8

/-- Every natural matrix lookup agrees, including the zero fallback outside
the city range. The price width and the preprocessing work are bounded by
the size of the input payload alone. Explicit key bytes would only increase
the input size. -/
theorem prepare_spec {n : Nat} (data : Input n) (w : Instance n) (valid : Represents data w) :
    let U := payload data
    let m := prepare data
    weights m.1 = FourFifthsSolver.double (integerEdge w (denominator w)) ∧ Fits m.1 n (2*U+2) ∧
      m.2≤prepareBudget U := by
  obtain ⟨distinct,all,repr⟩ := valid
  let ks := data.map Prod.fst
  let coded := data.map Prod.snd
  let U := payload data
  let vals := (clearRows [] coded).1
  let z := integerEdge w (denominator w)
  let f := fun i j => (fetch i j ks vals).1
  have align : coded=ks.map (fun k => RationalBitPreparation.encode (w k.1 k.2)) := by
    unfold coded ks
    rw [List.map_map]
    exact List.map_congr_left repr
  have scaled := (RationalBitPreparation.prepare_matrix w ks distinct all).1
  rw [←align] at scaled
  have widthOk : ∀ a∈vals,a.2.length≤2*U+1 :=
    cleared_width [] coded U (by simp [volume,coded,U,payload])
  obtain ⟨grid,costGrid⟩ := matrix_spec ks vals U widthOk
  have eqmat : (prepare data).1 = dense n f := by simpa only [prepare,split_spec,ks,coded,vals,f] using grid
  have readEq : weights (dense n f) = FourFifthsSolver.double z := by
    funext i j
    rw [dense_val]
    by_cases h : i<n ∧ j<n
    · let k : Key n := (⟨i,h.1⟩,⟨j,h.2⟩)
      have inKeys : k∈ks := List.mem_toFinset.mp (all ▸ Finset.mem_univ _)
      rw [if_pos h]
      exact fetch_value (fun e => z e.1 e.2) ks vals scaled k inKeys
    · by_cases hi : i<n
      · have hj : ¬ j<n := fun hj => h ⟨hi,hj⟩
        simp [FourFifthsSolver.double,z,integerEdge,hi,hj]
      · simp [FourFifthsSolver.double,z,integerEdge,hi]
  have fit := dense_fit n (2*U+2) f (fun i j => (fetch_cost i j ks vals U widthOk).1)
  have size := num_cells coded
  have nslots : ks.length=n*n := by
    rw [←List.toFinset_card_of_nodup distinct,all]
    simp
  have core : ks.length≤U := by simpa [ks,coded,U,payload] using size
  have nl : n≤U+1 := by
    have le : n≤n*n+1 := by cases n with | zero => omega | succ n => nlinarith
    omega
  have clearing := RationalBitPreparation.clearRows_cost [] coded U (by simp [volume,coded,U,payload])
  have scaledCost := Nat.mul_le_mul_right (80*(U+1)^2) core
  have gr : n*(n*(ks.length*(8*n+10)+6)+6) ≤ (U+1)*((U+1)*(U*(8*(U+1)+10)+6)+6) := by
    gcongr
  simp only [eqmat]
  refine ⟨readEq,fit,?_⟩
  unfold prepare
  rw [split_spec]
  change 5*data.length+1+(clearRows [] coded).2+(matrix ks vals).2+5 ≤ prepareBudget U
  have clen : coded.length=ks.length := by simp [coded,ks]
  have dl : data.length=ks.length := by simp [ks]
  rw [clen] at clearing
  unfold prepareBudget
  omega

def exact {n : Nat} (data : Input n) : List Nat × Nat :=
  let m := prepare data
  let t := OrdinaryTourBitWork.small m.1 n
  (t.1,m.2+t.2+3)

def exactBudget (C U : Nat) :=
  prepareBudget U + OrdinaryTourBitWork.catalogBound C + (C^C+1)*
    (OrdinaryTourBitWork.walkCharge C (2*U+2) C+40*(2*U+2+C+1)+2)+3*(C+1)+3

/-- An executable small branch on binary fractions, returning the identical
tour with a polynomial payload bound for each fixed target cutoff C. -/
theorem exact_result {n : Nat} (data : Input n) (w : Instance n) (valid : Represents data w)
    (b : Nat) (oracle : FourFifthsSolver.Ordinary) (small : n<TourAlgorithm.cutoff b) :
    (exact data).1=(DifferentialMaxTSP.solveRational b oracle w).val ∧
      (exact data).2≤exactBudget (TourAlgorithm.cutoff b) (payload data) := by
  obtain ⟨wf,fit,cp⟩ := prepare_spec data w valid
  obtain ⟨same,ct⟩ := OrdinaryTourBitWork.small_spec (prepare data).1 n _ _ small fit
  refine ⟨?_,?_⟩
  · change (OrdinaryTourBitWork.small (prepare data).1 n).1=_
    rw [same,wf]
    simp [DifferentialMaxTSP.solveRational,FourFifthsSolver.solveWithOrdinary,FourFifthsSolver.algorithm,
      TourAlgorithm.solve,small]
  · change (prepare data).2+(OrdinaryTourBitWork.small (prepare data).1 n).2+3≤_
    unfold exactBudget
    omega

end OrdinaryRationalExactWork

#print axioms OrdinaryRationalExactWork.prepare_spec
#print axioms OrdinaryRationalExactWork.exact_result
