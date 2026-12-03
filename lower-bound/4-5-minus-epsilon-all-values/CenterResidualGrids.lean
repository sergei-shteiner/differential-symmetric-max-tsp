import CenterRationalProgram

/-! Materialized signed and zero-clipped residuals for the differential
reduction. A separate bounded-cost total reader also handles an index
outside the city range, retaining the potential of its in-range endpoint. -/
namespace CenterResidualGrids
open CenterBitDistances (Number zero val width negate plus plus_spec lessEq lessEq_spec)
open OrdinaryTourBitWork (Matrix read read_bound weights Fits)
open OrdinaryRationalExactWork (Input Represents payload)
open RationalInput (Instance integerEdge denominator)
open FourFifthsSolver (vertices vertex_values extend double residual cappedCenter)
open private entry entry_spec get_default from OrdinaryTourBitWork
open private tabulate tabulate_spec dense dense_val dense_fit get_range from OrdinaryRationalExactWork
open private val_negate width_negate from CenterBitDistances

structure Source where
  doubled : Matrix
  potentials : List Number

/-- All indices have a natural extension: the original doubled table and
potential vector both read zero outside their storage. -/
def raw (s : Source) (i j : Nat) : Number × Nat :=
  let w := read s.doubled i j
  let a := entry zero s.potentials i
  let b := entry zero s.potentials j
  let t := plus w.1 (negate a.1)
  let r := plus t.1 (negate b.1)
  (r.1,w.2+a.2+b.2+t.2+r.2+5)

def clip (r : Number × Nat) : Number × Nat :=
  let test := lessEq zero r.1
  (if test.1 then r.1 else zero,r.2+test.2+2)

def wordBound (n U : Nat) := (2*U+2)+2*n+1
def rawBudget (n B : Nat) := (4*n+5)+2*(2*n+2)+(24*B+4)+(24*(B+1)+4)+5
def clippedBudget (n B : Nat) := rawBudget n B+40*(B+3)+2

private theorem readPot (ps : List Number) (p : Fin n → ℤ)
    (agreement : ps.map val=(vertices n).map p) (i : Nat) (B : Nat)
    (bounded : ∀u∈ps,width u≤B) :
    val (entry zero ps i).1=extend p i ∧ width (entry zero ps i).1≤B ∧
      (entry zero ps i).2≤2*n+2 := by
  have lens : (vertices n).length=n := by simpa using congrArg List.length (vertex_values n)
  have pl : ps.length=n := by simpa [lens] using congrArg List.length agreement
  have ⟨eq,c⟩ := entry_spec zero ps i
  have av : (vertices n).map p=(List.range n).map (extend p) := by
    rw [←vertex_values n,List.map_map]
    apply List.map_congr_left; intro v _
    simp [extend,v.isLt]
  have code := congrArg (fun l : List ℤ => l[i]?.getD 0) (agreement.trans av)
  dsimp only at code
  rw [get_range] at code
  have ex : val (ps[i]?.getD zero) = ((ps.map val)[i]?).getD 0 := by
    simp only [List.getElem?_map]; cases h : ps[i]? <;> simp [val,zero,RationalBitPreparation.value]
  have size := get_default ps i zero
  rw [eq]
  refine ⟨ex.trans (code.trans ?_),?_,by omega⟩
  · by_cases hi : i<n <;> simp [hi,extend]
  · rcases size with h | h
    · rw [h]; exact Nat.zero_le _
    · exact bounded _ h

private theorem raw_spec (s : Source) (p : Fin n → ℤ) (w : Nat → Nat → ℤ)
    (agreement : weights s.doubled=double w) (pots : s.potentials.map val=(vertices n).map p)
    (B : Nat) (fit : Fits s.doubled n B) (bounded : ∀u∈s.potentials,width u≤B) (i j : Nat) :
    val (raw s i j).1=double w i j-extend p i-extend p j ∧
    width (raw s i j).1≤B+2 ∧ (raw s i j).2≤rawBudget n B := by
  let a := entry zero s.potentials i
  let b := entry zero s.potentials j
  let e := read s.doubled i j
  let t := plus e.1 (negate a.1)
  have ⟨ae,aw,ac⟩ := readPot _ p pots i B bounded
  have ⟨be,bw,bc⟩ := readPot _ p pots j B bounded
  have ⟨ew,ec⟩ := read_bound s.doubled fit i j
  have ee : val e.1=double w i j := congrFun (congrFun agreement i) j
  have ⟨te,tw,tc⟩ := plus_spec e.1 (negate a.1) B ew (by rw [width_negate]; exact aw)
  have ⟨re,rw',rc⟩ := plus_spec t.1 (negate b.1) (B+1) tw (by rw [width_negate]; exact bw.trans (by omega))
  change val (plus t.1 (negate b.1)).1=_ ∧ _ ∧ _
  refine ⟨?_,rw',?_⟩
  · change val t.1=_ at te
    rw [re,te,ee,val_negate,val_negate]; change _ = _ at ae be
    change val a.1=_ at ae; change val b.1=_ at be; rw [ae,be]; omega
  · change e.2+a.2+b.2+t.2+(plus t.1 (negate b.1)).2+5≤rawBudget n B
    change e.2≤_ at ec; change a.2≤_ at ac; change b.2≤_ at bc
    change t.2≤_ at tc; unfold rawBudget; omega

private theorem clip_spec (r : Number × Nat) (B C : Nat) (bounded : width r.1≤B) (cost : r.2≤C) :
    val (clip r).1=max 0 (val r.1) ∧ width (clip r).1≤B ∧ (clip r).2≤C+40*(B+1)+2 := by
  have ⟨cmp,cc⟩ := lessEq_spec zero r.1 B (Nat.zero_le _) bounded
  have ze : val zero=0 := rfl
  rw [ze] at cmp
  by_cases ok : 0≤val r.1
  · simp only [clip,cmp.mpr ok,if_true,max_eq_right ok]; exact ⟨True.intro,bounded,by omega⟩
  · have no : (lessEq zero r.1).1≠true := fun e => ok (cmp.mp e)
    simp only [clip,if_neg no,ze,max_eq_left (le_of_not_ge ok)]
    exact ⟨True.intro,Nat.zero_le _,by omega⟩

def source {n : Nat} (data : Input n) (d : Nat) : Source × Nat :=
  let m := OrdinaryRationalExactWork.prepare data
  let p := CenterRationalProgram.run data d
  (⟨m.1,p.1.1⟩,m.2+p.2+2)

def sourceBudget (n d U : Nat) :=
  OrdinaryRationalExactWork.prepareBudget U+CenterRationalProgram.budget n d U+2

/-- A total signed and clipped weight for every natural pair, at a uniform
tariff, after one shared polynomial preprocessing step on the rational input. -/
theorem source_spec {n : Nat} (data : Input n) (w : Instance n) (valid : Represents data w)
    (d : Nat) (degree : d<n) :
    let U := payload data
    let B := wordBound n U
    let z := integerEdge w (denominator w)
    let ref := residual z (cappedCenter n d z)
    let s := source data d
    s.2≤sourceBudget n d U ∧ ∀ i j,
      let r := raw s.1 i j
      let c := clip r
      val r.1=ref i j ∧ width r.1≤B+2 ∧ r.2≤rawBudget n B ∧
      val c.1=TourAlgorithm.clip ref i j ∧ width c.1≤B+2 ∧ c.2≤clippedBudget n B := by
  let U := payload data
  let B := wordBound n U
  let z := integerEdge w (denominator w)
  let s := (source data d).1
  have ⟨ma,mf,mc⟩ := OrdinaryRationalExactWork.prepare_spec data w valid
  have ⟨pa,_,pc⟩ := CenterRationalProgram.run_spec data w valid d degree
  have ⟨chart,entryData,_⟩ := CenterRationalChart.prepare_spec data w valid
  have widthP := CenterBitFull.potential_width n d (2*U+2) degree (CenterRationalChart.source data)
    (fun i j => (entryData i j).2)
  have wp : ∀ u∈s.potentials, width u≤B := by
    change ∀u∈(CenterBitFull.program n d (CenterRationalChart.prepare data).1).1.1, _
    rw [chart]; exact widthP
  have fit : Fits s.doubled n B := by
    refine ⟨mf.1,fun r h => ⟨(mf.2 r h).1,fun u hu => ((mf.2 r h).2 u hu).trans ?_⟩⟩
    unfold B wordBound; omega
  refine ⟨Nat.add_le_add_right (Nat.add_le_add mc pc) 2,?_⟩
  intro i j
  obtain ⟨eq,b,c⟩ := raw_spec s (cappedCenter n d z).potential z ma pa B fit wp i j
  obtain ⟨ce,cb,cc⟩ := clip_spec (raw s i j) (B+2) (rawBudget n B) b c
  rw [eq] at ce
  exact ⟨eq,b,c,ce,cb,cc⟩

def materialize (n : Nat) (f : Nat → Nat → Number × Nat) :=
  tabulate (fun i => tabulate (f i) 0 n) 0 n

def matrixBudget (n C : Nat) := n*(n*(C+5)+6)+1

private theorem grid (n : Nat) (f : Nat → Nat → Number × Nat) (C : Nat) (c : ∀ i j,(f i j).2≤C) :
    (materialize n f).1 = dense n (fun i j => (f i j).1) ∧ (materialize n f).2≤matrixBudget n C := by
  have row i := tabulate_spec (f i) 0 n C (c i)
  have both := tabulate_spec (fun i => tabulate (f i) 0 n) 0 n (n*(C+5)+1) (fun i => (row i).2)
  simpa only [materialize,dense,both.1,(row _).1,←List.range_eq_range',matrixBudget,Nat.add_assoc] using both

structure Grids where
  source : Source
  signed : Matrix
  clipped : Matrix

/-- Both finite matrices are stored eagerly. Keeping the source allows
readers to request the exact signed or clipped extension outside the grid. -/
def program {n : Nat} (data : Input n) (d : Nat) : Grids × Nat :=
  let s := source data d
  let r := materialize n (raw s.1)
  let c := materialize n (fun i j => clip (raw s.1 i j))
  (⟨s.1,r.1,c.1⟩,s.2+r.2+c.2+3)

def budget (n d U : Nat) :=
  let B := wordBound n U
  sourceBudget n d U+matrixBudget n (rawBudget n B)+matrixBudget n (clippedBudget n B)+3

theorem program_spec {n : Nat} (data : Input n) (w : Instance n) (valid : Represents data w)
    (d : Nat) (degree : d<n) :
    let U := payload data
    let B := wordBound n U
    let z := integerEdge w (denominator w)
    let ref := residual z (cappedCenter n d z)
    let run := program data d
    Fits run.1.signed n (B+2) ∧ Fits run.1.clipped n (B+2) ∧
    (∀ i j, weights run.1.signed i j = if i<n ∧ j<n then ref i j else 0) ∧
    (∀ i j, weights run.1.clipped i j = if i<n ∧ j<n then TourAlgorithm.clip ref i j else 0) ∧
    (∀ i j, val (raw run.1.source i j).1=ref i j ∧ (raw run.1.source i j).2≤rawBudget n B ∧
      val (clip (raw run.1.source i j)).1=TourAlgorithm.clip ref i j ∧
      (clip (raw run.1.source i j)).2≤clippedBudget n B) ∧
    run.2≤budget n d U := by
  let U := payload data
  let B := wordBound n U
  let s := source data d
  let r := raw s.1
  let c := fun i j => clip (r i j)
  let z := integerEdge w (denominator w)
  let ref := residual z (cappedCenter n d z)
  have ⟨b,each⟩ := source_spec data w valid d degree
  have ⟨er,br⟩ := grid n r (rawBudget n B) (fun i j => (each i j).2.2.1)
  have ⟨ec,bc⟩ := grid n c (clippedBudget n B) (fun i j => (each i j).2.2.2.2.2)
  change Fits (materialize n r).1 n (B+2) ∧ Fits (materialize n c).1 n (B+2) ∧ _
  refine ⟨er ▸ dense_fit n _ _ (fun i j => (each i j).2.1),
    ec ▸ dense_fit n _ _ (fun i j => (each i j).2.2.2.2.1),?_,?_,?_,?_⟩
  · intro i j
    change weights (materialize n r).1 i j = if i<n ∧ j<n then ref i j else 0
    rw [er,dense_val,(each i j).1]
  · intro i j
    change weights (materialize n c).1 i j = if i<n ∧ j<n then TourAlgorithm.clip ref i j else 0
    rw [ec,dense_val,(each i j).2.2.2.1]
  · intro i j
    exact ⟨(each i j).1,(each i j).2.2.1,(each i j).2.2.2.1,(each i j).2.2.2.2.2⟩
  · change s.2+(materialize n r).2+(materialize n c).2+3≤_
    change s.2≤sourceBudget n d U at b
    change _≤sourceBudget n d U+matrixBudget n (rawBudget n B)+matrixBudget n (clippedBudget n B)+3
    omega

end CenterResidualGrids
#print axioms CenterResidualGrids.source_spec

#print axioms CenterResidualGrids.program_spec
