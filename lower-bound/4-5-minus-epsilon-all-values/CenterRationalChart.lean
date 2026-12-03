import CenterBitSeed
import CenterBitTranslation
import OrdinaryRationalExactWork

/-! Enter the large-branch centering algorithm directly from a serialized
rational instance. Build its signed, un-doubled cell chart with materialized
binary city names. Denominator clearing is performed once for the matrix. -/
namespace CenterRationalChart
open RationalBitPreparation (SignedWord Word Fraction signedValue clearRows inputVolume volume)
open RationalInput (Instance integerEdge denominator)
open OrdinaryRationalExactWork (Key Input Represents payload)
open CenterBitDistances (Number zero val width)
open CenterBitSeed (key codeBudget)
open CenterBitScaling (mapMeter mapMeter_spec)
open FourFifthsSolver (vertices vertex_values)
open private splitInput split_spec fetch fetch_cost fetch_value doubled doubled_spec cleared_width num_cells
  from OrdinaryRationalExactWork
open private ids ids_spec code code_spec from CenterBitSeed

private def half (a : Number) : SignedWord :=
  match a.pos with
  | [] => (true,a.neg.tail)
  | _::bs => (false,bs)

private theorem half_fetch {n : Nat} (i j : Nat) (ks : List (Key n)) (vs : List SignedWord) :
    let a := (fetch i j ks vs).1
    2*signedValue (half a)=val a ∧ (half a).2.length≤width a := by
  induction ks generalizing vs with
  | nil => simp [fetch,half,zero,signedValue,RationalBitPreparation.value,val,width]
  | cons k ks ih =>
    cases vs with
    | nil => simp [fetch,half,zero,signedValue,RationalBitPreparation.value,val,width]
    | cons v vs =>
      simp only [fetch]
      split
      · obtain ⟨sg,x⟩ := v; cases sg <;>
          simp [doubled,half,signedValue,RationalBitPreparation.value,val,width]
      · exact ih vs

private def raw {n : Nat} (ks : List (Key n)) (a : List SignedWord) (i j : Fin n) :=
  half (fetch i.val j.val ks a).1

private def makeRow {n : Nat} (ks : List (Key n)) (a : List SignedWord) (vs : List (Fin n)) (i : Fin n) :=
  mapMeter (fun j => let z := fetch i.val j.val ks a; let b := code j.val
                     ((b.1,half z.1),b.2+z.2+4)) vs

def prepare {n : Nat} (data : Input n) : CenterBitTranslation.Input × Nat :=
  let s := splitInput data
  let a := clearRows [] s.1.2
  let vs := ids n
  let out := mapMeter (fun i => let row := makeRow s.1.1 a.1 vs.1 i; let k := code i.val
                                 ((k.1,row.1),row.2+k.2+1)) vs.1
  (out.1,s.2+a.2+vs.2+out.2+4)

def source {n : Nat} (data : Input n) : Fin n → Fin n → SignedWord :=
  raw (data.map Prod.fst) (clearRows [] (data.map Prod.snd)).1

def rowBound (n U : Nat) := n*(codeBudget n+U*(8*n+10)+7)+1
def chartBound (n U : Nat) := n*(rowBound n U+codeBudget n+3)+1
def budget (U : Nat) := 5*U+U*(80*(U+1)^2)+3*(U+1)+chartBound (U+1) U+7

theorem prepare_spec {n : Nat} (data : Input n) (w : Instance n) (valid : Represents data w) :
    let U := payload data
    (prepare data).1=CenterBitTranslation.chart (vertices n) key (source data) ∧
    (∀ i j, signedValue (source data i j)=integerEdge w (denominator w) i.val j.val ∧
       (source data i j).2.length≤2*U+2) ∧ (prepare data).2≤budget U := by
  obtain ⟨nd,full,enc⟩ := valid
  let vs := vertices n
  let ks := data.map Prod.fst
  let coded := data.map Prod.snd
  let a := (clearRows [] coded).1
  let U := payload data
  have length' : vs.length=n := by simpa [vs] using congrArg List.length (vertex_values n)
  have room : volume []+inputVolume coded≤U := by simp [U,payload,coded,volume]
  have sz := cleared_width [] coded U room
  have budgetClear := RationalBitPreparation.clearRows_cost [] coded U room
  have sizes : ks.length≤U := by simpa [ks,U,payload,coded] using num_cells coded
  have card : ks.length=n*n := by rw [←List.toFinset_card_of_nodup nd,full]; simp
  have nle : n≤U+1 := by
    have : n≤n*n+1 := by cases n <;> nlinarith
    omega
  have lengthData : data.length≤U := by simpa [ks] using sizes
  have lengthCoded : coded.length≤U := by simpa [coded] using lengthData
  have eqCoded : coded=ks.map (fun k => RationalBitPreparation.encode (w k.1 k.2)) := by
    unfold ks coded; rw [List.map_map]; exact List.map_congr_left enc
  have align := (RationalBitPreparation.prepare_matrix w ks nd full).1
  rw [←eqCoded] at align
  have encCost (i : Fin n) : (code i.val).2≤codeBudget n := by
    refine (code_spec i.val).2.trans ?_; unfold codeBudget; gcongr; exact i.isLt.le
  let item (i j : Fin n) := let z := fetch i.val j.val ks a; let b := code j.val
                            ((b.1,half z.1),b.2+z.2+4)
  have per (i j : Fin n) : (item i j).2≤codeBudget n+U*(8*n+10)+5 := by
    have e := (fetch_cost i.val j.val ks a U sz).2
    have t := encCost j
    have l := Nat.mul_le_mul_right (8*n+10) sizes
    dsimp only [item]; omega
  have rows (i : Fin n) :
      (makeRow ks a vs i).1 = vs.map (fun j => (key j,source data i j)) ∧ (makeRow ks a vs i).2≤rowBound n U := by
    obtain ⟨eq,c⟩ := mapMeter_spec (item i) vs (codeBudget n+U*(8*n+10)+5) (fun j _ => per i j)
    refine ⟨eq.trans ?_,?_⟩
    · apply List.map_congr_left; intro j _
      simp [item,key,(code_spec j.val).1,source,raw,ks,a,coded]
    · rw [length'] at c; exact c
  let outer (i : Fin n) := let row := makeRow ks a vs i; let k := code i.val
                           ((k.1,row.1),row.2+k.2+1)
  have cap (i : Fin n) : (outer i).2≤rowBound n U+codeBudget n+1 := by
    have := (rows i).2; have := encCost i; dsimp only [outer]; omega
  obtain ⟨eq,c⟩ := mapMeter_spec outer vs (rowBound n U+codeBudget n+1) (fun i _ => cap i)
  have table : (mapMeter outer vs).1=CenterBitTranslation.chart vs key (source data) := eq.trans (by
    apply List.map_congr_left; intro i _; simp [outer,key,(code_spec i.val).1,(rows i).1])
  have outCost : (mapMeter outer vs).2≤chartBound n U := by rw [length'] at c; exact c
  have larger : chartBound n U≤chartBound (U+1) U := by unfold chartBound rowBound codeBudget; gcongr
  have clearing : (clearRows [] coded).2≤U*(80*(U+1)^2)+1 :=
    budgetClear.trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ lengthCoded) 1)
  simp only [prepare,split_spec,(ids_spec n).1,(ids_spec n).2]
  change (mapMeter outer vs).1=_ ∧ _ ∧ 5*data.length+1+(clearRows [] coded).2+(3*n+1)+(mapMeter outer vs).2+4≤budget U
  refine ⟨table,?_,by unfold budget; omega⟩
  intro i j
  have inKeys : (i,j)∈ks := List.mem_toFinset.mp (full ▸ Finset.mem_univ _)
  have z := fetch_value (fun e => integerEdge w (denominator w) e.1 e.2) ks a align (i,j) inKeys
  have h := half_fetch i.val j.val ks a
  have b := (fetch_cost i.val j.val ks a U sz).1
  have hv := h.1
  change val (fetch i.val j.val ks a).1=2*integerEdge w (denominator w) i.val j.val at z
  exact ⟨by change signedValue (half (fetch i.val j.val ks a).1)=_; omega,h.2.trans b⟩

end CenterRationalChart
#print axioms CenterRationalChart.prepare_spec
