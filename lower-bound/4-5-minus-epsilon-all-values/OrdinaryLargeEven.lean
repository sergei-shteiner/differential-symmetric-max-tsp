import OrdinaryLargeFactorWork
import OrdinaryCircuitBitWork
import OrdinaryExteriorBitWork
import OrdinaryInternalRouteWork
import OrdinaryLargeParity
import OrdinaryTemplateSetup

/-! A complete even tour from a finite matrix. All three factors are computed
as sorted edge lists. Feasibility witnesses below only justify the order,
sizes and incidences of the lists and are erased from the program. -/
namespace OrdinaryLargeEven
open TourAlgorithm PathSplice OrdinaryTourBitWork
open OrdinaryFactor OrdinaryInitialOptimization OrdinaryInitialPipeline OrdinaryColors OrdinaryTwoColors
open OrdinaryTransferMatchings (rows masked outside)
open OrdinaryFallbackStreamed (backend)
open OrdinaryFallbackLocal (radius)
open private selectTour from OrdinaryTransferFallback
open private rows_fit bag_size from OrdinaryFactorCompletionWork
open private decoded_valid from OrdinaryFactorCompletion
set_option maxHeartbeats 1500000
attribute [local irreducible] OrdinaryTransferTours.raw OrdinaryTransferInternal.candidateAt
  OrdinaryExteriorBitWork.raw OrdinaryLargeFactorWork.factor OrdinaryInternalRouteWork.internalTour
  OrdinaryFallbackStreamed.backend

private theorem labels {n : Nat} (x : Finset (EdgeId n)) :
    OrdinaryCircuitBitWork.Bounded n (edgeList x) := by
  intro e he
  have v := decoded_valid x he
  exact ⟨(v.1.trans v.2).le,v.2.le⟩

private theorem matchingSize {n : Nat} (c : First n 1) : (edgeList (chosen c)).length≤n := by
  have s := (projected_matching c).length_eq.trans (List.length_range n)
  rw [endpoints_length] at s
  omega

private theorem internalPerm (w : Weights) (rs : List (List Nat)) :
    (OrdinaryTransferInternal.candidateAt 100 w rs).Perm rs.flatten := by
  have one (r : List Nat) : (OrdinaryTransferInternal.routeAt 100 w r).Perm r := by
    unfold OrdinaryTransferInternal.routeAt
    split
    · exact (OrdinaryBlockPaths.localBest w r).property
    · rename_i h
      exact (OrdinaryKiteFree.choose_spec w r (by rintro rfl; simp at h)).1
  have all (ss : List (List Nat)) : (ss.flatMap (OrdinaryTransferInternal.routeAt 100 w)).Perm ss.flatten := by
    induction ss with
    | nil => exact .nil
    | cons r rs ih => exact (one r).append ih
  cases rs with
  | nil => simp [OrdinaryTransferInternal.candidateAt]
  | cons r rs =>
    cases rs with
    | nil => simp [OrdinaryTransferInternal.candidateAt]
    | cons s rs => simpa only [OrdinaryTransferInternal.candidateAt] using all (r::s::rs)

private def assemble (lib : List OrdinaryInternalRouteWork.Patterns) (n : Nat) (m : Matrix)
    (rs : List (List Nat)) (mat ext : List Edge) :=
  let f := OrdinaryInternalRouteWork.internalTour 100 lib m rs
  let s := OrdinaryExteriorBitWork.raw m rs mat ext
  let choice := OrdinaryForestFinishWork.choose m f.1 s.1
  let t := OrdinaryFiniteMatrix.check n choice.1
  (t.1,f.2+s.2+choice.2+t.2+5)

private def assembleBudget (n B : Nat) :=
  4+n*(OrdinaryInternalRouteWork.rowBound 100 n B+2*n+4)+OrdinaryExteriorBitWork.budget n B+
    2*(walkCharge n B n+40*(B+n+1)+2)+OrdinaryFiniteMatrix.checkBudget n+5

private theorem assemble_spec {n B : Nat} (m : Matrix) (fit : Fits m n B) (c : First n 2) (u v : First n 1)
    (sym : ∀ i j,weights m i j=weights m j i) (nn : ∀i j,0≤weights m i j) :
    let rs := rows c
    let mat := edgeList (chosen u)
    let ext := outside rs (edgeList (chosen v))
    let out := assemble (OrdinaryInternalRouteWork.patterns 100) n m rs mat ext
    out.1.val=OrdinaryTransferFallback.fromEdges 100 (weights m) rs mat ext ∧ out.2≤assembleBudget n B := by
  let rs := rows c
  let mat := edgeList (chosen u)
  let ext := outside rs (edgeList (chosen v))
  let w := weights m
  have span := OrdinaryTransferMatchings.rows_perm c
  have len : rs.flatten.length=n := span.length_eq.trans (List.length_range n)
  obtain ⟨simple,long⟩ := OrdinaryTransferMatchings.rows_shape c
  have ⟨cnt,row⟩ := rows_fit rs long
  have small : rs.length≤n := cnt.trans len.le
  let f := OrdinaryInternalRouteWork.internalTour 100 (OrdinaryInternalRouteWork.patterns 100) m rs
  let s := OrdinaryExteriorBitWork.raw m rs mat ext
  have ⟨fe,fc⟩ := OrdinaryInternalRouteWork.internal_spec 100 (by decide) m fit rs
    (fun r hr => (row r hr).trans len.le)
  change f.1=_ at fe; change f.2≤_ at fc
  have fp : f.1.Perm (List.range n) := fe ▸ (internalPerm w rs).trans span
  have mf : (cities (matchForest mat)).length≤n := by
    rw [match_vertices]; exact ((projected_matching u).length_eq.trans (List.length_range n)).le
  have lext : ext.length≤n := (List.length_filter_le ..).trans (matchingSize v)
  have ee : ∀e∈ext,e.1≤n ∧ e.2≤n := fun e he => labels (chosen v) e (List.mem_filter.mp he).1
  have lrs : ∀ a∈rs.flatten,a≤n := fun a ha => (List.mem_range.mp (span.mem_iff.mp ha)).le
  have avail (a : Nat) (ha : a∈rs.flatten) : available (matchForest mat) a := by
    obtain ⟨e,he,tip⟩ := List.mem_flatMap.mp ((projected_matching u).mem_iff.mpr (span.mem_iff.mp ha))
    exact ⟨.chain e.1 [] e.2,List.mem_map.mpr ⟨e,he,rfl⟩,by simpa [endpoint,Path.first,Path.last] using tip⟩
  have ⟨se,sc,sl⟩ := OrdinaryExteriorBitWork.raw_spec m fit rs mat ext small len.le lrs mf lext ee simple long avail
  change s.1=_ at se; change s.2≤_ at sc; change s.1.length≤n at sl
  have sp : s.1.Perm (List.range n) := se ▸ (OrdinaryTransferTours.bound w c u v sym nn).1
  let win := OrdinaryForestFinishWork.choose m f.1 s.1
  have ⟨we,wc⟩ := OrdinaryForestFinishWork.choose_spec m n B fit f.1 s.1
    (fp.length_eq.trans (List.length_range n)).le sl
  change win.1=_ at we; change win.2≤_ at wc
  have wp : win.1.Perm (List.range n) := by
    rw [we]; unfold selectTour; split <;> assumption
  obtain ⟨te,tc⟩ := OrdinaryFiniteMatrix.check_spec n win.1 wp
  have up := Nat.mul_le_mul_right (OrdinaryInternalRouteWork.rowBound 100 n B+2*n+4) small
  change (OrdinaryFiniteMatrix.check n win.1).1.val=_ ∧
    f.2+s.2+win.2+(OrdinaryFiniteMatrix.check n win.1).2+5≤_
  refine ⟨te.trans (we.trans ?_),by unfold assembleBudget; omega⟩
  rw [fe,se]; rfl

/-- An opaque value keeps kernel conversion from normalizing a closed table
of 99! entries. The compiled definition performs the metered preparation. -/
private opaque fixedLibrary (K : Nat) : {t : List OrdinaryInternalRouteWork.Patterns × Nat //
    t.1=OrdinaryInternalRouteWork.patterns K ∧ t.2=OrdinaryTemplateSetup.cost K} :=
  ⟨OrdinaryTemplateSetup.prepare K,OrdinaryTemplateSetup.prepare_eq K,rfl⟩

-- Keep the factorial template table inside the large branch in native code.
set_option compiler.extract_closed false in
def finish (n : Nat) (m : Matrix) (rs : List (List Nat)) (mat ext : List Edge) :=
  let lib := (fixedLibrary 100).val
  let out := assemble lib.1 n m rs mat ext
  (out.1,lib.2+out.2)

-- The budget alone also evaluates the same table. Defer that work until called.
set_option compiler.extract_closed false in
def finishBudget (n B : Nat) := OrdinaryTemplateSetup.cost 100+assembleBudget n B

private theorem finish_spec {n B : Nat} (m : Matrix) (fit : Fits m n B) (c : First n 2) (u v : First n 1)
    (sym : ∀ i j,weights m i j=weights m j i) (nn : ∀i j,0≤weights m i j) :
    let rs := rows c
    let mat := edgeList (chosen u)
    let ext := outside rs (edgeList (chosen v))
    let out := finish n m rs mat ext
    out.1.val=OrdinaryTransferFallback.fromEdges 100 (weights m) rs mat ext ∧ out.2≤finishBudget n B := by
  obtain ⟨eq,b⟩ := assemble_spec m fit c u v sym nn
  dsimp only [finish,finishBudget]
  rw [(fixedLibrary 100).property.1,(fixedLibrary 100).property.2]
  exact ⟨eq,Nat.add_le_add_left b _⟩

def program (n : Nat) (m : Matrix) : Tour (List.range n) × Nat :=
  let c := OrdinaryLargeFactorWork.factor n 2 m
  let rs := OrdinaryCircuitBitWork.circuitsBits c.1
  let a := OrdinaryLargeFactorWork.factor n 1 m
  let g := OrdinaryFiniteMatrix.mask m n rs.1
  let b := OrdinaryLargeFactorWork.factor n 1 g.1
  let ext := OrdinaryMaskBitWork.keepOutside rs.1 b.1
  let out := finish n m rs.1 a.1 ext.1
  (out.1,c.2+rs.2+a.2+g.2+b.2+ext.2+out.2+8)

def budget (n B : Nat) :=
  3*OrdinaryLargeFactorWork.budget n B+OrdinaryCircuitBitWork.budget n (n^2)+
    OrdinaryFiniteMatrix.maskBudget n+1+n*(OrdinaryMaskBitWork.testBudget n n n+3)+finishBudget n B+8

theorem correct : OrdinaryLargeParity.EvenCorrect program budget := by
  intro n large parity m B fit sym nn
  have sz : 3≤n := by change 1000000≤n at large; omega
  let w := weights m
  have ap := OrdinaryFallbackStreamed.approximate
  obtain ⟨c,hc⟩ := (feasible_iff ..).mp (ap n 2 w sz parity (Or.inr rfl) sym nn).1
  obtain ⟨u,hu⟩ := (feasible_iff ..).mp (ap n 1 w sz parity (Or.inl rfl) sym nn).1
  let rs := rows c
  let z := masked rs w
  have zs := OrdinaryTransferMatchings.masked_sym rs w sym
  have zn := OrdinaryTransferMatchings.masked_nonnegative rs w nn
  obtain ⟨v,hv⟩ := (feasible_iff ..).mp (ap n 1 z sz parity (Or.inl rfl) zs zn).1
  have span := OrdinaryTransferMatchings.rows_perm c
  have len : rs.flatten.length=n := span.length_eq.trans (List.length_range n)
  have cnt := (rows_fit rs (OrdinaryTransferMatchings.rows_shape c).2).1.trans len.le
  obtain ⟨ec,cc⟩ := OrdinaryLargeFactorWork.factor_spec n 2 B large (Or.inr rfl) m fit
  obtain ⟨em,cm⟩ := OrdinaryLargeFactorWork.factor_spec n 1 B large (Or.inl rfl) m fit
  rw [←hc] at ec; rw [←hu] at em
  have spanCode : circuits (edgeList (chosen c))=rs := (cyclesOf_labels c).symm
  obtain ⟨er,cr⟩ := OrdinaryCircuitBitWork.circuits_spec (edgeList (chosen c)) n (n^2)
    (labels _) (bag_size _)
  rw [spanCode] at er
  obtain ⟨eg,fg,cg⟩ := OrdinaryFiniteMatrix.mask_spec m fit rs cnt len.le
  obtain ⟨ex,cx⟩ := OrdinaryLargeFactorWork.factor_spec n 1 B large (Or.inl rfl) _ fg
  change weights (OrdinaryFiniteMatrix.mask m n rs).1=z at eg
  rw [eg,←hv] at ex
  obtain ⟨eo,co⟩ := OrdinaryMaskBitWork.outside_spec rs (edgeList (chosen v)) n n n cnt len.le (labels _)
  have co' := co.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ (matchingSize v)) 1)
  have ⟨ans,last⟩ := finish_spec m fit c u v sym nn
  change (finish n m rs (edgeList (chosen u)) (outside rs (edgeList (chosen v)))).2≤finishBudget n B at last
  have computed : OrdinaryTransferFallback.compute 100 backend n w =
      OrdinaryTransferFallback.fromEdges 100 w rs (edgeList (chosen u)) (outside rs (edgeList (chosen v))) := by
    rw [OrdinaryTransferFallback.compute,←hc,spanCode,←hu,←hv]
  have spanAns := (finish n m rs (edgeList (chosen u)) (outside rs (edgeList (chosen v)))).1.property
  have ok : (OrdinaryTransferFallback.compute 100 backend n w).isPerm (List.range n) := by
    rw [computed,←ans]; exact List.isPerm_iff.mpr spanAns
  have guard := computed ▸ ok
  constructor
  · apply Subtype.ext
    simp only [program,ec,em,er,ex,eo,ans,OrdinaryFiniteOracle.even,List.length_range,
      OrdinaryFiniteMatrix.normal_matrix m fit,OrdinaryTransferFallback.evenSolver,dif_pos ok,computed,dif_pos guard]
  · simp only [program,ec,er,em,ex,eo]
    unfold budget
    omega

end OrdinaryLargeEven
#print axioms OrdinaryLargeEven.correct
