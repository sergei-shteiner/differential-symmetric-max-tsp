import OrdinaryCoverOutput
import OrdinaryExchangeReach
import OrdinaryTieBreaking
import OrdinaryCircuit

/-! For the symmetric two-square example the troublesome exchange can
only occur at a cycle-cover tie. Two alternative *feasible* relaxed
factors certify that replacing the two uz sides by the two cross links
gives a Hamiltonian tour of weight at least that of the initial cover.
The proof holds for every symmetric integer weight assignment. -/
namespace OrdinarySquareTie
open OrdinaryCoverGadgets OrdinaryCoverGraph OrdinaryCoverAssembly OrdinaryCoverCatalogue
open OrdinaryCoverOutput OrdinaryCoverDecode OrdinaryColors OrdinaryDual OrdinarySquareSwitch
open OrdinaryCoverTour OrdinaryTourLift OrdinaryCircuit TourAlgorithm PathSplice Finset
open scoped BigOperators

abbrev Plain := Fin 4 × Fin 4
def loc (i : Bool) (x : Fin 4) : Fin 8 := ⟨x.val + (if i then 4 else 0),by cases i <;> simp <;> omega⟩
def plain : Ends (Fin 8) Plain := ⟨fun a => loc false a.1,fun a => loc true a.2⟩
def shapes (_ : Bool) := Kite.square
abbrev E := (o : Option Bool) × Tags Plain o
def network := OrdinaryCoverAssembly.graph (components plain shapes loc)
def need := demand (V := Fin 8) (requirements shapes)
def tags (w : Weights) := localPrices (charge w ∘ plainEdge plain) shapes
  (fun i => charge w ∘ kiteEdge .square (loc i))

private def flags (o m a h : Nat) : State :=
  ⟨Nat.testBit o,Nat.testBit m,Nat.testBit a,Nat.testBit h⟩

inductive Variant | original | first | second deriving DecidableEq
open Variant

def localState (which : Variant) (i : Bool) : State := match which,i with
  | original,_ | first,false => flags 2578 8 1325 12
  | first,true => flags 1616 1 2476 6
  | second,false => flags 2770 0 1325 12
  | second,true => flags 2643 0 1452 12

def externalSet (which : Variant) : Finset Plain :=
  if which=second then {(1,0),(0,1)} else {(1,0),(3,0),(0,1),(0,3)}

def factor (which : Variant) : Finset E :=
  select (localSets (externalSet which) (fun i : Bool => pick .square (localState which i)))

set_option maxRecDepth 15000 in
set_option maxHeartbeats 5500000 in
theorem feasible (which : Variant) : Feasible network need (factor which) := by
  apply (feasible_iff ..).2
  cases which <;> decide

private def allPlain : List Plain :=
  ([0,1,2,3] : List (Fin 4)).flatMap (fun i => ([0,1,2,3] : List (Fin 4)).map (i,·))

/-- The factor used in the tie certificate has exactly the named port
selection and external city pairs of the Section 9 test. -/
theorem written_factor :
    (∀ i : Bool, pick .square (localState original i) = pick .square OrdinaryExchangeReach.state) ∧
    ((allPlain.filter (fun a => a ∈ externalSet original)).map (plainEdge plain)).Perm outside := by decide

private def singleBag (which : Variant) (i : Bool) := single .square (pick .square (localState which i))
private def out (which : Variant) := output plain shapes loc [false,true] allPlain (factor which)
  (singleBag which) (fun _ => []) [] [] []

def doubled (which : Variant) : List Edge :=
  (out which).whole ++ (out which).whole ++ (out which).leftHalves

private theorem score_eq (w : Weights) (which : Variant) :
    (∑ e ∈ factor which, tags w e.1 e.2) = (edgeWeight w (doubled which) : ℚ) := by
  have part (i : Bool) : (singleBag which i ++ []).Perm (single .square (restrict (factor which) (some i))) := by
    simp [singleBag,factor,restrict_select,localSets]
  have h := OrdinaryCoverOutput.decode w plain shapes loc [false,true] (by decide) (by decide)
    allPlain (by decide) (by decide) (factor which) (singleBag which) (fun _ => []) part [] [] []
  have nil : (out which).rightHalves = [] := by rfl
  change (∑ e ∈ factor which, tags w e.1 e.2) = ((2*edgeWeight w (out which).whole + edgeWeight w (out which).leftHalves +
    edgeWeight w (out which).rightHalves : Int) : ℚ) at h
  have app (a b : List Edge) : edgeWeight w (a++b) = edgeWeight w a + edgeWeight w b := total_append _ a b
  rw [h,nil,doubled,app,app]
  simp only [edgeWeight,total]
  push_cast
  ring

def bypass : List Nat := [0,1,2,3,4,5,6,7]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 6400000 in
/-- The two cover swaps and the two changes of half-edge factors cancel
edge by edge before any prices are supplied. -/
theorem identity : (cycleEdges bypass ++ cycleEdges bypass ++ doubled first ++ doubled second).Perm
    (rims ++ rims ++ doubled original ++ doubled original) := by decide

/-- Comparing just these two feasible alternatives certifies the bypass. -/
theorem bypass_from_alternatives (w : Weights) (sym : ∀ i j, w i j = w j i)
    (best : ∀ q : Variant,
      ∑ e ∈ factor q, tags w e.1 e.2 ≤ ∑ e ∈ factor original, tags w e.1 e.2) :
    edgeWeight w rims ≤ cycleCost w bypass := by
  have compare (q : Variant) : edgeWeight w (doubled q) ≤ edgeWeight w (doubled original) := by
    have le := best q
    rw [score_eq,score_eq] at le
    exact_mod_cast le
  have app (a b : List Edge) : edgeWeight w (a++b) = edgeWeight w a + edgeWeight w b := total_append _ a b
  have bag := total_perm (fun e : Edge => w e.1 e.2) identity
  change edgeWeight w _ = edgeWeight w _ at bag
  simp only [app] at bag
  have score : edgeWeight w (cycleEdges bypass) = cycleCost w bypass := by
    exact (show ∀ l : List Edge, edgeWeight w l = (l.map (fun e => w e.1 e.2)).sum by
      intro l; induction l with | nil => rfl | cons e l ih => exact congrArg (w e.1 e.2 + ·) ih)
      _ |>.trans (circuit_cost w sym bypass)
  rw [score] at bag
  have one := compare first
  have two := compare second
  omega

/-- Optimality of the specific relaxed cover forces this bypass tour
to pay for the original two-square cover, for any signed prices. -/
theorem bypass_pays (w : Weights) (sym : ∀ i j, w i j = w j i)
    (best : ∀ X, Feasible network need X →
      ∑ e ∈ X, tags w e.1 e.2 ≤ ∑ e ∈ factor original, tags w e.1 e.2) :
    edgeWeight w rims ≤ cycleCost w bypass :=
  bypass_from_alternatives w sym (fun q => best _ (feasible q))

/-- If the starting cover also maximizes cycle-cover weight, the bypass
is an exact maximum tour. Its city list is independent of the prices. -/
theorem exact_bypass (w : Weights) (sym : ∀ i j, w i j = w j i)
    (best : ∀ X, Feasible network need X →
      ∑ e ∈ X, tags w e.1 e.2 ≤ ∑ e ∈ factor original, tags w e.1 e.2)
    (cover_max : ∀ c : List (List Nat), c.flatten.Perm (List.range 8) →
      (∀ s ∈ c, 3 ≤ s.length) → edgeWeight w (c.flatMap circuit) ≤ edgeWeight w rims) :
    bypass.Perm (List.range 8) ∧ edgeWeight w rims = cycleCost w bypass ∧
      ∀ t : Tour (List.range 8), cycleCost w t.val ≤ cycleCost w bypass := by
  have valid : bypass.Perm (List.range 8) := by decide
  have upper := cover_bound w sym (List.range 8) (by decide) rims cover_max
  have pay := bypass_pays w sym best
  have sub := exact_max w (List.range 8) ⟨bypass,valid⟩
  exact ⟨valid,le_antisymm pay (sub.trans upper), fun t => (exact_max w _ t).trans (upper.trans pay)⟩

private def vector (xs : List Edge) (i : Fin 64) := xs.count (i.val/8,i.val%8)

private theorem bag_score (w : Weights) (xs : List Edge) (inside : ∀ e ∈ xs, e.1<8 ∧ e.2<8) :
    OrdinaryTieBreaking.score (OrdinaryTieBreaking.readCity 8 w) (vector xs) = edgeWeight w xs := by
  induction xs with
  | nil => simp [OrdinaryTieBreaking.score,vector,edgeWeight,total]
  | cons a xs ih =>
    obtain ⟨ha,hb⟩ := inside a (by simp)
    let id : Fin 64 := ⟨8*a.1+a.2,by omega⟩
    have same (x : Fin 64) : (x.val/8,x.val%8)=a ↔ x=id := by
      obtain ⟨u,v⟩ := a
      change (x.val/8,x.val%8)=(u,v) ↔ x = (⟨8*u+v,_⟩ : Fin 64)
      simp only [Prod.mk.injEq,Fin.ext_iff]
      dsimp at ha hb
      omega
    have split (x : Fin 64) : (vector (a::xs) x : Int) = (vector xs x : Int) + (if x=id then 1 else 0) := by
      have rev : a=(x.val/8,x.val%8) ↔ x=id := eq_comm.trans (same x)
      simp [vector,List.count_cons,beq_iff_eq,rev,same]
    have read : OrdinaryTieBreaking.readCity 8 w id = w a.1 a.2 := by
      unfold OrdinaryTieBreaking.readCity
      congr 1 <;> dsimp only [id] <;> omega
    have contrib := ih (fun e he => inside e (List.mem_cons_of_mem _ he))
    unfold OrdinaryTieBreaking.score at *
    simp only [split,mul_add,mul_ite,mul_one,mul_zero,Finset.sum_add_distrib,Finset.sum_ite_eq',
      Finset.mem_univ,if_true,read,contrib]
    exact add_comm ..

/-- The two equal covers differ as original edge vectors. A separated
eight-city query therefore excludes the offending pair of optima. -/
theorem excluded_on_separated (w : Weights) (sym : ∀ i j, w i j = w j i)
    (sep : OrdinaryTieBreaking.Separated 8 w)
    (best : ∀ X, Feasible network need X →
      ∑ e ∈ X, tags w e.1 e.2 ≤ ∑ e ∈ factor original, tags w e.1 e.2)
    (cover_max : ∀ c : List (List Nat), c.flatten.Perm (List.range 8) →
      (∀ s ∈ c, 3 ≤ s.length) → edgeWeight w (c.flatMap circuit) ≤ edgeWeight w rims) : False := by
  have eq := (exact_bypass w sym best cover_max).2.1
  have bag : edgeWeight w (cycleEdges bypass) = cycleCost w bypass := by
    change edgeWeight w (cycleEdges bypass) = _
    have ht (l : List Edge) : edgeWeight w l = (l.map (fun e => w e.1 e.2)).sum := by
      induction l with | nil => rfl | cons e l ih => exact congrArg (w e.1 e.2 + ·) ih
    exact (ht _).trans (circuit_cost w sym bypass)
  have byCost : OrdinaryTieBreaking.score (OrdinaryTieBreaking.readCity 8 w) (vector rims) =
      OrdinaryTieBreaking.score (OrdinaryTieBreaking.readCity 8 w) (vector (cycleEdges bypass)) := by
    rw [bag_score w rims (by decide),bag_score w (cycleEdges bypass) (by decide),bag]
    exact eq
  have vectors := sep (vector rims) (vector (cycleEdges bypass))
    (by unfold OrdinaryTieBreaking.bounded; decide) (by unfold OrdinaryTieBreaking.bounded; decide)
    (by unfold OrdinaryTieBreaking.Canonical; decide) (by unfold OrdinaryTieBreaking.Canonical; decide) byCost
  have diff : vector rims 3 ≠ vector (cycleEdges bypass) 3 := by decide
  exact diff (congrFun vectors 3)

def unitWeight : Weights := fun _ _ => 1

private def cityInc : Fin 8 ⊕ (Σ i : Option Bool, Aux i) → Nat
  | .inl _ => 1
  | .inr _ => 0

private def dualPrice (v : Fin 8 ⊕ (Σ i : Option Bool, Aux i)) : ℚ := cityInc v

private def rawCost : E → Nat
  | ⟨none,_⟩ => 2
  | ⟨some _,t⟩ => ∑ j : Fin 6, (weightedPorts .square j).count t.val

private theorem unit_tag (e : E) : tags unitWeight e.1 e.2 = (rawCost e : ℚ) := by
  obtain ⟨o,t⟩ := e
  cases o with
  | none => change 2*(1:ℚ) = 2; norm_num
  | some i =>
    change (∑ j : Fin 6, (((weightedPorts .square j).count t.val : Nat) : ℚ)*1) = _
    simp [rawCost]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 20000 in
/-- All three optimization inputs of the exhibited written branch really
attain their maxima on the same unit-weight matrix. -/
theorem unit_optima :
    (∀ X, Feasible network need X →
      ∑ e ∈ X, tags unitWeight e.1 e.2 ≤ ∑ e ∈ factor original, tags unitWeight e.1 e.2) ∧
    (∀ c : List (List Nat), c.flatten.Perm (List.range 8) →
      (∀ s ∈ c, 3 ≤ s.length) → edgeWeight unitWeight (c.flatMap circuit) ≤ edgeWeight unitWeight rims) ∧
    (∀ b : List Edge, (endpoints b).Perm (List.range 8) → edgeWeight unitWeight b ≤ edgeWeight unitWeight matching) := by
  have one (xs : List Edge) : edgeWeight unitWeight xs = (xs.length : Int) := unit_weight xs
  constructor
  · intro X good
    let blossom : Empty → OrdinaryDual.Blossom network := Empty.elim
    have upper (e : E) : tags unitWeight e.1 e.2 ≤ dualPrice (network.left e) + dualPrice (network.right e) := by
      have count : ∀ e : E, rawCost e ≤ cityInc (network.left e) + cityInc (network.right e) := by decide
      rw [unit_tag]
      unfold dualPrice
      exact_mod_cast count e
    have h := OrdinaryDual.upper_bound network need (fun e => tags unitWeight e.1 e.2) dualPrice
      (fun _ => 0) blossom (fun _ => 0) (fun _ => le_rfl) (fun _ => le_rfl)
      (fun e => by simpa using upper e) X good
    simp only [Finset.sum_const_zero,zero_mul,add_zero] at h
    apply h.trans
    have card : (doubled original).length = 16 := by decide
    rw [score_eq,one,card,Fintype.sum_sum_type]
    norm_num [dualPrice,cityInc,need,demand]

  · constructor
    · intro c perm _
      simp only [one,cover_length,perm.length_eq,List.length_range]
      decide
    · intro b perm
      have l := (endpoints_length b).symm.trans (perm.length_eq.trans (List.length_range 8))
      rw [one,one]
      change (b.length : Int) ≤ 4
      omega

end OrdinarySquareTie
#print axioms OrdinarySquareTie.feasible
#print axioms OrdinarySquareTie.identity
#print axioms OrdinarySquareTie.bypass_pays
#print axioms OrdinarySquareTie.exact_bypass
#print axioms OrdinarySquareTie.excluded_on_separated

#print axioms OrdinarySquareTie.written_factor
#print axioms OrdinarySquareTie.unit_optima

#print axioms OrdinarySquareTie.bypass_from_alternatives
