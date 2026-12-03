import OrdinaryConstruction
import OrdinaryTourLift
import OrdinaryCoverDecode

/-! Materialize the relaxed factor as lists of original city edges, in the
format consumed by the ordinary five-colour construction. List enumeration
parameters allow indexed instances to use their existing order. -/
namespace OrdinaryCoverOutput
open OrdinaryCoverDecode OrdinaryCoverCatalogue OrdinaryCoverAssembly OrdinaryCoverGraph OrdinaryCoverGadgets
open OrdinaryTourLift OrdinaryConstruction OrdinaryColors OrdinaryDual PathSplice TourAlgorithm Finset
open scoped BigOperators

variable {n : Nat} {I P : Type} [DecidableEq I] [Fintype I] [DecidableEq P] [Fintype P]

def kiteBag (k : I → Kite) (label : I → Fin 4 → Fin n) (indices : List I) (parts : I → List (Fin 6)) :=
  indices.flatMap (fun i => (parts i).map (kiteEdge (k i) (label i)))

def plainBag (p : Ends (Fin n) P) (plains : List P) (out : Finset (Σ o : Option I, Tags P o)) :=
  (plains.filter (fun a => a ∈ restrict out none)).map (plainEdge p)

/-- Other fields come from the cycle cover, matching, and path colouring.
The three relaxed-cover fields are materialized from original city pairs. -/
def output (p : Ends (Fin n) P) (k : I → Kite) (label : I → Fin 4 → Fin n)
    (indices : List I) (plains : List P) (out : Finset (Σ o : Option I, Tags P o))
    (a b : I → List (Fin 6)) (cover matching : List Edge) (classes : List Forest) : Output :=
  ⟨cover,matching,plainBag p plains out ++ kiteBag k label indices
      (fun i => whole (k i) (restrict out (some i))),
   kiteBag k label indices a,kiteBag k label indices b,classes⟩

private theorem cast_total {T : Type} (f : T → Int) (xs : List T) :
    (total f xs : ℚ) = (xs.map (fun x => (f x : ℚ))).sum := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih => simp [total,ih]

def charge (w : Weights) (e : Edge) : ℚ := w e.1 e.2

private theorem scoreKites (w : Weights) (k : I → Kite) (label : I → Fin 4 → Fin n)
    (indices : List I) (nd : indices.Nodup) (all : indices.toFinset = univ) (parts : I → List (Fin 6)) :
    (edgeWeight w (kiteBag k label indices parts) : ℚ) =
      ∑ i, score (charge w ∘ kiteEdge (k i) (label i)) (parts i) := by
  rw [←all,List.sum_toFinset _ nd]
  simp only [kiteBag,edgeWeight,total_flatMap,total_map,cast_total,score,charge,Function.comp_def]

omit [Fintype I] in
theorem scorePlain (w : Weights) (p : Ends (Fin n) P)
    (plains : List P) (nd : plains.Nodup) (all : plains.toFinset = univ)
    (out : Finset (Σ o : Option I, Tags P o)) :
    (edgeWeight w (plainBag p plains out) : ℚ) =
      ∑ e ∈ restrict out none, (charge w ∘ plainEdge p) e := by
  let chosen := plains.filter (fun a => decide (a ∈ restrict out none))
  have keys : chosen.toFinset = restrict out none := by
    ext x; simp [chosen,all,List.mem_filter,show ∀ x : P, x ∈ plains by
      intro x; simpa using (show x ∈ plains.toFinset by rw [all]; simp)]
  rw [←keys,List.sum_toFinset _ (nd.filter _)]
  simp only [edgeWeight,plainBag,total_map,cast_total,chosen,charge,Function.comp_def]
  rfl

/-- The selected graph objective equals the exact integer expression which
appears in OrdinaryConstruction.Built.decode, on the concrete output bags. -/
theorem decode (w : Weights) (p : Ends (Fin n) P) (k : I → Kite)
    (label : I → Fin 4 → Fin n) (indices : List I) (ni : indices.Nodup) (ai : indices.toFinset=univ)
    (plains : List P) (np : plains.Nodup) (ap : plains.toFinset=univ)
    (out : Finset (Σ o : Option I, Tags P o)) (a b : I → List (Fin 6))
    (partition : ∀ i, (a i ++ b i).Perm (single (k i) (restrict out (some i))))
    (cover matching : List Edge) (classes : List Forest) :
    let o := output p k label indices plains out a b cover matching classes
    (∑ e ∈ out, localPrices (charge w ∘ plainEdge p) k
      (fun i => charge w ∘ kiteEdge (k i) (label i)) e.1 e.2) =
       ((2 * edgeWeight w o.whole + edgeWeight w o.leftHalves + edgeWeight w o.rightHalves : Int) : ℚ) := by
  rw [global_score _ k _ out a b partition]
  dsimp only [output]
  rw [show ∀ (x y : List Edge), edgeWeight w (x++y) = edgeWeight w x + edgeWeight w y from total_append _]
  simp only [Int.cast_add,Int.cast_mul,Int.cast_ofNat,scorePlain w p plains np ap out,
    scoreKites w k label indices ni ai,allWhole]

end OrdinaryCoverOutput

#print axioms OrdinaryCoverOutput.decode
