import CenterRationalChart
import CenterBitFull

/-! Full centering, directly from encoded rational prices to the two outputs
of the signed centering algorithm: vertex potentials and the mass matrix.
The capacity d is fixed by the requested approximation, with d<n on every
large branch. Both steps in the program report their own operation counts. -/
namespace CenterRationalProgram
open OrdinaryRationalExactWork (Input Represents payload)
open RationalInput (Instance integerEdge denominator)
open RationalBitPreparation (signedValue)
open CenterBitDistances (Number val)
open FourFifthsSolver (vertices vertex_mem cappedCenter)

def run {n : Nat} (data : Input n) (d : Nat) : (List Number × List (List Nat)) × Nat :=
  let chart := CenterRationalChart.prepare data
  let c := CenterBitFull.program n d chart.1
  (c.1,chart.2+c.2+2)

def budget (n d U : Nat) := CenterRationalChart.budget U+CenterBitFull.budget n d (2*U+2)+2

theorem run_spec {n : Nat} (data : Input n) (w : Instance n) (valid : Represents data w)
    (d : Nat) (degree : d<n) :
    let vs := vertices n
    let ref := cappedCenter n d (integerEdge w (denominator w))
    let out := run data d
    out.1.1.map val = vs.map ref.potential ∧
      out.1.2.map (List.map (Nat.cast : Nat → Int)) = vs.map (fun i => vs.map (ref.mass i)) ∧
      out.2≤budget n d (payload data) := by
  obtain ⟨eq,price,cc⟩ := CenterRationalChart.prepare_spec data w valid
  let source := CenterRationalChart.source data
  let z := integerEdge w (denominator w)
  have prices : (fun i j => signedValue (source i j))=(fun (i j : Fin n) => z i.val j.val) :=
    funext fun i => funext fun j => (price i j).1
  have ⟨p,m,b⟩ := CenterBitFull.center_spec n d (2*payload data+2) degree source (fun i j => (price i j).2)
  rw [prices] at p m
  dsimp only [run]
  rw [eq]
  exact ⟨p,m,Nat.add_le_add_right (Nat.add_le_add cc b) 2⟩

end CenterRationalProgram
#print axioms CenterRationalProgram.run_spec
