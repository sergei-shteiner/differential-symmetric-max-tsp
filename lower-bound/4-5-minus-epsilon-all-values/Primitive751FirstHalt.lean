import Primitive751Verified
import PrimitiveFirstPhysical
import OrdinaryRationalSerialization

/-! The 751/1000 approximation, including the first actual halting time
of a fixed interpreter. Its input is the rational instance over four
symbols. Its output is the binary serialization of the certified tour. -/
namespace Primitive751FirstHalt

/-- Starting the observer at zero, its displayed counter is exactly the
number of executed interpreter transitions when the first output is
ready. One polynomial in the input length bounds it for every instance. -/
theorem end_to_end : PrimitiveFirstPhysical.Statement :=
  PrimitiveFirstPhysical.of_costed Primitive751Verified.end_to_end

/-- The canonical row-major serializer works for every symmetric rational
matrix. The very same first halt has polynomial bounds both in the number
of physical input symbols and in the original rational payload. -/
theorem every_instance :
    ∃ p : PrimitiveCostedTour.Code, ∃ A e B d : Nat,
      ∀ {n : Nat} (w : RationalInput.Instance n), (∀ i j, w i j = w j i) →
        let data := OrdinaryRationalSerialization.encode w
        let wire := (PrimitiveInput.packet data).wire []
        let tour := (Differential751Verified.run data).1
        tour.Perm (List.range n) ∧ RationalInput.score w (RationalInput.shortest w).val +
          (751/1000 : ℚ)*(RationalInput.score w (RationalInput.longest w).val -
            RationalInput.score w (RationalInput.shortest w).val) ≤ RationalInput.score w tour ∧
        ∃ t, PrimitiveFirstPhysical.First p (PrimitiveSource.encode wire)
            (PrimitiveSource.encode (PrimitiveOutput.tags (PrimitiveSource.encode tour))) t ∧
          t ≤ A*(wire.length+1)^e ∧ t ≤ B*(OrdinaryRationalExactWork.payload data+1)^d := by
  obtain ⟨p,A,e,verify⟩ := end_to_end
  have poly : Differential751Polynomial.Bounded (fun _ x => A*(30*(x+1)^2+1)^e) := by
    open Differential751Polynomial in
      exact multiply (constant A) (power e (add
        (multiply (constant 30) (power 2 (add secondVar (constant 1)))) (constant 1)))
  obtain ⟨B,d,hp⟩ := poly
  refine ⟨p,A,e,B,d,?_⟩
  intro n w sym
  let data := OrdinaryRationalSerialization.encode w
  have valid := OrdinaryRationalSerialization.valid w
  have packet := PrimitiveInput.packet_work data w valid
  have size := PrimitiveInput.wire_length (PrimitiveInput.packet data) []
  obtain ⟨tour,quality,t,lt,first⟩ := verify data w valid sym
  refine ⟨tour,quality,t,first,lt,?_⟩
  have hw : ((PrimitiveInput.packet data).wire []).length ≤ 30*(OrdinaryRationalExactWork.payload data+1)^2 :=
    (by simpa only [List.length_nil,Nat.add_zero] using size : _ ≤ _).trans packet
  apply lt.trans
  calc A * (((PrimitiveInput.packet data).wire []).length+1)^e
      ≤ A * (30*(OrdinaryRationalExactWork.payload data+1)^2+1)^e := by gcongr
    _ ≤ _ := by simpa only [Nat.zero_add] using hp 0 (OrdinaryRationalExactWork.payload data)

end Primitive751FirstHalt
#print axioms Primitive751FirstHalt.end_to_end
#print axioms Primitive751FirstHalt.every_instance
