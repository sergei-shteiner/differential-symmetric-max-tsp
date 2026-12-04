import PrimitiveHeapEval

/-! Running a fixed expression repeatedly on a concrete linked heap. One
instruction of the outer machine advances one evaluator instruction; the
resulting pointer is reused directly as the next input. -/
namespace PrimitiveHeap
open PrimitiveTree OperationalTrace

inductive Loop where
  | ready (p : Nat) (h : Heap) (size : Nat)
  | work (root : Nat) (s : State)

def loopStep (code : Expr) : Loop → Loop
  | .ready p h size => .work p ⟨.eval code,[],h,size⟩
  | .work _ ⟨.done q,_,h,n⟩ => .ready q h n
  | .work p s => .work p (step [p] s)

private theorem loopOne {h p x} (r : Ref h p x) (code : Expr) (B : Nat)
    (room : h.length+weight code ≤ B) :
    ∃ j q, Extends h j ∧ j.length ≤ h.length+weight code ∧ Ref j q (code.eval [x]) ∧
      Within (loopStep code) (.ready p h h.length) (.ready q j j.length)
        (weight code*(B+4)+3) := by
  obtain ⟨j,q,hj,size,ptr,tr⟩ := evaluates code (Env.cons r Env.nil) [] B room
  have lift := Within.lift (outer:=loopStep code) (Loop.work p)
    (fun s => by rcases s with ⟨ctrl,k,h,n⟩; cases ctrl <;> first | exact Or.inl rfl | exact Or.inr rfl) tr
  let out : State := ⟨.value q,[],j,j.length⟩
  let final : State := ⟨.done q,[],j,j.length⟩
  have halt : loopStep code (.work p out)=.work p final := by cases q <;> rfl
  have ready : loopStep code (.work p final)=.ready q j j.length := rfl
  refine ⟨j,q,hj,size,ptr,?_⟩
  have t := (Within.single (step:=loopStep code) (.ready p h h.length)).seq lift
  exact ((t.seq (Within.one halt)).seq (Within.one ready)).mono (by omega)

theorem loopMany (code : Expr) (k B : Nat) {h p x} (r : Ref h p x)
    (room : h.length+k*weight code ≤ B) :
    ∃ j q, Extends h j ∧ j.length ≤ h.length + k*weight code ∧
      Ref j q ((fun a => code.eval [a])^[k] x) ∧
      Within (loopStep code) (.ready p h h.length) (.ready q j j.length)
        (k*(weight code*(B+4)+3)) := by
  induction k generalizing h p x with
  | zero => exact ⟨h,p,.refl h,by simp,r,by simpa using Within.refl (step:=loopStep code) (.ready p h h.length)⟩
  | succ k ih =>
    rw [Nat.succ_mul] at room
    obtain ⟨j,q,hj,sj,rq,tr⟩ := loopOne r code B (by omega)
    obtain ⟨l,u,jl,sl,ru,tl⟩ := ih rq (by omega)
    refine ⟨l,u,hj.trans jl,by rw [Nat.succ_mul]; omega,?_,?_⟩
    · simpa only [Function.iterate_succ_apply] using ru
    · exact (tr.seq tl).mono (by rw [Nat.succ_mul]; omega)

end PrimitiveHeap
#print axioms PrimitiveHeap.loopMany
