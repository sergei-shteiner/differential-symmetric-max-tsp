import PrimitiveHeapLoop

/-! A fixed interpreter with a stopping test. The test returns nil to
continue, or a cell whose left child is the output. The driver receives
only its input pointer and heap; it never receives a step bound. -/
namespace PrimitiveMachine
open PrimitiveTree PrimitiveHeap OperationalTrace

structure Program where
  stop : Expr
  advance : Expr

inductive Phase where | check | advance | output
inductive Machine where
  | ready (p : Nat) (h : Heap) (n : Nat)
  | eval (phase : Phase) (root : Nat) (s : PrimitiveHeap.State)
  | halt (p : Nat) (h : Heap) (n : Nat)

private def beginEval (phase : Phase) (e : Expr) (p : Nat) (h : Heap) (n : Nat) : Machine :=
  .eval phase p ⟨.eval e,[],h,n⟩

def step (prog : Program) : Machine → Machine
  | .ready p h n => beginEval .check prog.stop p h n
  | .eval .check p ⟨.done 0,_,h,n⟩ => beginEval .advance prog.advance p h n
  | .eval .check _ ⟨.done (q+1),_,h,n⟩ => beginEval .output (.left (.var 0)) (q+1) h n
  | .eval .advance _ ⟨.done q,_,h,n⟩ => .ready q h n
  | .eval .output _ ⟨.done q,_,h,n⟩ => .halt q h n
  | .eval f p s => .eval f p (PrimitiveHeap.step [p] s)
  | .halt q h n => .halt q h n

private def Slice (prog : Program) (phase : Phase) (e : Expr) (p : Nat) (x : Tree)
    (h : Heap) (B : Nat) :=
    ∃ j q, Extends h j ∧ j.length ≤ h.length+weight e ∧ Ref j q (e.eval [x]) ∧
      Within (step prog) (beginEval phase e p h h.length)
        (.eval phase p ⟨.done q,[],j,j.length⟩) (weight e*(B+4)+1)

private theorem slice (prog : Program) (phase : Phase) (e : Expr) {p x h} (r : Ref h p x)
    (B : Nat) (room : h.length+weight e ≤ B) : Slice prog phase e p x h B := by
  obtain ⟨j,q,hj,size,ptr,tr⟩ := evaluates e (Env.cons r Env.nil) [] B room
  have lift := Within.lift (outer:=step prog) (Machine.eval phase p)
    (fun s => by
      rcases s with ⟨c,k,h,n⟩
      cases c <;> cases phase <;> first | exact Or.inl rfl | exact Or.inr rfl) tr
  have last : step prog (.eval phase p ⟨.value q,[],j,j.length⟩) =
      .eval phase p ⟨.done q,[],j,j.length⟩ := by cases phase <;> cases q <;> rfl
  exact ⟨j,q,hj,size,ptr,lift.seq (Within.one last)⟩

def span (prog : Program) : Nat := weight prog.stop+weight prog.advance+weight (.left (.var 0))+5

private theorem next (prog : Program) {p h x} (r : Ref h p x) (B)
    (room : h.length+span prog ≤ B) (go : prog.stop.eval [x]=.nil) :
    ∃ j q, Extends h j ∧ j.length ≤ h.length+span prog ∧ Ref j q (prog.advance.eval [x]) ∧
      Within (step prog) (.ready p h h.length) (.ready q j j.length) (span prog*(B+5)) := by
  unfold span at room ⊢
  obtain ⟨j,q,hj,sj,rq,check⟩ := slice prog .check prog.stop r B (by omega)
  rw [go] at rq
  cases rq
  obtain ⟨l,u,jl,sl,ru,mv⟩ := slice prog .advance prog.advance (hj.keep r) B (by omega)
  have st := (Within.single (step:=step prog) (.ready p h h.length)).seq check
  have enter := Within.single (step:=step prog) (.eval .check p ⟨.done 0,[],j,j.length⟩)
  have endStep : step prog (.eval .advance p ⟨.done u,[],l,l.length⟩)=.ready u l l.length := rfl
  exact ⟨l,u,hj.trans jl,by omega,ru,(((st.seq enter).seq mv).seq (Within.one endStep)).mono (by
    simp only [Nat.add_mul,Nat.mul_add,Nat.mul_one,weight]; omega)⟩

private theorem last (prog : Program) {p h x out tail} (r : Ref h p x) (B)
    (room : h.length+span prog ≤ B) (stop : prog.stop.eval [x]=.pair out tail) :
    ∃ j q, Extends h j ∧ j.length ≤ h.length+span prog ∧ Ref j q out ∧
      Within (step prog) (.ready p h h.length) (.halt q j j.length) (span prog*(B+5)) := by
  unfold span at room ⊢
  obtain ⟨j,q,hj,sj,rq,check⟩ := slice prog .check prog.stop r B (by omega)
  rw [stop] at rq
  have pos : 0<q := by cases rq; assumption
  obtain ⟨q,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt pos)
  obtain ⟨l,u,jl,sl,ru,output⟩ := slice prog .output (.left (.var 0)) rq B (by omega)
  have st := (Within.single (step:=step prog) (.ready p h h.length)).seq check
  have enter := Within.single (step:=step prog) (.eval .check p ⟨.done (q+1),[],j,j.length⟩)
  have endStep : step prog (.eval .output (q+1) ⟨.done u,[],l,l.length⟩)=.halt u l l.length := rfl
  exact ⟨l,u,hj.trans jl,by omega,ru,(((st.seq enter).seq output).seq (Within.one endStep)).mono (by
    simp only [Nat.add_mul,Nat.mul_add,Nat.mul_one,weight]; omega)⟩

/-- At most `k` source advances and one final stop-test suffice. The
number k is a parameter of the proof and is absent from the driver. -/
theorem run (prog : Program) (k B : Nat) {h p x out tail} (r : Ref h p x)
    (room : h.length+(k+1)*span prog ≤ B)
    (early : ∀ i<k, prog.stop.eval [((fun a => prog.advance.eval [a])^[i] x)] = .nil)
    (finish : prog.stop.eval [((fun a => prog.advance.eval [a])^[k] x)] = .pair out tail) :
    ∃ j q, Extends h j ∧ j.length ≤ h.length+(k+1)*span prog ∧ Ref j q out ∧
      Within (step prog) (.ready p h h.length) (.halt q j j.length) ((k+1)*(span prog*(B+5))) := by
  induction k generalizing h p x with
  | zero => simpa using last prog r B (by simpa using room) finish
  | succ k ih =>
    rw [Nat.succ_mul] at room
    obtain ⟨j,q,hj,sj,rq,tr⟩ := next prog r B (by omega) (early 0 (by omega))
    have ea : ∀ i<k, prog.stop.eval [((fun a => prog.advance.eval [a])^[i] (prog.advance.eval [x]))] = .nil :=
      fun i hi => by simpa only [Function.iterate_succ_apply] using early (i+1) (by omega)
    rw [Function.iterate_succ_apply] at finish
    obtain ⟨l,u,jl,sl,ru,tl⟩ := ih rq (by omega) ea finish
    refine ⟨l,u,hj.trans jl,by rw [Nat.succ_mul]; omega,ru,(tr.seq tl).mono ?_⟩
    simp only [Nat.add_mul,Nat.one_mul]; omega

end PrimitiveMachine
#print axioms PrimitiveMachine.run
