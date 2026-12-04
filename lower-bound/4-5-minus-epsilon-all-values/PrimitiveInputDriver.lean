import PrimitiveMachine
import PrimitiveInputTape

/-! Composition with an independently recognized halt. The trace bound is
used only in the proof. Neither machine receives a fuel or an answer. -/
namespace PrimitiveInput
open PrimitiveTree (Tree Expr)
open PrimitiveHeap (Heap Ref Extends)
open PrimitiveMachine (Program Machine span)
open OperationalTrace (Within)

private theorem firstStop {S} (f : S → S) (test : S → Tree) (a b : S) (out tail : Tree)
    (fixed : ∀ s, test s ≠ .nil → f s = s) (done : test b=.pair out tail) (N : Nat)
    (h : Within f a b N) :
    ∃ t≤N, (∀ i<t,test (f^[i] a)=.nil) ∧ test (f^[t] a)=.pair out tail := by
  obtain ⟨k,lim,endState⟩ := h
  replace endState : test (f^[k] a) = .pair out tail := endState ▸ done
  suffices ∃ t≤k, (∀ i<t,test (f^[i] a)=.nil) ∧ test (f^[t] a)=.pair out tail by
    obtain ⟨i,l,p,q⟩ := this
    exact ⟨i,l.trans lim,p,q⟩
  clear lim
  induction k generalizing a with
  | zero => exact ⟨0,by omega,by omega,endState⟩
  | succ k ih =>
    by_cases hz : test a=.nil
    · obtain ⟨i,li,pre,yes⟩ := ih (f a) (by rwa [Function.iterate_succ_apply] at endState)
      refine ⟨i+1,by omega,?_,by simpa only [Function.iterate_succ_apply] using yes⟩
      intro j hj
      cases j with
      | zero => exact hz
      | succ j => simpa only [Function.iterate_succ_apply] using pre j (by omega)
    · rw [Function.iterate_fixed (fixed a hz)] at endState
      exact ⟨0,by omega,by omega,endState⟩

/-- Turn semantic agreement for two finite expressions and a source trace
into actual halting of the primitive instruction driver. -/
theorem simulate {S : Type} (prog : Program) (rep : S → Tree) (f : S → S) (observe : S → Tree)
    (stepOK : ∀ s,prog.advance.eval [rep s]=rep (f s))
    (stopOK : ∀ s,prog.stop.eval [rep s]=observe s)
    (fixed : ∀ s,observe s≠.nil → f s=s) {x z : S} {out tail : Tree}
    (N : Nat) (trace : Within f x z N) (done : observe z=.pair out tail)
    {h : Heap} {p : Nat} (rh : Ref h p (rep x)) :
    ∃ j q, Extends h j ∧ j.length ≤ h.length+(N+1)*span prog ∧ Ref j q out ∧
      Within (PrimitiveMachine.step prog) (.ready p h h.length) (.halt q j j.length)
        ((N+1)*(span prog*(h.length+(N+1)*span prog+5))) := by
  obtain ⟨t,tlim,early,finish⟩ := firstStop f observe x z out tail fixed done N trace
  have it : ∀ i y,(fun a => prog.advance.eval [a])^[i] (rep y) = rep (f^[i] y) := by
    intro i
    induction i with
    | zero => intro y; rfl
    | succ i ih => intro y; simp only [Function.iterate_succ_apply,stepOK,ih]
  have spanlim := Nat.mul_le_mul_right (span prog) (Nat.succ_le_succ tlim)
  obtain ⟨j,q,ext,size,ref,run⟩ := PrimitiveMachine.run prog t _ rh
    (by exact Nat.add_le_add_left spanlim _)
    (fun i hi => by rw [it,stopOK,early i hi])
    (by rw [it,stopOK,finish])
  exact ⟨j,q,ext,size.trans (Nat.add_le_add_left spanlim _),ref,
    run.mono (Nat.mul_le_mul_right _ (Nat.succ_le_succ tlim))⟩

private def atEnd : Expr :=
  let s := Expr.var 0
  .ifNil s.left (.ifNil s.right.left (.pair s.right.right.left .nil) .nil) .nil

def loadProgram : Program := ⟨atEnd,loader⟩

private theorem loadStable (s : Tree) (h : atEnd.eval [s] ≠ .nil) : tick s = s := by
  cases s with
  | nil => rfl
  | pair tag fields =>
    cases tag with
    | pair _ _ => exact False.elim (h rfl)
    | nil =>
      cases fields with
      | nil => rfl
      | pair wire stack =>
        cases wire with
        | nil => rfl
        | pair _ _ => exact False.elim (h rfl)

theorem load_on_heap {n} (data : OrdinaryRationalExactWork.Input n) (w : RationalInput.Instance n)
    (valid : OrdinaryRationalExactWork.Represents data w) {h : Heap} {p}
    (ref : Ref h p (reading (chain token ((packet data).wire [])) .nil)) :
    let N := 30*(OrdinaryRationalExactWork.payload data+1)^2
    ∃ j q, Extends h j ∧ j.length ≤ h.length+(N+1)*span loadProgram ∧ Ref j q (argument data) ∧
      Within (PrimitiveMachine.step loadProgram) (.ready p h h.length) (.halt q j j.length)
        ((N+1)*(span loadProgram*(h.length+(N+1)*span loadProgram+5))) := by
  exact simulate loadProgram id tick (fun s => atEnd.eval [s]) (fun _ => rfl) (fun _ => rfl)
    loadStable _ (load data w valid) rfl ref

/-- Read the external tape, run the parser, and supply its returned pointer
to the user's program. States carry no externally supplied fuel. -/
inductive Pipeline where
  | wire (s : TapeState)
  | parse (s : Machine)
  | solve (s : Machine)

def pipelineStep (solver : Program) : Pipeline → Pipeline
  | .wire (.done h p) => .parse (.ready p h p)
  | .wire s => .wire (tapeStep s)
  | .parse (.halt p h size) => .solve (.ready (size+1) ((0,p)::h) (size+1))
  | .parse s => .parse (PrimitiveMachine.step loadProgram s)
  | .solve s => .solve (PrimitiveMachine.step solver s)

/-- The last allocation of the packet loader is always the root. Hence
the entry to the parser can use that address as its heap-size register. -/
private def frontier (s : TapeState) : Prop :=
  match s with
  | .scan .. => True
  | .build _ h n _ => n=h.length
  | .wrap h n _ => n=h.length
  | .done h p => p=h.length

private theorem frontier_step {s} (ok : frontier s) : frontier (tapeStep s) := by
  cases s with
  | scan xs acc => cases xs <;> first | rfl | trivial
  | build xs h n p => change n=h.length at ok; subst n; cases xs <;> rfl
  | wrap h n p => change n=h.length at ok; subst n; rfl
  | done h p => exact ok

private theorem frontier_run {s z} {N} (ok : frontier s) (tr : Within tapeStep s z N) : frontier z := by
  obtain ⟨k,lim,rfl⟩ := tr
  clear lim
  induction k generalizing s with
  | zero => exact ok
  | succ k ih => rw [Function.iterate_succ_apply]; exact ih (frontier_step ok)

theorem wire_range (solver : Program) (wire : List Token) {h p N}
    (tr : Within tapeStep (.scan wire []) (.done h p) N) :
    Within (pipelineStep solver) (.wire (.scan wire [])) (.parse (.ready p h h.length)) (N+1) := by
  have lim : p=h.length := frontier_run (s:=.scan wire []) (by trivial) tr
  have run := Within.lift (outer:=pipelineStep solver) Pipeline.wire
    (fun s => by cases s <;> first | exact Or.inl rfl | exact Or.inr rfl) tr
  have last : pipelineStep solver (.wire (.done h p))=.parse (.ready p h h.length) := by
    change Pipeline.parse (.ready p h p) = _; rw [lim]
  exact run.seq (Within.one last)

theorem parse_range (solver : Program) {h j p q N}
    (tr : Within (PrimitiveMachine.step loadProgram) (.ready p h h.length) (.halt q j j.length) N) :
    Within (pipelineStep solver) (.parse (.ready p h h.length)) (.solve (.ready (j.length+1) ((0,q)::j) (j.length+1))) (N+1) := by
  have run := Within.lift (outer:=pipelineStep solver) Pipeline.parse
    (fun s => by cases s <;> first | exact Or.inl rfl | exact Or.inr rfl) tr
  exact run.seq (Within.one rfl)

theorem solve_range (solver : Program) {x z N}
    (tr : Within (PrimitiveMachine.step solver) x z N) :
    Within (pipelineStep solver) (.solve x) (.solve z) N :=
  Within.lift (outer:=pipelineStep solver) Pipeline.solve (fun _ => Or.inl rfl) tr

end PrimitiveInput
#print axioms PrimitiveInput.load_on_heap
