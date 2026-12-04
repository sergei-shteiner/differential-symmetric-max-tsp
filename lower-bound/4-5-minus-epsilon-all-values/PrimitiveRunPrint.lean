import PrimitiveElementary
import PrimitiveInput751FromCode

/-! Composition with readback to a flat two-symbol output tape. No cost
bound or number of instructions is an input to the machine. -/
namespace PrimitiveRunPrint
open PrimitiveHeap (Heap Ref)
open PrimitiveInput (Pipeline TapeState pipelineStep packet)
open PrimitiveMachine (Program Machine)
open PrimitiveSource (Codec encode)
open PrimitiveTree (Expr)
open OperationalTrace (Within)

private def machineSize : Machine → Nat
  | .ready _ h _ | .halt _ h _ => h.length
  | .eval _ _ s => s.heap.length

private def tapeSize : TapeState → Nat
  | .scan .. => 0
  | .build _ h _ _ | .wrap h _ _ | .done h _ => h.length

private def stored : Pipeline → Nat
  | .wire s => tapeSize s
  | .solve s | .parse s => machineSize s

private theorem heapGrowth (env) (s : PrimitiveHeap.State) :
    (PrimitiveHeap.step env s).heap.length ≤ s.heap.length+1 := by
  rcases s with ⟨c,k,h,n⟩
  cases c <;> simp only [PrimitiveHeap.step] <;> repeat' first | split | simp_all

private theorem driverGrowth (g) (s : Machine) :
    machineSize (PrimitiveMachine.step g s) ≤ machineSize s+1 := by
  cases s with
  | ready => exact Nat.le_succ _
  | halt => exact Nat.le_succ _
  | eval f p s =>
    have h := heapGrowth [p] s
    rcases s with ⟨c,k,hp,n⟩
    cases f <;> cases c <;> first | exact h | exact Nat.le_succ _ | (rename_i q; cases q <;> exact Nat.le_succ _)

private theorem tapeGrowth (s : TapeState) : tapeSize (PrimitiveInput.tapeStep s) ≤ tapeSize s+3 := by
  cases s with
  | scan xs acc => cases xs with
    | nil => exact Nat.le_refl 3
    | cons => exact Nat.zero_le _
  | build xs h n p => cases xs <;> simp [PrimitiveInput.tapeStep,tapeSize]
  | wrap h n p => simp [PrimitiveInput.tapeStep,tapeSize]
  | done h p => simp [PrimitiveInput.tapeStep,tapeSize]

private theorem singleGrowth (g) (s : Pipeline) : stored (pipelineStep g s) ≤ stored s+3 := by
  cases s with
  | wire s => have h := tapeGrowth s; cases s <;> exact h
  | solve s => exact (driverGrowth g s).trans (by dsimp only [stored]; omega)
  | parse s =>
    have h := driverGrowth PrimitiveInput.loadProgram s
    cases s <;> first | exact h.trans (by dsimp only [stored]; omega) | (simp [pipelineStep,stored,machineSize])

private theorem growth {g x y N} (tr : Within (pipelineStep g) x y N) : stored y ≤ stored x+3*N := by
  obtain ⟨k,le,eq⟩ := tr
  suffices stored ((pipelineStep g)^[k] x) ≤ stored x+3*k by rw [←eq]; omega
  clear eq le y N
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    have a := singleGrowth g x
    have := ih (x:=pipelineStep g x)
    omega

inductive State where
  | compute (s : Pipeline)
  | print (h : Heap) (n : Nat) (s : PrimitiveOutput.State)

def step (prog : Program) : State → State
  | .compute (.solve (.halt p h size)) => .print h size (.visit [p] [])
  | .compute s => .compute (pipelineStep prog s)
  | .print h n s => .print h n (PrimitiveOutput.step h n s)

def observe : State → List (List Bool)
  | .print _ _ (.halt bits) => [bits]
  | _ => []

def start (wire : List PrimitiveInput.Token) : State := .compute (.wire (.scan wire []))

theorem printRun {g wire p h t tour} (tr : Within (pipelineStep g)
    (.wire (.scan wire [])) (.solve (.halt p h h.length)) t)
    (ref : Ref h p (encode tour)) {n} (perm : List.Perm tour (List.range n)) :
    Within (step g) (start wire) (.print h h.length (.halt (PrimitiveOutput.tags (encode tour))))
      (t+1+(((2*n+2)*n+1)*(3*t+5)+2)) := by
  have lift := Within.lift (outer:=step g) State.compute
    (fun s => by cases s with
                 | wire => exact Or.inl rfl
                 | parse => exact Or.inl rfl
                 | solve a => cases a <;> first | exact Or.inl rfl | exact Or.inr rfl) tr
  have emit := Within.lift (outer:=step g) (State.print h h.length) (fun _=> Or.inl rfl)
    (PrimitiveOutput.print ref)
  have size := growth tr
  change h.length ≤ 0+3*t at size
  have le := Nat.mul_le_mul (PrimitiveOutput.tour_size perm) (show h.length+5≤3*t+5 by omega)
  exact ((lift.seq (Within.single (step:=step g) _)).seq emit).mono (by omega)

instance : Codec State := by primitive_codec

theorem step_code : tree_code_for (@step) := by
  derive_primitive_with [PrimitiveElementary.pipeline_instruction,PrimitiveElementary.output_instruction]
theorem start_code : tree_code_for (@start) := by derive_primitive
theorem observe_code : tree_code_for (@observe) := by derive_primitive

end PrimitiveRunPrint
#print axioms PrimitiveRunPrint.printRun
#print axioms PrimitiveRunPrint.step_code
