import PrimitiveSourceSpec
import PrimitiveInputDriver
import PrimitiveOutput
import PrimitivePointerCost

/-! The implementations of the physical machine transitions also have
kernel-checked representations in the closed constructor instruction
language. Thus each of their steps can be expanded into a bounded number
of pointer operations without trusting the compiler's call graph. -/
namespace PrimitiveElementary
open PrimitiveSource (Codec encode node)
open PrimitiveTree (Expr Tree)
private def syntaxTree : Expr → Tree
  | .var i => node 0 [encode i]
  | .nil => node 1 []
  | .pair a b => node 2 [syntaxTree a,syntaxTree b]
  | .left a => node 3 [syntaxTree a]
  | .right a => node 4 [syntaxTree a]
  | .ifNil a b c => node 5 [syntaxTree a,syntaxTree b,syntaxTree c]
instance : Codec Expr := ⟨syntaxTree⟩
instance : Codec PrimitiveHeap.Frame := by primitive_codec
instance : Codec PrimitiveHeap.Control := by primitive_codec
instance : Codec PrimitiveHeap.State := by primitive_codec
instance : Codec PrimitiveMachine.Program := by primitive_codec
instance : Codec PrimitiveMachine.Phase := by primitive_codec
instance : Codec PrimitiveMachine.Machine := by primitive_codec
instance : Codec PrimitiveInput.Token := by primitive_codec
instance : Codec PrimitiveInput.TapeState := by primitive_codec
instance : Codec PrimitiveInput.Pipeline := by primitive_codec
instance : Codec PrimitiveOutput.State := by primitive_codec

set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

theorem heap_instruction : tree_code_for (@PrimitiveHeap.step) := by derive_primitive_with []
theorem driver_instruction : tree_code_for (@PrimitiveMachine.step) := by
  derive_primitive_with [heap_instruction]
theorem tape_instruction : tree_code_for (@PrimitiveInput.tapeStep) := by derive_primitive_with []
theorem pipeline_instruction : tree_code_for (@PrimitiveInput.pipelineStep) := by
  derive_primitive_with [driver_instruction,tape_instruction]
theorem output_instruction : tree_code_for (@PrimitiveOutput.step) := by derive_primitive_with []

end PrimitiveElementary
#print axioms PrimitiveElementary.pipeline_instruction
#print axioms PrimitiveElementary.output_instruction
