import PrimitiveInputSource
import PrimitiveSourceDerive
import OperationalExact751

namespace PrimitiveSource
instance : Codec CenterBitDistances.Number := by primitive_codec
instance : Codec OperationalBitsAdd.State := by primitive_codec
instance : Codec OperationalBitsMultiply.State := by primitive_codec
instance : Codec OperationalBitsProduct.State := by primitive_codec
instance : Codec OperationalBitsClearRows.Row := by primitive_codec
instance : Codec OperationalBitsClearRows.State := by primitive_codec
instance {n : Nat} : Codec (OperationalInputMatrix.Frame n) := by primitive_codec
instance {n : Nat} : Codec (OperationalInputMatrix.State n) := by primitive_codec
instance {n : Nat} : Codec (OperationalInputSplit.State n) := by primitive_codec
instance {n : Nat} : Codec (OperationalBitsPrepare.State n) := by primitive_codec
instance : Codec OperationalTourCatalog.Frame := by primitive_codec
instance : Codec OperationalTourCatalog.Control := by primitive_codec
instance : Codec OperationalTourWinner.Frame := by primitive_codec
instance : Codec OperationalTourWinner.Control := by primitive_codec
instance {n : Nat} : Codec (OperationalExact751.State n) := by primitive_codec
end PrimitiveSource
