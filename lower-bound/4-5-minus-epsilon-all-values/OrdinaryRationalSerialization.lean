import OrdinaryRationalExactWork

/-! Every mathematical instance has a valid serialization. The canonical
row-major order is one witness; the algorithm accepts every valid ordering. -/
namespace OrdinaryRationalSerialization
open OrdinaryRationalExactWork (Input Key Represents)
open RationalInput (Instance)

def keys (n : Nat) : List (Key n) :=
  (List.finRange n).flatMap (fun i => (List.finRange n).map (fun j => (i,j)))

def encode {n : Nat} (w : Instance n) : Input n :=
  (keys n).map (fun k => (k,RationalBitPreparation.encode (w k.1 k.2)))

theorem valid {n : Nat} (w : Instance n) : Represents (encode w) w := by
  have nodup : (keys n).Nodup := (List.nodup_finRange n).product (List.nodup_finRange n)
  have every (k : Key n) : k∈keys n := by
    exact List.mem_flatMap.mpr ⟨k.1,List.mem_finRange _,List.mem_map.mpr ⟨k.2,List.mem_finRange _,rfl⟩⟩
  have recover : ((encode w).map Prod.fst)=keys n := by simp [encode,List.map_map,Function.comp_def]
  refine ⟨recover ▸ nodup,?_,?_⟩
  · rw [recover]
    ext k; simp [every]
  · intro c hc
    obtain ⟨k,_,rfl⟩ := List.mem_map.mp hc
    rfl

end OrdinaryRationalSerialization
#print axioms OrdinaryRationalSerialization.valid
