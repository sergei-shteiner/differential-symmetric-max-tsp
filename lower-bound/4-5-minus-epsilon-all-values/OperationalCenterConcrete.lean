import OperationalCenterCycleScan

/-! Complete public cycle detector for binary-labelled cities, including
construction of the two tagged copies of the city list and loop count. -/
namespace OperationalCenterConcrete
open OperationalTrace (Within)
open RationalBitPreparation (Word)
open CenterBitReaders (Cells nodeEq nodeRead nodeArc concrete)
open CenterBitScan (iterateScan)
open OperationalCenterPathPrice (Vertex)
open OperationalCenterCycleScan (Witness)
open private iterRef iter_eq from OperationalCenterCycleScan

inductive State where
  | cities (rest : List Word) (left right : List Vertex) (layers : Nat)
  | right (left rev out : List Vertex) (layers : Nat)
  | left (rev out : List Vertex) (layers : Nat)
  | scan (nodes : List Vertex) (sub : OperationalCenterCycleScan.State)
  | done (result : Option Witness)

def start (vs : List Word) : State := .cities vs [] [] 1
def step (t : Cells) : State → State
  | .cities [] l r k => .right l r [] k
  | .cities (x::xs) l r k => .cities xs (.inl x::l) (.inr x::r) (k+2)
  | .right l [] out k => .left l out k
  | .right l (x::xs) out k => .right l xs (x::out) k
  | .left [] out k => .scan out (.descend k 0)
  | .left (x::xs) out k => .left xs (x::out) k
  | .scan _ (.done e) => .done e
  | .scan ns sub => .scan ns (OperationalCenterCycleScan.step t ns sub)
  | .done e => .done e

private theorem leftTrace (t : Cells) (l out : List Vertex) (k : Nat) :
    Within (step t) (.left l out k) (.scan (l.reverse++out) (.descend k 0)) (l.length+1) := by
  induction l generalizing out with
  | nil => exact Within.single _
  | cons a xs ih =>
    have v := (Within.single (step := step t) (.left (a::xs) out k)).seq (ih (a::out))
    simpa [List.append_assoc,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using v

private theorem rightTrace (t : Cells) (l r out : List Vertex) (k : Nat) :
    Within (step t) (.right l r out k) (.left l (r.reverse++out) k) (r.length+1) := by
  induction r generalizing out with
  | nil => exact Within.single _
  | cons a xs ih =>
    have v := (Within.single (step := step t) (.right l (a::xs) out k)).seq (ih (a::out))
    simpa [List.append_assoc,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using v

private theorem citiesTrace (t : Cells) (xs : List Word) (l r : List Vertex) (k : Nat) :
    let ns := (l.reverse ++ xs.map Sum.inl) ++ (r.reverse ++ xs.map Sum.inr)
    Within (step t) (.cities xs l r k) (.scan ns (.descend (k+2*xs.length) 0)) (3*xs.length+l.length+r.length+3) := by
  induction xs generalizing l r k with
  | nil =>
    have v := ((Within.single (step := step t) (.cities [] l r k)).seq (rightTrace t l r [] k)).seq
      (leftTrace t l (r.reverse++[]) k)
    simp only [List.map_nil,List.append_nil,List.length_nil,Nat.mul_zero,Nat.zero_add,Nat.add_zero] at v ⊢
    exact v.mono (by omega)
  | cons x xs ih =>
    have v := (Within.single (step := step t) (.cities (x::xs) l r k)).seq (ih (.inl x::l) (.inr x::r) (k+2))
    have count : k+2+2*xs.length=k+2*(xs.length+1) := by omega
    simp only [List.reverse_cons,List.map_cons,List.append_assoc,List.singleton_append,
      List.length_cons,count] at v ⊢
    exact v.mono (by omega)

private theorem roundCount (t : Cells) (ns : List Vertex) (k : Nat) : k+1≤(iterRef t ns k).2 := by
  induction k with
  | zero => rfl
  | succ k ih => cases h : (iterRef t ns k).1 <;> simp only [iterRef,h] <;> omega

theorem concrete_steps (vs : List Word) (t : Cells) :
    Within (step t) (start vs) (.done (concrete vs id t).1) (12*(concrete vs id t).2) := by
  let ns := CenterBitDistances.catalogue vs
  let k := ns.length+1
  let r := iterateScan (nodeEq id) (nodeRead t id) (nodeArc t id) ns k
  have size : ns.length=2*vs.length := by simp [ns,CenterBitDistances.catalogue,Nat.two_mul]
  have cities := citiesTrace t vs [] [] 1
  have ready : Within (step t) (start vs) (.scan ns (.descend k 0)) (3*vs.length+3) := by
    simpa [start,ns,k,size,CenterBitDistances.catalogue,Nat.two_mul,Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using cities
  have scan := Within.lift (outer := step t) (State.scan ns)
    (fun s => by cases s <;> first | exact Or.inl rfl | exact Or.inr rfl)
    (OperationalCenterCycleScan.scan_steps t ns k)
  have out := (ready.seq scan).seq (Within.single (step := step t) (.scan ns (.done (CenterBitScan.detected r.1))))
  have low := roundCount t ns k
  rw [show (iterRef t ns k).2 = r.2 from congrArg Prod.snd (iter_eq t ns k)] at low
  change ns.length+1+1≤r.2 at low
  rw [size] at low
  apply out.mono
  change 3*vs.length+3+(8*r.2+1)+1≤12*r.2
  omega
end OperationalCenterConcrete
#print axioms OperationalCenterConcrete.concrete_steps
