import OperationalCenterNameTable
import OperationalCenterScanRelabel

/-! Decode the returned path in its original order, including its
distinguished start vertex and which side each vertex belongs to.
Missing labels are handled explicitly. -/
namespace OperationalCenterDecode
open OperationalTrace (Within)
open RationalBitPreparation (Word)
open CenterBitSeed (key)
open CenterOptimal (Node)
open OperationalCenterScanRelabel (named namedWitness)
open OperationalCenterNameTable (Table table)

abbrev Witness (V : Type) := Node V × List (Node V)
private def direction : Node V → Bool
  | .inl _ => false
  | .inr _ => true
private def city : Node V → V
  | .inl i | .inr i => i
private def tag (b : Bool) (v : V) : Node V := if b then .inr v else .inl v

inductive State (n : Nat) where
  | first (back : Bool) (rest : List (Node Word)) (sub : OperationalCenterLookup.Lookup (Option (Fin n)))
  | scan (s : Node (Fin n)) (rest : List (Node Word)) (rev : List (Node (Fin n)))
  | lookup (s : Node (Fin n)) (rest : List (Node Word)) (rev : List (Node (Fin n)))
      (back : Bool) (sub : OperationalCenterLookup.Lookup (Option (Fin n)))
  | emit (s : Node (Fin n)) (rev out : List (Node (Fin n)))
  | done (w : Option (Witness (Fin n)))

def start {n} (t : Table n) (w : Witness Word) : State n := .first (direction w.1) w.2 (.scan none (city w.1) t)
def step {n} (t : Table n) : State n → State n
  | .first _ _ (.done none) => .done none
  | .first b rest (.done (some i)) => .scan (tag b i) rest []
  | .first b rest sub => .first b rest (OperationalCenterLookup.lookupStep sub)
  | .scan s [] rev => .emit s rev []
  | .scan s (v::vs) rev => .lookup s vs rev (direction v) (.scan none (city v) t)
  | .lookup _ _ _ _ (.done none) => .done none
  | .lookup s rest rev b (.done (some i)) => .scan s rest (tag b i::rev)
  | .lookup s rest rev b sub => .lookup s rest rev b (OperationalCenterLookup.lookupStep sub)
  | .emit s [] out => .done (some (s,out))
  | .emit s (v::vs) out => .emit s vs (v::out)
  | .done w => .done w

private theorem emitTrace {n} (t : Table n) (s : Node (Fin n)) (rev out : List (Node (Fin n))) :
    Within (step t) (.emit s rev out) (.done (some (s,rev.reverse++out))) (rev.length+1) := by
  induction rev generalizing out with
  | nil => exact Within.single _
  | cons a xs ih =>
    have v := (Within.single (step := step t) (.emit s (a::xs) out)).seq (ih (a::out))
    simpa [List.append_assoc,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using v

def unit (n : Nat) := 2*(n*(3*n+3)+1)+3

private theorem pathTrace {n} (s : Node (Fin n)) (xs rev : List (Node (Fin n))) :
    Within (step (table n)) (.scan s (xs.map (named key)) rev) (.done (some (s,rev.reverse++xs)))
      (xs.length*unit n+rev.length+2) := by
  induction xs generalizing rev with
  | nil =>
    have t := (Within.single (step := step (table n)) (.scan s [] rev)).seq (emitTrace (table n) s rev [])
    exact t.mono (by simp; omega)
  | cons v xs ih =>
    have access := Within.lift (outer := step (table n)) (State.lookup s (xs.map (named key)) rev (direction (named key v)))
      (fun r => by cases r <;> first | exact Or.inl rfl | exact Or.inr rfl)
      (OperationalCenterNameTable.lookup_steps (city v))
    have word : city (named key v)=key (city v) := by cases v <;> rfl
    rw [←word] at access
    have restored : tag (direction (named key v)) (city v)=v := by cases v <;> rfl
    have read := (Within.single (step := step (table n)) (.scan s ((named key v)::xs.map (named key)) rev)).seq access
    have out := read.seq (Within.single (step := step (table n))
      (.lookup s (xs.map (named key)) rev (direction (named key v)) (.done (some (city v)))))
    simp only [step,restored] at out
    have all := out.seq (ih (v::rev))
    simp only [List.map_cons,List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons,Nat.succ_mul] at all ⊢
    exact all.mono (by dsimp only [unit]; nlinarith)

theorem decode_steps {n} (w : Witness (Fin n)) :
    Within (step (table n)) (start (table n) (namedWitness key w)) (.done (some w)) ((w.2.length+1)*unit n+2) := by
  obtain ⟨v,xs⟩ := w
  have access := Within.lift (outer := step (table n)) (State.first (direction (named key v)) (xs.map (named key)))
    (fun r => by cases r <;> first | exact Or.inl rfl | exact Or.inr rfl)
    (OperationalCenterNameTable.lookup_steps (city v))
  have word : city (named key v)=key (city v) := by cases v <;> rfl
  have restored : tag (direction (named key v)) (city v)=v := by cases v <;> rfl
  rw [←word] at access
  have out := access.seq (Within.single (step := step (table n))
    (.first (direction (named key v)) (xs.map (named key)) (.done (some (city v)))))
  simp only [step,restored] at out
  have all := out.seq (pathTrace v xs [])
  apply all.mono
  simp only [List.length_nil,Nat.add_zero,Nat.succ_mul]
  dsimp only [unit]; nlinarith
end OperationalCenterDecode
#print axioms OperationalCenterDecode.decode_steps
