import OperationalCenterDecode
import OperationalCenterIndexedScan

/-! End-to-end detection on the original indexed graph. The public
return contains exactly the same typed cycle as the production scan;
both generation and decoding of binary labels are included. -/
namespace OperationalCenterWitness
open OperationalTrace (Within)
open CenterBitReaders (Cells concrete)
open FourFifthsSolver (vertices)
open CenterBitSeed (key)
open OperationalCenterScanRelabel (namedWitness)
open OperationalCenterNameTable (Table table)
open OperationalCenterDecode (Witness)

inductive State (n : Nat) where
  | keys (sub : OperationalCenterNameTable.State n)
  | scan (names : Table n) (sub : OperationalCenterIndexedScan.State)
  | decode (names : Table n) (sub : OperationalCenterDecode.State n)
  | done (result : Option (Witness (Fin n)))

def start (n : Nat) : State n := .keys (OperationalCenterNameTable.start n)
def step {n : Nat} (t : Cells) : State n → State n
  | .keys (.done ns) => .scan ns (OperationalCenterIndexedScan.start n)
  | .keys sub => .keys (OperationalCenterNameTable.step sub)
  | .scan _ (.done none) => .done none
  | .scan ns (.done (some w)) => .decode ns (OperationalCenterDecode.start ns w)
  | .scan ns sub => .scan ns (OperationalCenterIndexedScan.step t sub)
  | .decode _ (.done w) => .done w
  | .decode ns sub => .decode ns (OperationalCenterDecode.step ns sub)
  | .done result => .done result

def budget (n L cost : Nat) :=
  2*OperationalCityNames.budget n + 3*n + 12*cost + (L+1)*OperationalCenterDecode.unit n+12

theorem detection_steps (n : Nat) (t : Cells) (L : Nat)
    (short : ∀u p,(concrete (vertices n) key t).1=some (u,p) → p.length ≤ L) :
    let ref := concrete (vertices n) key t
    Within (step t) (start n) (.done ref.1) (budget n L ref.2) := by
  let ref := concrete (vertices n) key t
  let ns := table n
  have names := Within.lift (outer := step t) (State.keys (n:=n))
    (fun s => by cases s <;> first | exact Or.inl rfl | exact Or.inr rfl)
    (OperationalCenterNameTable.table_steps n)
  have scan := Within.lift (outer := step t) (State.scan ns)
    (fun s => by cases s <;> first | exact Or.inl rfl | exact Or.inr rfl)
    (OperationalCenterIndexedScan.concrete_steps n t)
  have found := (names.seq (Within.single (step := step t) (.keys (.done ns)))).seq scan
  cases h : ref.1 with
  | none =>
    change (concrete (vertices n) key t).1 = none at h
    rw [h] at found
    have out := found.seq (Within.single (step := step t) (.scan ns (.done none)))
    simp only [h]; exact out.mono (by unfold budget; omega)
  | some w =>
    change (concrete (vertices n) key t).1 = some w at h
    rw [h] at found
    have decoded := Within.lift (outer := step t) (State.decode ns)
      (fun s => by cases s <;> first | exact Or.inl rfl | exact Or.inr rfl)
      (OperationalCenterDecode.decode_steps w)
    have out := ((found.seq (Within.single (step := step t) (.scan ns (.done (some (namedWitness key w)))))).seq
      decoded).seq (Within.single (step := step t) (.decode ns (.done (some w))))
    have len := short w.1 w.2 h
    have allowance : (w.2.length+1)*OperationalCenterDecode.unit n ≤
        (L+1)*OperationalCenterDecode.unit n :=
      Nat.mul_le_mul_right (OperationalCenterDecode.unit n) (Nat.succ_le_succ len)
    simp only [h]; exact out.mono (by unfold budget; omega)
end OperationalCenterWitness
#print axioms OperationalCenterWitness.detection_steps
