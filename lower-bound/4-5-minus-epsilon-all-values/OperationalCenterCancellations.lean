import OperationalCenterWitness
import OperationalCenterCycleUpdate

/-! Complete bounded cycle cancellation used at each price scale in the
centering min-cost-flow algorithm. Search and update both use closed
machines. The mathematical factor and costs occur in the specification. -/
namespace OperationalCenterCancellations
open OperationalTrace (Within)
open CenterBitDistances (Number width val)
open CenterBitReaders (Cells cells concrete)
open CenterBitScaling (cancellations replaceCells updateCell passCost)
open CenterBitSeed (key)
open CenterOptimal (Node toggle)
open CenterFactor (Factor)
open FourFifthsSolver (vertices vertex_mem vertex_values vertices_nodup)

inductive State (n : Nat) where
  | loop (fuel : Nat) (t : Cells)
  | find (fuel : Nat) (t : Cells) (s : OperationalCenterWitness.State n)
  | update (fuel : Nat) (u : Node (Fin n)) (path : List (Node (Fin n))) (s : OperationalCenterCycleUpdate.State n)
  | done (t : Cells)

def step {n : Nat} : State n → State n
  | .loop 0 t => .done t
  | .loop (k+1) t => .find k t (OperationalCenterWitness.start n)
  | .find _ t (.done none) => .done t
  | .find k t (.done (some (u,path))) => .update k u path (OperationalCenterCycleUpdate.start n t)
  | .find k t sub => .find k t (OperationalCenterWitness.step t sub)
  | .update k _ _ (.done t) => .loop k t
  | .update k u path sub => .update k u path (OperationalCenterCycleUpdate.step u path sub)
  | .done t => .done t

def perRound (n B : Nat) :=
  OperationalCenterWitness.budget n (2*n) (passCost n B n) +
    n*(n*((2*n+1)*(2*n+5)+3)+4)+6

theorem cancel_steps (n d B fuel : Nat) (w : Fin n → Fin n → Number) (bw : ∀ i j,width (w i j)≤B)
    (y : Fin n → Fin n → Int) (fy : Factor (vertices n) d y) :
    let t := cells (vertices n) key w y
    Within (step (n:=n)) (.loop fuel t) (.done (cancellations (vertices n) key fuel t).1) (fuel*perRound n B+1) := by
  let vs := vertices n
  let z := fun i j => val (w i j)
  have size : vs.length=n := by simpa [vs] using congrArg List.length (vertex_values n)
  induction fuel generalizing y with
  | zero =>
    simp only [cancellations,Nat.zero_mul,Nat.zero_add]
    exact Within.single _
  | succ k ih =>
    let t := cells vs key w y
    let ref := concrete vs key t
    have ⟨eq,price⟩ := CenterBitReaders.concrete_scan vs vertex_mem key (CenterBitSeed.key_injective n)
      B n CenterBitSeed.key_length w bw y
    change ref.2≤passCost vs.length B n at price
    rw [size] at price
    have short : ∀u p,ref.1=some (u,p) → p.length ≤ 2*n := by
      intro u p appear
      change (concrete vs key (cells vs key w y)).1=_ at appear
      have matchEq := eq.symm.trans appear
      cases decision : CenterScan.scan vs vertex_mem y z with
      | done c => rw [show CenterScan.scan vs vertex_mem y (fun i j => val (w i j)) = _ from decision] at matchEq; contradiction
      | improve c =>
        rw [show CenterScan.scan vs vertex_mem y (fun i j => val (w i j)) = _ from decision] at matchEq
        have same : c.interior=p := congrArg Prod.snd (Option.some.inj matchEq)
        have l := CenterScan.simple_witness_size vs vertex_mem (c.start::c.interior) c.simple
        simp only [List.length_cons,size,same] at l; omega
    have found := Within.lift (outer := step) (State.find k t)
      (fun s => by cases s <;> first | exact Or.inl rfl | exact Or.inr rfl)
      (OperationalCenterWitness.detection_steps n t (2*n) short)
    have bound : OperationalCenterWitness.budget n (2*n) ref.2 ≤
        OperationalCenterWitness.budget n (2*n) (passCost n B n) := by
      unfold OperationalCenterWitness.budget; omega
    have beginRound := (Within.single (step := step) (.loop (k+1) t)).seq (found.mono bound)
    cases decision : CenterScan.scan vs vertex_mem y z with
    | done c =>
      rw [show CenterScan.scan vs vertex_mem y (fun i j => val (w i j)) = _ from decision] at eq
      change (concrete (vertices n) key t).1=none at eq
      rw [eq] at beginRound
      have out := beginRound.seq (Within.single (step := step) (.find k t (.done none)))
      simp only [cancellations,eq]
      apply out.mono
      rw [Nat.succ_mul k]; unfold perRound; omega
    | improve c =>
      rw [show CenterScan.scan vs vertex_mem y (fun i j => val (w i j)) = _ from decision] at eq
      change (concrete (vertices n) key t).1=some (c.start,c.interior) at eq
      rw [eq] at beginRound
      have csize := CenterScan.simple_witness_size vs vertex_mem (c.start::c.interior) c.simple
      simp only [List.length_cons] at csize
      have binary := fun i j => fy.unit i (vertex_mem i) j (vertex_mem j)
      have changeTable := OperationalCenterCycleUpdate.cycle_steps c.start c.interior w y binary
      have rebuild := Within.lift (outer := step) (State.update k c.start c.interior)
        (fun s => by cases s <;> first | exact Or.inl rfl | exact Or.inr rfl) changeTable
      let updated := cells vs key w (toggle y c.start c.interior)
      have nextFactor := (CenterOptimal.toggle_cycle vs (vertices_nodup n) vertex_mem z y (d:ℤ) fy
        c.start c.interior c.simple c.allowed).1
      have per := CenterBitScaling.updateCell_spec vs vertex_mem key (CenterBitSeed.key_injective n)
        n CenterBitSeed.key_length w y binary c.start c.interior csize
      have outGrid := (CenterBitScaling.replaceCells_spec vs key (updateCell key t c.start c.interior)
        (CenterBitScaling.updateBudget vs.length n) (fun i _ j _ => (per i j).2)).1
      have tableEq : (replaceCells vs key (updateCell key t c.start c.interior)).1=updated := by
        rw [outGrid]; simp only [t,fun i j => (per i j).1]; rfl
      have call := (beginRound.seq (Within.single (step := step)
        (.find k t (.done (some (c.start,c.interior)))))).seq rebuild
      have out := (call.seq (Within.single (step := step) (.update k c.start c.interior (.done updated)))).seq
        (ih _ nextFactor)
      have small := short c.start c.interior eq
      have pay : n*(n*((c.interior.length+1)*(2*n+5)+3)+4)≤n*(n*((2*n+1)*(2*n+5)+3)+4) := by gcongr
      simp only [cancellations,eq,tableEq]
      apply out.mono
      rw [Nat.succ_mul k]; unfold perRound; omega
end OperationalCenterCancellations
#print axioms OperationalCenterCancellations.cancel_steps
