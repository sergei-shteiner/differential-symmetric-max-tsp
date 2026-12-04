import OperationalCenterCancellations
import OperationalCenterReprice

/-! Execute the complete binary-scaling recursion. A descent counts the
bits to drop. On return each bit receives a new price matrix and a full
round of cycle cancellations on the materialized previous factor. -/
namespace OperationalCenterOptimize
open OperationalTrace (Within)
open RationalBitPreparation (Word)
open CenterBitDistances (Number width val)
open CenterBitReaders (Cells cells)
open CenterBitScaling (unsigned reprice cancellations optimize)
open CenterBitTranslation (Input source)
open OperationalCenterSource (scale)
open CenterBitSeed (key)
open FourFifthsSolver (vertices vertex_mem vertices_nodup vertex_values)
open CenterFactor (Factor)
open CenterScaling (cancel)

inductive State (n : Nat) where
  | descend (remaining offset : Nat) (seed : Cells)
  | base (offset : Nat) (s : OperationalCenterReprice.State)
  | back (offset : Nat) (t : Cells)
  | repriceStep (offset : Nat) (s : OperationalCenterReprice.State)
  | cancelStep (offset : Nat) (s : OperationalCenterCancellations.State n)
  | done (t : Cells)

def step {n : Nat} (tbl : Input) (r : Word) (fuel : Nat) : State n → State n
  | .descend 0 j seed => .base j (.rows seed [])
  | .descend (k+1) j seed => .descend k (j+1) seed
  | .base j (.done t) => .back j t
  | .base j s => .base j (OperationalCenterReprice.step tbl r j s)
  | .back 0 t => .done t
  | .back (j+1) t => .repriceStep j (.rows t [])
  | .repriceStep j (.done t) => .cancelStep j (.loop fuel t)
  | .repriceStep j s => .repriceStep j (OperationalCenterReprice.step tbl r j s)
  | .cancelStep j (.done t) => .back j t
  | .cancelStep j s => .cancelStep j (OperationalCenterCancellations.step s)
  | .done t => .done t

private theorem cancelFeasible (n d fuel : Nat) (w y : Fin n → Fin n → Int) (hy : Factor (vertices n) d y) :
    Factor (vertices n) d (cancel (CenterScan.scan (vertices n) vertex_mem) w fuel y) := by
  induction fuel generalizing y with
  | zero => exact hy
  | succ k ih =>
    cases h : CenterScan.scan (vertices n) vertex_mem y w with
    | done c => simpa only [cancel,h] using hy
    | improve c =>
      have h' := (CenterOptimal.toggle_cycle (vertices n) (vertices_nodup n) vertex_mem w y (d:ℤ)
        hy c.start c.interior c.simple c.allowed).1
      simpa only [cancel,h] using ih _ h'

def unit (n d B U : Nat) := OperationalCenterReprice.budget n U + n*d*OperationalCenterCancellations.perRound n B + 6

private theorem scales (n d B U : Nat) (tbl : Input) (r : Word) (seed : Fin n → Fin n → Int)
    (ok : Factor (vertices n) d seed) (previous : Fin n → Fin n → Number) (k j : Nat)
    (bounds : ∀ i j' : Fin n,(source key tbl r i j').1.length≤B ∧ (source key tbl r i j').2+(j+k)≤U) :
    let vs := vertices n
    let t := cells vs key previous seed
    let w := scale j (source (@key n) tbl r)
    let out := optimize vs key d t k w
    ∃ y, Factor vs d y ∧ out.1=cells vs key (fun i j' => unsigned (w i j').1) y ∧
      Within (step (n:=n) tbl r (n*d)) (.descend k j t) (.back j out.1) ((k+1)*unit n d B U) := by
  let vs := vertices n
  let startTable := cells vs key previous seed
  have size : vs.length=n := by simpa [vs] using congrArg List.length (vertex_values n)
  induction k generalizing j with
  | zero =>
    let w := scale j (source (@key n) tbl r)
    let out := reprice vs key w startTable
    have cheap (a b : Fin n) : (w a b).2≤U := by simp only [w,OperationalCenterSource.scale_eq]; exact (bounds a b).2
    have price := OperationalCenterReprice.reprice_steps vs vertex_mem key (CenterBitSeed.key_injective n)
      n U CenterBitSeed.key_length previous seed tbl r j cheap
    have ref := (CenterBitScaling.reprice_spec vs vertex_mem key (CenterBitSeed.key_injective n)
      n U CenterBitSeed.key_length previous seed w cheap).1
    have run := Within.lift (outer := step (n:=n) tbl r (n*d)) (State.base j)
      (fun s => by cases s <;> first | exact Or.inl rfl | exact Or.inr rfl) price
    have h := ((Within.single (step := step (n:=n) tbl r (n*d)) (.descend 0 j startTable)).seq run).seq
      (Within.single (step := step (n:=n) tbl r (n*d)) (.base j (.done out.1)))
    refine ⟨seed,ok,ref,h.mono ?_⟩
    rw [size]; simp only [Nat.zero_add,one_mul]; unfold unit; omega
  | succ k ih =>
    let w := scale j (source (@key n) tbl r)
    let half := scale (j+1) (source (@key n) tbl r)
    let prev := optimize vs key d startTable k half
    have childBound (a b : Fin n) : (source key tbl r a b).1.length≤B ∧ (source key tbl r a b).2+(j+1+k)≤U := by
      have h := bounds a b; exact ⟨h.1,by omega⟩
    obtain ⟨y,hy,prevEq,child⟩ := ih (j+1) childBound
    let ow := fun a b => unsigned (w a b).1
    let old := cells vs key (fun a b => unsigned (half a b).1) y
    let repr := reprice vs key w old
    let priced := cells vs key ow y
    let ans := cancellations vs key (n*d) priced
    have cheap (a b : Fin n) : (w a b).2≤U := by
      simp only [w,OperationalCenterSource.scale_eq]; have h := (bounds a b).2; omega
    have wid (a b : Fin n) : width (ow a b)≤B := by
      change max (w a b).1.length 0≤B
      simp only [w,OperationalCenterSource.scale_eq,List.length_drop,Nat.max_zero]; have h := (bounds a b).1; omega
    have price := OperationalCenterReprice.reprice_steps vs vertex_mem key (CenterBitSeed.key_injective n)
      n U CenterBitSeed.key_length (fun a b => unsigned (half a b).1) y tbl r j cheap
    have peq : repr.1=priced := (CenterBitScaling.reprice_spec vs vertex_mem key (CenterBitSeed.key_injective n)
      n U CenterBitSeed.key_length _ y w cheap).1
    have can := OperationalCenterCancellations.cancel_steps n d B (n*d) ow wid y hy
    have ceq := (CenterBitScaling.cancellations_spec vs (vertices_nodup n) vertex_mem key (CenterBitSeed.key_injective n)
      B n CenterBitSeed.key_length ow wid y d hy (n*d)).1
    have priceTrace := Within.lift (outer := step (n:=n) tbl r (n*d)) (State.repriceStep j)
      (fun s => by cases s <;> first | exact Or.inl rfl | exact Or.inr rfl) price
    have cancelTrace := Within.lift (outer := step (n:=n) tbl r (n*d)) (State.cancelStep j)
      (fun s => by cases s <;> first | exact Or.inl rfl | exact Or.inr rfl) can
    change prev.1=old at prevEq
    change Within (step (n:=n) tbl r (n*d)) _ (.back (j+1) prev.1) _ at child
    rw [prevEq] at child
    change Within (step (n:=n) tbl r (n*d)) _ (.repriceStep j (.done repr.1)) _ at priceTrace
    rw [peq] at priceTrace
    have tr := ((((((Within.single (step := step (n:=n) tbl r (n*d)) (.descend (k+1) j startTable)).seq child).seq
      (Within.single (step := step (n:=n) tbl r (n*d)) (.back (j+1) old))).seq priceTrace).seq
      (Within.single (step := step (n:=n) tbl r (n*d)) (.repriceStep j (.done priced)))).seq cancelTrace).seq
      (Within.single (step := step (n:=n) tbl r (n*d)) (.cancelStep j (.done ans.1)))
    have eq : (optimize vs key d startTable (k+1) w).1=ans.1 := by
      change (cancellations vs key (vs.length*d) (reprice vs key w prev.1).1).1=ans.1
      rw [size,prevEq]
      change (cancellations vs key (n*d) repr.1).1=ans.1
      rw [peq]
    refine ⟨_,cancelFeasible n d (n*d) (fun a b => val (ow a b)) y hy,eq.trans ceq,?_⟩
    change Within (step (n:=n) tbl r (n*d)) _ (.back j (optimize vs key d startTable (k+1) w).1) _
    rw [eq]
    apply tr.mono
    rw [size,Nat.succ_mul (k+1)]; unfold unit; omega

theorem optimize_steps (n d B U : Nat) (tbl : Input) (r : Word) (seed : Fin n → Fin n → Int)
    (ok : Factor (vertices n) d seed) (previous : Fin n → Fin n → Number) (k : Nat)
    (bounds : ∀ i j : Fin n,(source key tbl r i j).1.length≤B ∧ (source key tbl r i j).2+k≤U) :
    let vs := vertices n
    let t := cells vs key previous seed
    let out := optimize vs key d t k (source key tbl r)
    Within (step (n:=n) tbl r (n*d)) (.descend k 0 t) (.done out.1) ((k+1)*unit n d B U+1) := by
  obtain ⟨_,_,_,tr⟩ := scales n d B U tbl r seed ok previous k 0 (by simpa only [Nat.zero_add] using bounds)
  exact tr.seq (Within.single (step := step (n:=n) tbl r (n*d)) (.back 0 _))
end OperationalCenterOptimize
#print axioms OperationalCenterOptimize.optimize_steps
