import Std

namespace TourPortAccounting

def err (p o : Bool) : Nat := if p = o then 0 else 1

def count (f : X → Nat) (a : List X) : Nat := (a.map f).sum

structure Triangle (X : Type) where
  a : X
  b : X
  c : X

/-- Circle costs have been doubled from one half to one. -/
def circlePorts (e : X × X) := [e.1,e.2]

/-- Clause errors cost two in doubled units. Signal discrepancies have the
same weight, so every signal occurs twice in the incidence accounting. -/
def signalPorts (t : Triangle X) := [t.a,t.a,t.b,t.b,t.c,t.c]

def clauseLoss (p : X → Bool) (t : Triangle X) : Nat :=
  if ((p t.a ^^ p t.b) ^^ p t.c) then 2 else 0

structure Account (X : Type) where
  slots : List X
  doubledScore : Nat

private theorem circleCost (a b v : Bool) : err a b ≤ err a v + err b v := by
  cases a <;> cases b <;> cases v <;> decide

private theorem triangleCost (a b c x y z : Bool) (h : ((x ^^ y) ^^ z) = false) :
    (if ((a ^^ b) ^^ c) then 2 else 0) ≤
        err a x + (err a x + (err b y + (err b y + (err c z + (err c z + 0))))) := by
  cases a <;> cases b <;> cases c <;> cases x <;> cases y <;> cases z <;>
    first | decide | contradiction

private theorem count_append (f : X → Nat) (a b : List X) :
    count f (a ++ b) = count f a + count f b := by
  induction a with
  | nil => simp [count]
  | cons x xs ih =>
    change f x + count f (xs ++ b) = (f x + count f xs) + count f b
    rw [ih, Nat.add_assoc]

private theorem count_perm (f : X → Nat) {a b : List X} (h : a.Perm b) :
    count f a = count f b := by
  induction h with
  | nil => rfl
  | cons x _ ih => exact congrArg (fun n => f x + n) ih
  | swap x y xs =>
    change f y + (f x + count f xs) = f x + (f y + count f xs)
    omega
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

private theorem chargeBlocks (a : List Y) (f : Y → Nat) (g : Y → List X) (e : X → Nat)
    (h : ∀ b ∈ a, f b ≤ count e (g b)) : count f a ≤ count e (a.flatMap g) := by
  induction a with
  | nil => simp [count]
  | cons b bs ih =>
    have hb := h b (by simp)
    have ht := ih (fun v hv => h v (by simp [hv]))
    simp only [List.flatMap_cons, count_append]
    change f b + count f bs ≤ _
    omega

private theorem sum_budget (a : List (Account X)) (e : X → Nat)
    (h : ∀ b ∈ a, b.doubledScore + count e b.slots ≤ 16) :
    count Account.doubledScore a + count e (a.flatMap Account.slots) ≤ 16*a.length := by
  induction a with
  | nil => simp [count]
  | cons b bs ih =>
    have hb := h b (by simp)
    have ht := ih (fun v hv => h v (by simp [hv]))
    simp only [List.flatMap_cons, count_append, List.length_cons]
    change b.doubledScore + count Account.doubledScore bs + _ ≤ _
    omega

/-- For any actual incidence wiring, transfer the per-device certificates to
the complete decoded Hybrid loss. Each circle port occurs once, each used
clause signal twice, consistently with their source weights. -/
theorem global_soundness
    (devices : List (Account X)) (rails : List (X × X)) (triangles : List (Triangle X))
    (pred observed : X → Bool)
    (wiring : ((rails.flatMap circlePorts) ++ (triangles.flatMap signalPorts)).Perm
      (devices.flatMap Account.slots))
    (localBudget : ∀ d ∈ devices,
       d.doubledScore + count (fun s => err (pred s) (observed s)) d.slots ≤ 16)
    (edgeUsed : ∀ t ∈ rails, observed t.1 = observed t.2)
    (even : ∀ t ∈ triangles, ((observed t.a ^^ observed t.b) ^^ observed t.c) = false) :
    count Account.doubledScore devices +
      count (fun t => err (pred t.1) (pred t.2)) rails +
      count (clauseLoss pred) triangles ≤ 16*devices.length := by
  let d := fun s => err (pred s) (observed s)
  have cr : count (fun t => err (pred t.1) (pred t.2)) rails ≤
      count d (rails.flatMap circlePorts) := by
    apply chargeBlocks
    intro t ht
    have h := circleCost (pred t.1) (pred t.2) (observed t.2)
    simpa [count, circlePorts, d, edgeUsed t ht] using h
  have ct : count (clauseLoss pred) triangles ≤
      count d (triangles.flatMap signalPorts) := by
    apply chargeBlocks
    intro t ht
    exact triangleCost _ _ _ _ _ _ (even t ht)
  have total := sum_budget devices d localBudget
  have permuted := count_perm d wiring
  change count d (_ ++ _) = count d (devices.flatMap Account.slots) at permuted
  rw [count_append] at permuted
  omega

end TourPortAccounting
