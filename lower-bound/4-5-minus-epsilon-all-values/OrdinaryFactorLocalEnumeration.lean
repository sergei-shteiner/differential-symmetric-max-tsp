import OrdinaryFactorLocalWork

/-! A streamed enumeration of bounded edit tuples. A branch either skips
a position or adds one edge label. Traversal stops upon finding a successful
leaf. No powerset or full list of all tuples is built. -/

namespace OrdinaryFactorLocalEnumeration
open OrdinaryFactorLocalWork
variable {α β : Type}

def first (tryOne : α → Counted (Option β)) : List α → Counted (Option β)
  | [] => (none,1)
  | x::xs =>
    let tested := tryOne x
    match tested.1 with
    | some y => (some y,tested.2+6)
    | none =>
      let tail := first tryOne xs
      (tail.1,tested.2+tail.2+6)

theorem first_none {f : α → Counted (Option β)} {xs : List α} (empty : (first f xs).1=none) :
    ∀ x∈xs, (f x).1 = none := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    cases h : (f a).1 with
    | some z => simp [first,h] at empty
    | none =>
      have t : (first f xs).1=none := by simpa [first,h] using empty
      intro b hb
      rcases List.mem_cons.mp hb with rfl|mem
      · exact h
      · exact ih t b mem

theorem first_some {f : α → Counted (Option β)} {xs : List α} {y : β}
    (hit : (first f xs).1=some y) : ∃a∈xs, (f a).1=some y := by
  induction xs with
  | nil => simp [first] at hit
  | cons a xs ih =>
    cases h : (f a).1 with
    | some z =>
      have eq : z=y := by simpa [first,h] using hit
      exact ⟨a,.head _,eq ▸ h⟩
    | none =>
      obtain ⟨b,hb,old⟩ := ih (by simpa [first,h] using hit)
      exact ⟨b,.tail _ hb,old⟩

theorem first_cost (f : α → Counted (Option β)) (xs : List α) (B : Nat)
    (bound : ∀ a ∈ xs, (f a).2 + 6 ≤ B) :
    (first f xs).2 ≤ xs.length*B+1 := by
  induction xs with
  | nil => simp [first]
  | cons x xs ih =>
    have t := ih (fun a ha => bound a (.tail _ ha))
    have z := bound x (.head _)
    simp only [first, List.length_cons, Nat.succ_mul]
    cases (f x).1 <;> simp only <;> omega

def options (ids : List α) := none :: ids.map some

def push (u : Option α) (xs : List α) := u.elim xs (fun a => a::xs)

def walk (opts : List (Option α)) (leaf : List α → Counted (Option β)) :
    Nat → List α → Counted (Option β)
  | 0,p => leaf p
  | d+1,p => first (fun u =>
    let tail := walk opts leaf d (push u p)
    (tail.1,tail.2+4)) opts

/-- Absence of a successful leaf covers every list of at most d edits.
Extra positions use the explicit skip option. -/
theorem walk_none (ids : List α) (f : List α → Counted (Option β))
    (d : Nat) (p : List α) (miss : (walk (options ids) f d p).1=none)
    (xs : List α) (len : xs.length ≤ d) (valid : ∀ x∈xs, x∈ids) :
    (f (xs.reverse ++ p)).1=none := by
  induction d generalizing p xs with
  | zero =>
    have e : xs=[] := by cases xs with | nil => rfl | cons a t => simp at len
    simpa [e,walk] using miss
  | succ d ih =>
    cases xs with
    | nil =>
      have h := first_none miss none (.head _)
      simpa using ih p h [] (by simp) (by simp)
    | cons x xs =>
      have a : some x ∈ options ids := .tail _ (List.mem_map.mpr ⟨x,valid x (.head _),rfl⟩)
      have h := first_none miss (some x) a
      have got := ih (x::p) h xs (by simpa using len) (fun v hv => valid v (.tail _ hv))
      simpa using got

/-- Every returned success really came from some evaluated leaf. -/
theorem walk_some (opts : List (Option α)) (f : List α → Counted (Option β))
    (d : Nat) (p : List α) {v : β} (hit : (walk opts f d p).1=some v) :
    ∃xs,(f xs).1=some v := by
  induction d generalizing p with
  | zero => exact ⟨p,hit⟩
  | succ d ih =>
    obtain ⟨u,_,h⟩ := first_some hit
    exact ih (push u p) h

/-- All visited prefixes have length at most p.length+d. This bound
allows the leaf tariff to depend on the maximum tuple size. -/
theorem walk_cost (opts : List (Option α)) (f : List α → Counted (Option β))
    (d : Nat) (p : List α) (B : Nat)
    (bound : ∀ xs : List α, xs.length ≤ p.length+d → (f xs).2 ≤ B) :
    (walk opts f d p).2+12 ≤ (opts.length+2)^d*(B+12) := by
  induction d generalizing p with
  | zero => simpa [walk] using Nat.add_le_add_right (bound p (by omega)) 12
  | succ d ih =>
    let rate := (opts.length+2)^d*(B+12)
    have each (u : Option α) : (walk opts f d (push u p)).2+12 ≤ rate := by
      apply ih
      intro xs len
      apply bound
      cases u <;> simp [push] at len <;> omega
    have tariff := first_cost (fun u =>
      let tail := walk opts f d (push u p)
      (tail.1,tail.2+4)) opts rate (fun u _ => by have h:=each u; dsimp only; omega)
    have positive : 12 ≤ rate := by
      apply Nat.le_trans (show 12 ≤ B+12 by omega)
      exact Nat.le_mul_of_pos_left _ (pow_pos (by omega) _)
    change (first _ opts).2+12 ≤ _
    have expand : (opts.length+2)^(d+1)*(B+12) = opts.length*rate+2*rate := by
      dsimp [rate]; rw [pow_succ]; ring
    rw [expand]
    omega

end OrdinaryFactorLocalEnumeration
#print axioms OrdinaryFactorLocalEnumeration.walk_none
#print axioms OrdinaryFactorLocalEnumeration.walk_some
#print axioms OrdinaryFactorLocalEnumeration.walk_cost
