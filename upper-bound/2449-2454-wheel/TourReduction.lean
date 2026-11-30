import GapDecision
import HybridRounding

/-! A decision reduction with concrete symmetric binary tours and XOR formulas.
This file proves its conclusion conditional on a *stated* tour gadget interface
and an expanding wheel incidence structure. Runtime and their existence are
separate mathematical obligations. -/

namespace TourReduction
open HybridRounding

structure Graph where
  size : Nat
  reward : Fin size → Fin size → Bool
  symmetric : ∀ i j, reward i j = reward j i

def vertices : (n : Nat) → List (Fin n)
  | 0 => []
  | n+1 => 0 :: (vertices n).map Fin.succ

theorem all_vertices (n : Nat) (v : Fin n) : v ∈ vertices n := by
  induction n with
  | zero => exact Fin.elim0 v
  | succ n ih =>
    refine Fin.cases (by simp [vertices]) (fun i => ?_) v
    exact List.mem_cons_of_mem _ (List.mem_map_of_mem Fin.succ (ih i))

theorem vertices_length (n : Nat) : (vertices n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [vertices, ih]

structure Tour (g : Graph) where
  order : List (Fin g.size)
  visits : order.Perm (vertices g.size)

def score (g : Graph) (t : Tour g) : Nat :=
  match t.order with
  | [] => 0
  | first :: rest =>
    ((first :: rest).zipWith (fun i j => (g.reward i j).toNat) (rest ++ [first])).sum

def Quality (g : Graph) (p q : Int) (out : Tour g) : Prop :=
  ∃ lo hi : Tour g, (∀ t, score g lo ≤ score g t ∧ score g t ≤ score g hi) ∧
    p * ((score g hi:Int) - score g lo) ≤ q * ((score g out:Int) - score g lo)

/-- One representation of each original variable's wheel, with separate
types for source variables and occurrence copies. -/
structure Hybrid (V X : Type) where
  clauses : List (Clause V)
  vars : List X
  owner : V → X
  wheel : X → Wheel V
  sameOwner : ∀ x ∈ vars, ∀ e ∈ (wheel x).edges, owner e.1 = owner e.2
  contactOwner : ∀ x ∈ vars, ∀ v ∈ (wheel x).contacts, owner v = x
  occurrencesOnce : (clauses.flatMap occurrences).Perm ((vars.map wheel).flatMap Wheel.contacts)
  expands : ∀ x ∈ vars, Expands (wheel x)

def faults (h : Hybrid V X) (a : X → Bool) :=
  count (unsat a) (h.clauses.map (rename h.owner))

def hybridFaults (h : Hybrid V X) (a : V → Bool) :=
  count (unsat a) h.clauses + count (fun w => disagreements w a) (h.vars.map h.wheel)

/-- Only the two published tour-gadget implications are used here.
The score is a sum of edge rewards on an actual cyclic permutation. -/
structure Gadget (h : Hybrid V X) (g : Graph) : Prop where
  encode : ∀ a, ∃ t : Tour g, g.size ≤ score g t + hybridFaults h a
  decode : ∀ t : Tour g, ∃ a, score g t + hybridFaults h a ≤ g.size

theorem yes_tour (h : Hybrid V X) (g : Graph) (ks : Gadget h g) (e : Nat)
    (yes : ∃ a, faults h a ≤ e) : ∃ t : Tour g, g.size ≤ score g t + e := by
  obtain ⟨a,ha⟩ := yes
  obtain ⟨t,ht⟩ := ks.encode (a ∘ h.owner)
  have he := HybridRounding.encode h.clauses (h.vars.map h.wheel) h.owner a
    (by intro w hw; obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hw; exact h.sameOwner x hx)
  change hybridFaults h (a ∘ h.owner) = faults h a at he
  rw [he] at ht
  exact ⟨t, by omega⟩

theorem no_tour (h : Hybrid V X) (g : Graph) (ks : Gadget h g) (e : Nat)
    (no : ∀ a, h.clauses.length ≤ 2*faults h a + 2*e) (t : Tour g) :
    2*score g t + h.clauses.length ≤ 2*g.size + 2*e := by
  obtain ⟨b,hb⟩ := ks.decode t
  obtain ⟨a,ha⟩ := HybridRounding.decode h.clauses h.vars h.owner h.wheel b
    h.contactOwner h.occurrencesOnce h.expands
  change faults h a ≤ hybridFaults h b at ha
  have := no a
  omega

/-- Decision threshold independent of the unknown minimum and maximum. -/
def decideFrom (h : Hybrid V X) (g : Graph) (e : Nat) (t : Tour g) :=
  GapDecision.accepts (5*g.size) (5*h.clauses.length) (5*e) (5*score g t)

/-- For either promised source case the same computable comparison makes
the correct decision. The constants instantiate to either wheel below. -/
theorem distinguish (h : Hybrid V X) (g : Graph) (ks : Gadget h g)
    (p q coeff : Int) (e d : Nat) (out : Tour g) (alg : Quality g p q out)
    (hq : 0 < q) (hp : 0 ≤ p) (hpq : p ≤ q)
    (margin : 1 ≤ q*5 - ((q-p)*coeff + (q-p)*coeff))
    (size : 5*(g.size:Int) = coeff*h.clauses.length + 5*(3*h.vars.length+1))
    (occ : (d:Int)*h.vars.length = 3*h.clauses.length) (dLarge : 360*q ≤ d)
    (eLarge : 40*q ≤ h.clauses.length) (noise : 80*(q*e) ≤ h.clauses.length) :
    ((∃ a, faults h a ≤ e) → decideFrom h g e out = true) ∧
    ((∀ a, h.clauses.length ≤ 2*faults h a + 2*e) → decideFrom h g e out = false) := by
  obtain ⟨lo,hi,bounds,quality⟩ := alg
  have tiny := GapDecision.explicit_budget hq (Int.ofNat_zero_le _) occ dLarge eLarge noise
  have room := GapDecision.budget (Int.ofNat_zero_le _)
    (show 0 ≤ 5*(e:Int) by omega) (show 0 ≤ 5*(3*(h.vars.length:Int)+1) by omega)
    hp hpq margin tiny
  rw [← size] at room
  constructor
  · intro hy
    obtain ⟨t,ht⟩ := yes_tour h g ks e hy
    have hi' := (bounds t).2
    unfold decideFrom
    apply GapDecision.yes (lo := 5*(score g lo:Int)) (hi := 5*(score g hi:Int)) hp hq hpq
    · omega
    · omega
    · have hs := Int.mul_le_mul_of_nonneg_left quality (by decide : (0:Int) ≤ 5)
      rw [Int.mul_left_comm 5 p, Int.mul_left_comm 5 q] at hs
      simpa only [Int.mul_sub] using hs
    · exact room
  · intro hn
    have hno := no_tour h g ks e hn out
    simp only [decideFrom, GapDecision.accepts, decide_eq_false_iff_not]
    omega

/-- Substituting coeff=1245 specialises distinguish to the original 13/2 wheel;
coeff=1227 specialises it to the refined 32/5 wheel. -/
theorem both_specializations (p q : Int) :
    (497*q < 498*p → 1 ≤ q*5-((q-p)*1245+(q-p)*1245)) ∧
    (2449*q < 2454*p → 1 ≤ q*5-((q-p)*1227+(q-p)*1227)) := by
  constructor <;> omega

end TourReduction
