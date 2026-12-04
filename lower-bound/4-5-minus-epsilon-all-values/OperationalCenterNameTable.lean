import OperationalCityNames
import OperationalCenterLookup

/-! Materialized inverse lookup from a physical binary name to its typed
city index. Generate the bounded indices in order and zip them with the
independently generated binary names. All list traversals are explicit. -/
namespace OperationalCenterNameTable
open OperationalTrace (Within)
open RationalBitPreparation (Word)
open FourFifthsSolver (vertices vertex_values vertex_mem)
open CenterBitSeed (key)
open CenterBitReaders (lookup)
open private lookup_from from CenterBitReaders

abbrev Table (n : Nat) := List (Word × Option (Fin n))
def table (n : Nat) : Table n := (vertices n).map fun i => (key i,some i)

inductive State (n : Nat) where
  | labels (sub : OperationalCityNames.State)
  | indices (names : List Word) (k : Nat) (room : k≤n) (out : List (Fin n))
  | zip (names : List Word) (ids : List (Fin n)) (rev : Table n)
  | emit (rev out : Table n)
  | done (t : Table n)

def start (n : Nat) : State n := .labels (OperationalCityNames.start n)
def step {n : Nat} : State n → State n
  | .labels (.done ns) => .indices ns n (Nat.le_refl _) []
  | .labels sub => .labels (OperationalCityNames.step sub)
  | .indices ns 0 _ out => .zip ns out []
  | .indices ns (k+1) room out => .indices ns k (by omega) (⟨k,by omega⟩::out)
  | .zip (k::ks) (i::is) rev => .zip ks is ((k,some i)::rev)
  | .zip _ _ rev => .emit rev []
  | .emit [] out => .done out
  | .emit (z::zs) out => .emit zs (z::out)
  | .done t => .done t

private theorem emitTrace {n} (rev out : Table n) :
    Within step (.emit rev out) (.done (rev.reverse++out)) (rev.length+1) := by
  induction rev generalizing out with
  | nil => exact Within.single _
  | cons x xs ih =>
    have t := (Within.single (step := step) (.emit (x::xs) out)).seq (ih (x::out))
    simpa [List.append_assoc,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using t

private theorem zipTrace {n} (is : List (Fin n)) (rev : Table n) :
    Within step (.zip (is.map key) is rev) (.done (rev.reverse++is.map fun i => (key i,some i)))
      (2*is.length+rev.length+2) := by
  induction is generalizing rev with
  | nil =>
    have t := (Within.single (step := step) (.zip [] [] rev)).seq (emitTrace rev [])
    exact t.mono (by simp; omega)
  | cons a xs ih =>
    have t := (Within.single (step := step) (.zip (key a::xs.map key) (a::xs) rev)).seq (ih ((key a,some a)::rev))
    simp [List.append_assoc] at t ⊢
    exact t.mono (by omega)

private theorem indexTrace {n} (ns : List Word) (k : Nat) (h : k≤n) (out : List (Fin n)) :
    ∃ is : List (Fin n), is.map Fin.val = List.range k++out.map Fin.val ∧
      Within step (.indices ns k h out) (.zip ns is []) (k+1) := by
  induction k generalizing out with
  | zero => exact ⟨out,rfl,Within.single _⟩
  | succ k ih =>
    let b : Fin n := ⟨k,by omega⟩
    obtain ⟨is,eq,trace⟩ := ih (by omega) (b::out)
    refine ⟨is,?_,?_⟩
    · simpa [List.range_succ,List.append_assoc,b] using eq
    · exact (trace.enter (a := State.indices ns (k+1) h out)).mono (by omega)

theorem table_steps (n : Nat) :
    Within step (start n) (.done (table n)) (OperationalCityNames.budget n+3*n+4) := by
  let vs := vertices n
  let ns := vs.map key
  have names : (List.range n).map Nat.bits=ns := by
    simp [ns,vs,←vertex_values n,List.map_map,Function.comp_def,key]
  obtain ⟨is,hi,tr⟩ := indexTrace ns n (Nat.le_refl _) []
  have same : is=vs := List.map_injective_iff.mpr Fin.val_injective <| by
    simpa [vs,vertex_values] using hi
  rw [same] at tr
  have h := Within.lift (outer := step) (State.labels (n:=n))
    (fun s => by cases s <;> first | exact Or.inl rfl | exact Or.inr rfl) (OperationalCityNames.names_steps n)
  rw [names] at h
  have t := (((h.seq (Within.single (step := step) (.labels (.done ns)))).seq tr).seq (zipTrace vs []))
  have size : vs.length=n := by simpa [vs] using congrArg List.length (vertex_values n)
  apply t.mono
  simp [size]; omega

theorem lookup_steps {n} (i : Fin n) :
    Within OperationalCenterLookup.lookupStep (.scan none (key i) (table n)) (.done (some i))
      (2*(n*(3*n+3)+1)) := by
  have t := OperationalCenterLookup.lookup_steps none (key i) (table n)
  have eq := lookup_from (none : Option (Fin n)) key (CenterBitSeed.key_injective n) some (vertices n) i (vertex_mem i)
  change (lookup none (key i) (table n)).1=some i at eq
  rw [eq] at t
  have c := CenterBitReaders.lookup_cost none (key i) (table n)
  have size : (table n).length=n := by simpa [table] using congrArg List.length (vertex_values n)
  rw [size] at c
  apply t.mono
  have width := CenterBitSeed.key_length i
  exact Nat.mul_le_mul_left 2 (c.trans (by gcongr))
end OperationalCenterNameTable
#print axioms OperationalCenterNameTable.table_steps
#print axioms OperationalCenterNameTable.lookup_steps
