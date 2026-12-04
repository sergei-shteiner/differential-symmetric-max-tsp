import OperationalCenterSource

/-! Rebuild a keyed price matrix in its existing order. Each cell retains
its occupancy, reads the signed input using its two stored city names,
and runs the translated binary-scale reader. -/
namespace OperationalCenterReprice
open OperationalTrace (Within)
open RationalBitPreparation (Word)
open CenterBitDistances (Number)
open CenterBitReaders (Cells Cell cells occupancy)
open CenterBitScaling (unsigned reprice)
open CenterBitTranslation (Input source)
open OperationalCenterSource (scale)

abbrev Row := List (Word × Cell)
structure Pending where
  name : Word
  rest : Cells
  saved : Cells
inductive State where
  | rows (rest rev : Cells)
  | cols (p : Pending) (rest rev : Row)
  | entry (p : Pending) (name : Word) (occ : Option Bool) (rest rev : Row) (s : OperationalCenterSource.State)
  | emitRow (p : Pending) (rev out : Row)
  | emitTable (rev out : Cells)
  | done (t : Cells)

def step (t : Input) (r : Word) (k : Nat) : State → State
  | .rows [] rev => .emitTable rev []
  | .rows ((i,row)::rs) rev => .cols ⟨i,rs,rev⟩ row []
  | .cols p [] rev => .emitRow p rev []
  | .cols p ((j,c)::js) rev => .entry p j c.occupied js rev (OperationalCenterSource.start t r k p.name j)
  | .entry p j o js rev (.done w) => .cols p js ((j,⟨unsigned w,o⟩)::rev)
  | .entry p j o js rev s => .entry p j o js rev (OperationalCenterSource.step s)
  | .emitRow p [] out => .rows p.rest ((p.name,out)::p.saved)
  | .emitRow p (e::es) out => .emitRow p es (e::out)
  | .emitTable [] out => .done out
  | .emitTable (e::es) out => .emitTable es (e::out)
  | .done out => .done out

private theorem emitRowTrace (t : Input) (r : Word) (k : Nat) (p : Pending) (rev out : Row) :
    Within (step t r k) (.emitRow p rev out) (.rows p.rest ((p.name,rev.reverse++out)::p.saved)) (rev.length+1) := by
  induction rev generalizing out with
  | nil => exact Within.single _
  | cons a xs ih =>
    have h := (Within.single (step := step t r k) (.emitRow p (a::xs) out)).seq (ih (a::out))
    simpa [List.append_assoc,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using h

private theorem emitTableTrace (t : Input) (r : Word) (k : Nat) (rev out : Cells) :
    Within (step t r k) (.emitTable rev out) (.done (rev.reverse++out)) (rev.length+1) := by
  induction rev generalizing out with
  | nil => exact Within.single _
  | cons a xs ih =>
    have h := (Within.single (step := step t r k) (.emitTable (a::xs) out)).seq (ih (a::out))
    simpa [List.append_assoc,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using h

private def row {V : Type} (key : V → Word) (price : V → V → Number) (y : V → V → Int)
    (i : V) (js : List V) : Row := js.map fun j => (key j,⟨price i j,occupancy (y i j)⟩)
private def grid {V : Type} (key : V → Word) (price : V → V → Number) (y : V → V → Int)
    (is js : List V) : Cells := is.map fun i => (key i, row key price y i js)

def budget (n U : Nat) := n*(n*(3*U+3)+4)+2

theorem reprice_steps {V : Type} (vs : List V) (all : ∀u,u∈vs) (key : V → Word) (inj : Function.Injective key)
    (Q U : Nat) (keys : ∀i,(key i).length≤Q) (previous : V → V → Number) (y : V → V → Int)
    (t : Input) (r : Word) (k : Nat) (cheap : ∀ i j,(scale k (source key t r) i j).2≤U) :
    let old := cells vs key previous y
    Within (step t r k) (.rows old []) (.done (reprice vs key (scale k (source key t r)) old).1) (budget vs.length U) := by
  let w := scale k (source key t r)
  let priced := fun i j => unsigned (w i j).1
  have nameEq (i j : V) : scale k (source id t r) (key i) (key j) = w i j := by
    simp only [w,OperationalCenterSource.scale_eq,source,id]
  have cols (p : Pending) (i : V) (name : p.name=key i) (js : List V) (rev : Row) :
      Within (step t r k) (.cols p (row key previous y i js) rev)
        (.rows p.rest ((p.name,rev.reverse++row key priced y i js)::p.saved))
        (js.length*(3*U+3)+rev.length+2) := by
    induction js generalizing rev with
    | nil =>
      have h := (Within.single (step := step t r k) (.cols p [] rev)).seq (emitRowTrace t r k p rev [])
      exact h.mono (by simp; omega)
    | cons j js ih =>
      let old := row key previous y i js
      let c : Cell := ⟨previous i j,occupancy (y i j)⟩
      let z : Cell := ⟨priced i j,c.occupied⟩
      have sub := OperationalCenterSource.source_steps t r k p.name (key j)
      dsimp only at sub
      rw [name,nameEq] at sub
      rw [←name] at sub
      have sub' := Within.lift (outer := step t r k) (State.entry p (key j) c.occupied old rev)
        (fun s => by cases s <;> first | exact Or.inl rfl | exact Or.inr rfl) sub
      have h := (((Within.single (step := step t r k) (.cols p ((key j,c)::old) rev)).seq sub').seq
        (Within.single (step := step t r k) (.entry p (key j) c.occupied old rev (.done (w i j).1)))).seq
        (ih ((key j,z)::rev))
      simp only [row,List.map_cons,List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons] at h ⊢
      apply h.mono
      have cap : (w i j).2≤U := cheap i j
      simp only [Nat.succ_mul]; omega
  have rows (is : List V) (rev : Cells) :
      Within (step t r k) (.rows (grid key previous y is vs) rev) (.done (rev.reverse++grid key priced y is vs))
        (is.length*(vs.length*(3*U+3)+4)+rev.length+2) := by
    induction is generalizing rev with
    | nil =>
      have h := (Within.single (step := step t r k) (.rows [] rev)).seq (emitTableTrace t r k rev [])
      exact h.mono (by simp; omega)
    | cons i is ih =>
      let p : Pending := ⟨key i,grid key previous y is vs,rev⟩
      have h := ((Within.single (step := step t r k) (.rows (grid key previous y (i::is) vs) rev)).seq
        (cols p i rfl vs [])).seq (ih ((key i,row key priced y i vs)::rev))
      simp only [grid,List.map_cons,List.reverse_cons,List.append_assoc,List.singleton_append,List.length_nil,
        List.length_cons,Nat.add_zero] at h ⊢
      apply h.mono
      simp only [Nat.succ_mul]; omega
  dsimp only
  rw [(CenterBitScaling.reprice_spec vs all key inj Q U keys previous y w cheap).1]
  exact rows vs []
end OperationalCenterReprice
#print axioms OperationalCenterReprice.reprice_steps
